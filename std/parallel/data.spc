// Data parallelism over the coroutine pool: split a loop, a slice or a set of independent sections across
// the worker threads and wait for all of it. Import with `import std::parallel::data as parallel;`.
//
//     let n = values.len();
//     parallel::range(0..n, |i| { work(i); });
//     parallel::each(values[0..n], |v| { read(v); });
//     parallel::each_mut(values.index_range_mut(0..n), |v| { *v = *v + 1; });
//     parallel::chunks_mut(values.index_range_mut(0..n), 64, |c| { process(c); });
//     let total = parallel::reduce(values[0..n], || 0i64, |a, v| { a + *v; }, |a, b| { a + b; });
//     parallel::sections(|s| { s.add(|| load()); s.add(|| compile()); });
//
// Work is CHUNKED, never one task per iteration: a million-index loop becomes a few tasks per worker. Each
// chunk runs as a stackless JOB (`runtime::submit_jobs`); no per-chunk stack, no context switch, and the
// calling *coroutine* parks until every chunk is done, so its worker keeps serving other tasks meanwhile;
// a plain thread blocks instead. Because the call does not return until every chunk has finished, a body may
// safely borrow the caller's locals, which is how it reaches shared state:
//
//     let counter = Atomic::<i64>::new(0);
//     let c = &counter;                                  // captures are by COPY, so share by reference:
//     parallel::range(0..n, |i| { c.fetch_add(1, ..); }); // every copy of `c` points at one atomic
//
// The body is `fn(..) + Send + Sync`, and that bound is the safety story. A closure that owns a capture or
// mutates one is `fn move`, not `fn`, so it does not satisfy the bound: the body is copied to every worker,
// which would double-free an owned capture, and a mutated capture is an implicit `&mut` into the caller's
// frame: shared across workers, a data race. So this is rejected, exactly as it should be:
//
//     parallel::range(0..n, |i| { values.set(i, 1); });   // error: not `fn(usize)`
//
// Mutation in parallel goes through a partition (`each_mut`, `chunks_mut`) whose disjointness this module
// establishes with one audited `unsafe` split, or through an `Atomic`/`Mutex`.
//
// One wart: a range of two literals defaults to `Range<i32>`, so `0..1000` needs a `usize` bound;
// `0..1000usize`, or the far more common `0..values.len()`.

import atomic;
import sc_runtime;
import std::parallel::runtime as runtime;
import std::parallel::atomics as atomics;
import std::cpu::topology as topo;
import std::spec::arith;

// Chunks per worker. More than one lets a worker that finishes early pick up another chunk, which is most of
// what dynamic scheduling buys, at no extra cost; many more would only add per-chunk overhead.
const CHUNKS_PER_WORKER: usize = 4;
// The fewest units a chunk carries: a short range gets fewer chunks than the workers could take, because
// each chunk costs an enqueue, a wake and a job run whatever it holds, and sixteen trivial iterations do
// not pay for that. Uneven work on a short range is what the Dynamic and Guided schedules are for.
const MIN_UNITS_PER_CHUNK: usize = 16;
// Stack-allocated ChunkJob buffer capacity: covers up to 65 chunks (chunk 0 runs inline on the caller) with
// zero heap allocation on every call up to 16 workers at CHUNKS_PER_WORKER = 4.
const STACK_JOBS: usize = 64;
// Bounded spin iterations for an off-pool OS thread before blocking on the platform parker.
const LATCH_OS_SPINS: i32 = 128;

const LATCH_ACTIVE: i32 = 0;
const LATCH_CORO: i32 = 1;
const LATCH_OS: i32 = 2;
const LATCH_DONE: i32 = 3;

// Guards scoped `alloc::Stack` cleanup around an inline chunk on a plain thread that had no Stack region,
// preventing nested `sc_rt_stk_enter` calls when a chunk invokes a nested `parallel::*`.
@thread_local
static mut TL_INLINE_STK: bool = false;

/// How a parallel loop divides its index space.
pub enum Schedule {
    Static, // equal contiguous chunks, decided up front: lowest overhead, for uniform per-index cost
    Dynamic, // workers claim `grain_size` indices at a time: absorbs wildly uneven per-index cost
    Guided, // claims start large and shrink towards `grain_size`: Dynamic's balance, fewer claims
}

/// Tuning for the `*_with` forms.
pub struct Options {
    pub schedule: Schedule,
    // Dynamic: indices per claim. Guided: the floor. Every schedule: one chunk at most per this many
    // units. 0 picks a default from the size.
    pub grain_size: usize,
    // Optional cap on effective parallelism (0 uses every scheduler worker). Use `Options::physical_cores()`
    // to avoid SMT L1d thrashing on compute-bound loops.
    pub max_workers: usize,
}

extend Options {
    /// Static scheduling with an automatic grain: what the plain `range`/`each`/... forms use.
    pub const fn default() Options
        ensures |r| r.grain_size == 0 && r.max_workers == 0
    {
        return Options { schedule: Static, grain_size: 0, max_workers: 0 };
    }

    /// Cap effective parallelism to the host's physical core count (`std::cpu::topology::physical_cores()`)
    /// so L1d-intensive loops avoid SMT sibling thrashing.
    pub fn physical_cores() Options {
        let phys = topo::physical_cores();
        return Options {
            schedule: Static,
            grain_size: 0,
            max_workers: if phys > 0 {
                phys
            } else {
                1
            },
        };
    }

    /// Cap parallelism to physical cores and size the minimum chunk grain so each worker's chunk fits
    /// comfortably within half of its share of last-level cache (`llc_bytes_per_core() / 2`).
    pub fn llc_blocked(bytes_per_elem: usize) Options {
        let phys = topo::physical_cores();
        let half_llc = topo::llc_bytes_per_core() / 2;
        let grain = if bytes_per_elem > 0 && half_llc >= bytes_per_elem {
            let g = half_llc / bytes_per_elem;
            if g >= MIN_UNITS_PER_CHUNK {
                g
            } else {
                MIN_UNITS_PER_CHUNK
            }
        } else {
            0usize
        };
        return Options {
            schedule: Static,
            grain_size: grain,
            max_workers: if phys > 0 {
                phys
            } else {
                1
            },
        };
    }
}

// Chunk plumbing. Non-generic on purpose: it is compiled once, and each API entry point adds only a small
// typed trampoline. `pub` on these types and functions is for linkage: those trampolines are
// monomorphized in the caller's module. None of it is user-facing.

/// Lockless outstanding-chunk counter the caller waits on. Task-aware: a calling coroutine parks directly
/// through `runtime::park_current`, and a plain OS thread spins briefly then blocks via `sc_rt_park`.
/// Lives in the caller's frame, which is sound because the caller does not return until the count reaches
/// zero and the last chunk reads `co`/`token` (or `&oswake`) before waking.
@no_const
pub struct Latch {
    pub left: atomics::Atomic<i64>,
    pub waiter: i32, // atomic: LATCH_ACTIVE / LATCH_CORO / LATCH_OS / LATCH_DONE
    pub oswake: i32, // atomic: 0 parked, 1 woken (OS thread path)
    pub co: *mut runtime::Coroutine,
    pub token: u32,
}

/// One parallel call: where the work is, how it is claimed, and who to tell when a chunk ends.
@no_const
pub struct Batch {
    latch: *mut Latch, // null: running inline on the calling thread, nothing to notify
    pub shared: *mut void, // the call's typed payload (the body closure)
    cursor: atomics::Atomic<usize>, // Dynamic: next unclaimed index
    end: usize,
    grain: usize,
    mode: i32, // 0 Static / 1 Dynamic / 2 Guided
    nw: usize, // workers, which is what Guided divides the remaining work by
}

/// A single chunk: its pre-assigned range (Static) and its ordinal, which `reduce` uses to pick a slot.
@no_const
pub struct ChunkEnv {
    pub batch: *mut Batch,
    lo: usize,
    hi: usize,
    pub idx: usize,
}

// Start offset of static chunk `i` when splitting `[0, total)` across `nchunks` chunks.
spec fn partition_lo(total: usize, nchunks: usize, i: usize) int {
    return if nchunks == 0 {
        0
    } else {
        i as int * (total / nchunks) as int + if i < total % nchunks {
            i
        } else {
            total % nchunks
        } as int
    };
}

lemma partition_step(total: usize, nchunks: usize, i: usize)
    requires 1 <= nchunks && nchunks <= total && i < nchunks
    ensures partition_lo(total, nchunks, i) < partition_lo(total, nchunks, i + 1)
    ensures partition_lo(total, nchunks, i + 1) == partition_lo(total, nchunks, i) + (total / nchunks) as int + if i < total % nchunks {
        1
    } else {
        0
    }
    ensures partition_lo(total, nchunks, i + 1) <= total as int
{
    let base = total / nchunks;
    let extra = total % nchunks;
    arith::div_mod(total as int, nchunks as int);
    assert base >= 1 by {
        if base == 0 {
            assert total as int == extra as int && extra < nchunks by {};
        }
    };
    assert (i as int + 1) * base as int == i as int * base as int + base as int by {};
    arith::mul_le(i as int + 1, nchunks as int, base as int);
}

lemma partition_end(total: usize, nchunks: usize)
    requires 1 <= nchunks && nchunks <= total
    ensures partition_lo(total, nchunks, 0) == 0 && partition_lo(total, nchunks, nchunks) == total as int
{
    arith::div_mod(total as int, nchunks as int);
}

// Pairwise disjointness and exact `[0, total)` coverage of the static partition.
lemma partition_disjoint(total: usize, nchunks: usize, i: usize, j: usize)
    requires 1 <= nchunks && nchunks <= total && i < j && j < nchunks
    ensures partition_lo(total, nchunks, i) < partition_lo(total, nchunks, i + 1)
    ensures partition_lo(total, nchunks, i + 1) <= partition_lo(total, nchunks, j)
    ensures partition_lo(total, nchunks, j) < partition_lo(total, nchunks, j + 1)
    ensures partition_lo(total, nchunks, j + 1) <= total as int
{
    partition_step(total, nchunks, i);
    partition_step(total, nchunks, j);
    arith::mul_le(i as int + 1, j as int, (total / nchunks) as int);
}

lemma window_bounds(total: usize, size: usize, nc: usize, k: usize)
    requires total > 0 && size > 0 && nc as int == (total as int + size as int - 1) / size as int && k < nc
    ensures k as int * size as int < total as int
    ensures k as int * size as int + if size > total - (k as int * size as int) as usize {
        total - (k as int * size as int) as usize
    } else {
        size
    } as int <= total as int
{
    let q0 = (total as int - 1) / size as int;
    let q1 = (total as int + size as int - 1) / size as int;
    arith::div_mod(total as int - 1, size as int);
    arith::div_mod(total as int + size as int - 1, size as int);
    assert nc as int == q0 + 1 && k as int <= q0 by {
        assert (q0 + 1) * size as int == q0 * size as int + size as int by {};
        if q1 > q0 + 1 {
            assert (q0 + 2) * size as int == (q0 + 1) * size as int + size as int by {};
            arith::mul_le(q0 + 2, q1, size as int);
        }
        if q1 < q0 + 1 {
            assert (q1 + 1) * size as int == q1 * size as int + size as int by {};
            arith::mul_le(q1 + 1, q0 + 1, size as int);
        }
    };
    arith::mul_le(k as int, q0, size as int);
}

// Pairwise disjointness of `chunks_mut` windows `[k * size, min((k + 1) * size, total))`.
lemma window_disjoint(total: usize, size: usize, nc: usize, k1: usize, k2: usize)
    requires total > 0 && size > 0 && nc as int == (total as int + size as int - 1) / size as int && k1 < k2 && k2 < nc
    ensures k1 as int * size as int + size as int <= k2 as int * size as int
    ensures k2 as int * size as int < total as int
{
    window_bounds(total, size, nc, k2);
    assert (k1 as int + 1) * size as int == k1 as int * size as int + size as int by {};
    arith::mul_le(k1 as int + 1, k2 as int, size as int);
}

/// One chunk's job header and descriptor together: `dispatch` allocates the whole batch as one array in
/// the calling frame's ownership, and the runtime touches a record only until its entry returns (the
/// borrowed-job contract), which is before the last chunk's `finish` lets the caller release the array.
@no_const
pub struct ChunkJob {
    @ordered
    pub run: runtime::Runnable, // first, so a `*mut ChunkJob` is a `*mut runtime::Runnable`
    pub env: ChunkEnv,
}

/// The next index range for this chunk, `[lo, hi)`; `false` once it has no more work. Static hands over the
/// chunk's own range once; Dynamic claims `grain` indices at a time from the shared cursor, so a chunk that
/// draws cheap indices comes back for more; Guided claims a share of what remains, shrinking to `grain`.
pub unsafe fn next_range(ce: *mut ChunkEnv, lo: &mut usize, hi: &mut usize) bool
    ensures |ok| ok ==> *lo < *hi
{
    let b = (*ce).batch;
    if (*b).mode == 0 {
        if (*ce).lo >= (*ce).hi {
            return false;
        }
        *lo = (*ce).lo;
        *hi = (*ce).hi;
        // One-shot.
        (*ce).lo = (*ce).hi;
        return true;
    }
    let cur = &(*b).cursor;
    let grain = (*b).grain;
    let end = (*b).end;
    if grain == 0 {
        return false;
    }
    if (*b).mode == 1 {
        let start = cur.fetch_add(grain, atomics::MemoryOrder::Relaxed);
        if start >= end {
            return false;
        }
        let mut stop = start.saturating_add(grain);
        if stop > end {
            stop = end;
        }
        *lo = start;
        *hi = stop;
        return true;
    }
    let nw = (*b).nw;
    if nw == 0 || nw > usize::MAX / 2 {
        return false;
    }
    // Guided: take a share of what is LEFT rather than a fixed slice, so early claims are big (few trips to
    // the cursor) and late ones are small (nobody is left holding a long tail). `grain_size` is the floor.
    // A CAS loop, not fetch_add: the size depends on the cursor value we are claiming from.
    loop {
        let start = cur.load(atomics::MemoryOrder::Relaxed);
        if start >= end {
            return false;
        }
        let left = end - start;
        let mut take = left / (nw * 2);
        if take < grain {
            take = grain;
        }
        if take > left {
            take = left;
        }
        if cur.compare_exchange(start, start + take, atomics::MemoryOrder::Relaxed, atomics::MemoryOrder::Relaxed) {
            *lo = start;
            *hi = start + take;
            return true;
        }
    }
}

/// Report this chunk finished; the last one out wakes the caller.
pub unsafe fn finish(ce: *mut ChunkEnv)
    panics if true
{
    let l = (*(*ce).batch).latch;
    if l == null {
        // Ran inline: the caller is this thread.
        return;
    }
    if likely((*l).left.fetch_sub(1, atomics::MemoryOrder::AcqRel) != 1) {
        return;
    }
    let prev = atomic::swap_i32(&mut (*l).waiter, LATCH_DONE, 4);
    if prev == LATCH_CORO {
        let co = (*l).co;
        let tok = (*l).token;
        runtime::wake(co, tok);
    } else if prev == LATCH_OS {
        let word = &mut (*l).oswake;
        atomic::store_i32(word, 1, 2);
        sc_runtime::sc_rt_unpark_one(word);
    }
}

unsafe fn latch_commit_coro(arg: *mut void) {
    let l = arg as *mut Latch;
    if !atomic::cas_i32(&mut (*l).waiter, LATCH_ACTIVE, LATCH_CORO, false, 4, 1) {
        let co = (*l).co;
        let tok = (*l).token;
        runtime::wake(co, tok);
    }
}

unsafe fn latch_wait(l: *mut Latch) {
    let co = runtime::current();
    if co != null {
        let tok = runtime::park_begin(co);
        (*l).co = co;
        (*l).token = tok;
        // Masked (`cancellable = false`): chunks write into this frame, so the join must never unwind early.
        let _ = runtime::park_current(tok, latch_commit_coro, l, false);
        runtime::park_done(co);
        return;
    }
    let mut spins: i32 = 0;
    while spins < LATCH_OS_SPINS {
        if atomic::load_i32(&mut (*l).waiter, 1) == LATCH_DONE {
            return;
        }
        sc_runtime::sc_rt_cpu_relax();
        spins = spins + 1;
    }
    runtime::ext_wait_enter();
    runtime::replay_release();
    if atomic::cas_i32(&mut (*l).waiter, LATCH_ACTIVE, LATCH_OS, false, 4, 1) {
        while atomic::load_i32(&mut (*l).oswake, 1) == 0 {
            sc_runtime::sc_rt_park(&mut (*l).oswake, 0, -1);
        }
    }
    runtime::ext_wait_leave();
}

/// How many chunks a call over `total` units under `opts` will use: one is "run it inline on this
/// thread". `reduce` needs this up front to size its per-chunk accumulators, so the answer must be
/// exactly what `dispatch` goes on to do. At most one chunk per `MIN_UNITS_PER_CHUNK` units, or per
/// `grain_size` units when it is not 0, so a few heavy units (a section each, `sections`) still spread
/// over the workers.
pub fn chunk_count(total: usize, opts: Options) usize
    ensures |r| total == 0 == (r == 0) && r <= total
{
    if total == 0 {
        return 0;
    }
    // A job cannot park, so a parallel call nested inside one must not submit-and-wait; run it inline.
    if runtime::in_job() {
        return 1;
    }
    let mut nw = runtime::worker_count();
    if opts.max_workers > 0 && opts.max_workers < nw {
        nw = opts.max_workers;
    }
    if nw <= 1 {
        return 1;
    }
    let per = if opts.grain_size == 0 {
        MIN_UNITS_PER_CHUNK
    } else {
        opts.grain_size
    };
    let per_worker = switch opts.schedule {
        Static => CHUNKS_PER_WORKER,
        Dynamic => 1usize,
        Guided => 1usize,
    };
    let mut n = nw.saturating_mul(per_worker);
    let by_units = total.div_ceil(per);
    if n > by_units {
        n = by_units;
    }
    if n > total {
        n = total;
    }
    if n == 0 {
        n = 1;
    }
    return n;
}

// Populate `nchunks - 1` contiguous, pairwise-disjoint job ranges covering `[partition_lo(total, nchunks, 1), total)`.
unsafe fn init_partition_rest(
    jobs: *mut ChunkJob,
    bp: *mut Batch,
    total: usize,
    nchunks: usize,
    c0_n: usize,
    entry: fn(*mut void) void,
)
    requires 2 <= nchunks && nchunks <= total && c0_n as int == partition_lo(total, nchunks, 1) && c0_n <= total
{
    let base = total / nchunks;
    let extra = total % nchunks;
    let mut at: usize = c0_n;
    partition_end(total, nchunks);
    for i in 1..nchunks
        invariant 1 <= i && i <= nchunks && at as int == partition_lo(total, nchunks, i) && at <= total
    {
        partition_step(total, nchunks, i);
        let mut n = base;
        if i < extra {
            // Spread the remainder over the first chunks.
            n = n + 1;
        }
        assert at as int + n as int == partition_lo(total, nchunks, i + 1) && n >= 1 && n <= total - at by {};
        let hi = at + n;
        assert at < hi && hi <= total by {};
        let j = jobs + (i - 1);
        let env = ChunkEnv { batch: bp, lo: at, hi: hi, idx: i };
        (*j).env = env;
        runtime::job_init(&mut (*j).run, entry, &mut (*j).env);
        at = hi;
    }
    assert at == total by {};
}

@inline
unsafe fn run_chunk0_scoped(entry: fn(*mut void) void, ce0: *mut ChunkEnv)
    panics if true
{
    // Run chunk 0 inline on the caller while workers execute chunks `1..nchunks`. If a plain OS thread had
    // no `alloc::Stack` region before this call, scope any temporary region chunk 0 creates so it is
    // released when chunk 0 finishes rather than pinned to the caller thread until process exit.
    let scoped_stk = runtime::current() == null && sc_runtime::sc_rt_stk_get() == null && !TL_INLINE_STK;
    if scoped_stk {
        TL_INLINE_STK = true;
        sc_runtime::sc_rt_stk_enter(null);
    }
    entry(ce0);
    if scoped_stk {
        let r = sc_runtime::sc_rt_stk_leave();
        TL_INLINE_STK = false;
        if r != null {
            sc_runtime::sc_rt_stk_release(r);
        }
    }
}

@inline
unsafe fn dispatch_multi(
    total: usize,
    nchunks: usize,
    mode: i32,
    opts: Options,
    entry: fn(*mut void) void,
    shared: *mut void,
)
    requires 2 <= nchunks && nchunks <= total
    panics if true
{
    let mut nw = runtime::worker_count();
    if opts.max_workers > 0 && opts.max_workers < nw {
        nw = opts.max_workers;
    }
    if nw == 0 {
        nw = 1;
    } else if nw > usize::MAX / 8 {
        nw = usize::MAX / 8;
    }
    let mut grain = opts.grain_size;
    if grain == 0 {
        // A few claims per worker: responsive without thrashing the cursor.
        grain = total / (nw * 8);
    }
    if grain == 0 {
        grain = 1;
    }
    let mut latch = Latch {
        left: atomics::Atomic::<i64>::new(nchunks as i64),
        waiter: LATCH_ACTIVE,
        oswake: 0,
        co: null,
        token: 0,
    };
    let mut b = Batch {
        latch: &mut latch,
        shared: shared,
        cursor: atomics::Atomic::<usize>::new(0),
        end: total,
        grain: grain,
        mode: mode,
        nw: nw,
    };
    let bp = (&mut b) as *mut Batch;
    let base = total / nchunks;
    let extra = total % nchunks;
    partition_step(total, nchunks, 0);
    let c0_n = if extra > 0 {
        base + 1
    } else {
        base
    };
    assert c0_n as int == partition_lo(total, nchunks, 1) && 1 <= c0_n && c0_n <= total by {};
    let mut ce0 = ChunkEnv { batch: bp, lo: 0, hi: c0_n, idx: 0 };
    let submit_n = nchunks - 1;
    // Stack buffer for the common case (`submit_n <= STACK_JOBS`), heap fallback only for wide pools.
    let mut stack_buf = Uninit::<Array<ChunkJob, STACK_JOBS>> { none: 0 };
    let mut g = Global {};
    let mut heap_jobs: *mut ChunkJob = null;
    let jobs = if likely(submit_n <= STACK_JOBS) {
        ((&mut stack_buf.value) as *mut Array<ChunkJob, STACK_JOBS>) as *mut ChunkJob
    } else {
        heap_jobs = g.alloc(array_bytes::<ChunkJob>(submit_n), alignof(ChunkJob)) as *mut ChunkJob;
        heap_jobs
    };
    init_partition_rest(jobs, bp, total, nchunks, c0_n, entry);
    runtime::submit_jobs(&mut jobs[0].run, sizeof(ChunkJob), submit_n);
    run_chunk0_scoped(entry, &mut ce0);
    if atomic::load_i32(&mut latch.waiter, 1) != LATCH_DONE {
        latch_wait(&mut latch);
    }
    if unlikely(heap_jobs != null) {
        g.dealloc(heap_jobs, submit_n * sizeof(ChunkJob), alignof(ChunkJob));
    }
}

/// Split `[0, total)` into chunks, run `entry` on each (inline when there is only one), and return once every
/// chunk has finished. `shared` is the call's typed payload, handed to `entry` through the batch. `pub` for
/// linkage: every entry point below is monomorphized in the caller's module and calls this.
pub unsafe fn dispatch(total: usize, opts: Options, entry: fn(*mut void) void, shared: *mut void)
    panics if true
{
    let nchunks = chunk_count(total, opts);
    if nchunks == 0 {
        return;
    }
    let mode = switch opts.schedule {
        Static => {
            0
        },
        Dynamic => {
            1
        },
        Guided => {
            2
        },
    };
    if nchunks == 1 {
        let mut b = Batch {
            latch: null,
            shared: shared,
            cursor: atomics::Atomic::<usize>::new(0),
            end: total,
            grain: total,
            mode: 0,
            nw: 1,
        };
        let mut ce = ChunkEnv { batch: &mut b, lo: 0, hi: total, idx: 0 };
        entry(&mut ce);
        return;
    }
    dispatch_multi(total, nchunks, mode, opts, entry, shared);
}

// Index-parallel loop.

/// The body, held once and copied per chunk. `pub` for linkage.
@no_const
pub struct RangeShared<F> {
    pub body: F,
    pub start: usize,
}

/// The `range` chunk trampoline. `pub` for linkage.
pub unsafe fn range_chunk<F: fn(usize) + Send + Sync>(e: *mut void) {
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut RangeShared<F>;
    let b = (*sh).body; // shallow copy: a `fn(..)` body owns nothing, so copies cost and free nothing
    let base = (*sh).start;
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    while next_range(ce, &mut lo, &mut hi) {
        for i in lo..hi {
            b(base.wrapping_add(i));
        }
    }
    finish(ce);
}

/// Run `body(i)` for every `i` in `r`, in parallel, and return once all of them have run. Replaces a `for`
/// loop whose iterations are independent.
pub fn range<F: fn(usize) + Send + Sync>(r: Range<usize>, body: F)
    panics if true
{
    range_with(r, Options::default(), body);
}

/// `range` with an explicit schedule and grain.
pub fn range_with<F: fn(usize) + Send + Sync>(r: Range<usize>, opts: Options, body: F)
    panics if true
{
    let count = if r.inclusive {
        if r.start > r.end {
            return;
        }
        if r.start == 0 && r.end == usize::MAX {
            panic("parallel::range: inclusive range 0..=usize::MAX exceeds usize");
        }
        r.end - r.start + 1
    } else {
        if r.end <= r.start {
            return;
        }
        r.end - r.start
    };
    let mut sh = RangeShared::<F> { body: body, start: r.start };
    unsafe dispatch(count, opts, range_chunk::<F>, &mut sh);
}

// Per-element, read-only.

/// `pub` for linkage.
@no_const
pub struct EachShared<T, F> {
    pub body: F,
    pub items: *const T,
    pub len: usize, // carried so a chunk can CHECK its range instead of trusting it: see `each_chunk`
}

/// The `each` chunk trampoline. `pub` for linkage.
pub unsafe fn each_chunk<T, F: fn(&T) + Send + Sync>(e: *mut void)
    panics if true
{
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut EachShared<T, F>;
    let b = (*sh).body;
    let items = (*sh).items;
    let len = (*sh).len;
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    while next_range(ce, &mut lo, &mut hi) {
        // ONE check per range, not per element: the index below is a raw offset, so a `next_range` that ever
        // handed back a range past the end would read off the array with nothing to stop it. The distributor
        // is supposed to make that impossible; this is what turns "supposed to" into a trap.
        assert(hi <= len, "parallel::each: chunk range past the end of the slice");
        for i in lo..hi {
            b(&items[i]);
        }
    }
    finish(ce);
}

/// Run `body(&element)` for every element, in parallel.
pub fn each<T, F: fn(&T) + Send + Sync>(items: []T, body: F)
    panics if true
{
    each_with(items, Options::default(), body);
}

/// `each` with an explicit schedule and grain.
pub fn each_with<T, F: fn(&T) + Send + Sync>(items: []T, opts: Options, body: F)
    panics if true
{
    let n = items.len();
    if n == 0 {
        return;
    }
    let mut sh = EachShared::<T, F> { body: body, items: items.as_ptr(), len: n };
    unsafe dispatch(n, opts, each_chunk::<T, F>, &mut sh);
}

// Per-element, mutable: disjoint by construction.

/// `pub` for linkage.
@no_const
pub struct EachMutShared<T, F> {
    pub body: F,
    pub items: *mut T,
    pub len: usize, // carried so a chunk can CHECK its range instead of trusting it: see `each_mut_chunk`
}

/// The `each_mut` chunk trampoline. `pub` for linkage.
pub unsafe fn each_mut_chunk<T, F: fn(&mut T) + Send + Sync>(e: *mut void)
    panics if true
{
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut EachMutShared<T, F>;
    let b = (*sh).body;
    let items = (*sh).items;
    let len = (*sh).len;
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    while next_range(ce, &mut lo, &mut hi) {
        // ONE check per range, not per element: see `each_chunk`.
        assert(hi <= len, "parallel::each_mut: chunk range past the end of the slice");
        for i in lo..hi {
            // Sound because index ranges never overlap: every element is handed to exactly one chunk.
            b(&mut items[i]);
        }
    }
    finish(ce);
}

/// Run `body(&mut element)` for every element, in parallel. Each element goes to exactly one worker, so the
/// mutations cannot race: that partition is this module's one unsafe step, audited here instead of being
/// a hole in the type system.
pub fn each_mut<T, F: fn(&mut T) + Send + Sync>(items: []mut T, body: F)
    panics if true
{
    each_mut_with(items, Options::default(), body);
}

/// `each_mut` with an explicit schedule and grain.
pub fn each_mut_with<T, F: fn(&mut T) + Send + Sync>(items: []mut T, opts: Options, body: F)
    panics if true
{
    let n = items.len();
    if n == 0 {
        return;
    }
    let mut sh = EachMutShared::<T, F> { body: body, items: items.ptr, len: n };
    unsafe dispatch(n, opts, each_mut_chunk::<T, F>, &mut sh);
}

// Per-chunk, mutable: the body sees a whole `[]mut T` slice.

/// `pub` for linkage.
@no_const
pub struct ChunksShared<T, F> {
    pub body: F,
    pub items: *mut T,
    pub total: usize,
    pub size: usize,
}

/// The `chunks_mut` trampoline: the dispatched unit is a chunk index, not an element. `pub` for linkage.
pub unsafe fn chunks_mut_chunk<T, F: fn([]mut T) + Send + Sync>(e: *mut void)
    panics if true
{
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut ChunksShared<T, F>;
    let b = (*sh).body;
    let items = (*sh).items;
    let total = (*sh).total;
    let size = (*sh).size;
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    while next_range(ce, &mut lo, &mut hi) {
        assert(total > 0 && size > 0, "parallel::chunks_mut: empty total or zero chunk size");
        let nc = total.div_ceil(size);
        assert(hi <= nc, "parallel::chunks_mut: chunk range past the end of the slice");
        for k in lo..hi {
            window_bounds(total, size, nc, k);
            let at = k * size;
            let mut n = size;
            if n > total - at {
                // The last chunk is short.
                n = total - at;
            }
            // Disjoint by construction: chunk `k` owns exactly `[k*size, k*size + n)`.
            b(SliceMut::<T> { ptr: items + at, len: n });
        }
    }
    finish(ce);
}

/// Hand each worker a whole `[]mut T` window of `size` elements (the last one may be shorter), in parallel.
/// Use it when the work is per-window rather than per-element: a blocked matrix pass, a batched encode.
pub fn chunks_mut<T, F: fn([]mut T) + Send + Sync>(items: []mut T, size: usize, body: F)
    panics if true
{
    chunks_mut_with(items, size, Options::default(), body);
}

/// `chunks_mut` with an explicit schedule and grain.
pub fn chunks_mut_with<T, F: fn([]mut T) + Send + Sync>(items: []mut T, size: usize, opts: Options, body: F)
    panics if true
{
    let n = items.len();
    let step = if size == 0 {
        1usize
    } else {
        size
    };
    if n == 0 {
        return;
    }
    let nchunks = n.div_ceil(step);
    let mut sh = ChunksShared::<T, F> { body: body, items: items.ptr, total: n, size: step };
    // A unit is a whole window the caller sized: the automatic grain is one window, not
    // MIN_UNITS_PER_CHUNK of them.
    let mut o = opts;
    if o.grain_size == 0 {
        o.grain_size = 1;
    }
    unsafe dispatch(nchunks, o, chunks_mut_chunk::<T, F>, &mut sh);
}

// Parallel reduction.

/// `pub` for linkage.
@no_const
pub struct ReduceShared<T, A, MK, FOLD> {
    pub make: MK,
    pub fold: FOLD,
    pub items: *const T,
    pub out: *mut A, // one accumulator per chunk, indexed by `ChunkEnv.idx`
}

/// The `reduce` chunk trampoline: fold this chunk's elements into its own accumulator. `pub` for linkage.
pub unsafe fn reduce_chunk<T, A, MK: fn() A + Send + Sync, FOLD: fn(A, &T) A + Send + Sync>(e: *mut void) {
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut ReduceShared<T, A, MK, FOLD>;
    let mk = (*sh).make;
    let fd = (*sh).fold;
    let items = (*sh).items;
    let mut acc = mk();
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    while next_range(ce, &mut lo, &mut hi) {
        for i in lo..hi {
            acc = fd(acc, &items[i]);
        }
    }
    // This chunk's slot, written once.
    (*sh).out[(*ce).idx] = acc;
    finish(ce);
}

/// Fold `items` in parallel: every chunk starts from `make()`, folds its elements with `fold`, and the
/// per-chunk results are `combine`d into one. `fold` and `combine` must be associative for the result to be
/// deterministic: chunk boundaries and combine order are up to the scheduler.
///
/// The identity is a closure, not a value, because each chunk needs its own: a single `init` value would
/// have to be copied per chunk, which double-frees an accumulator that owns anything (a `String`, a
/// `Vector`).
pub fn reduce<T, A, MK: fn() A + Send + Sync, FOLD: fn(A, &T) A + Send + Sync, COMB: fn(A, A) A>(
    items: []T,
    make: MK,
    fold: FOLD,
    combine: COMB,
) A
    panics if true
{
    return reduce_with::<T, A, MK, FOLD, COMB>(items, Options::default(), make, fold, combine);
}

/// `reduce` with an explicit schedule and grain.
pub fn reduce_with<T, A, MK: fn() A + Send + Sync, FOLD: fn(A, &T) A + Send + Sync, COMB: fn(A, A) A>(
    items: []T,
    opts: Options,
    make: MK,
    fold: FOLD,
    combine: COMB,
) A
    panics if true
{
    let n = items.len();
    let nslots = chunk_count(n, opts);
    if nslots == 0 {
        // Nothing to fold.
        return make();
    }
    if nslots == 1 {
        let mut acc = make();
        for i in 0..n {
            acc = fold(acc, &items[i]);
        }
        return acc;
    }
    let mut g = Global {};
    let out = (unsafe g.alloc(array_bytes::<A>(nslots), alignof(A))) as *mut A;
    let mut sh = ReduceShared::<T, A, MK, FOLD> { make: make, fold: fold, items: items.as_ptr(), out: out };
    unsafe dispatch(n, opts, reduce_chunk::<T, A, MK, FOLD>, &mut sh);
    // Every chunk wrote its slot (a chunk that drew no work wrote the identity), so all `nslots` are live.
    let mut acc = unsafe {
        out[0]
    };
    for k in 1..nslots {
        let part = unsafe {
            out[k]
        };
        acc = combine(acc, part);
    }
    unsafe g.dealloc(out, nslots * sizeof(A), alignof(A));
    return acc;
}

/// Associative algebraic monoid for ordered chunked parallel reductions: `empty()` is the two-sided
/// identity and `combine(a, b)` must be associative (`combine(combine(a, b), c) == combine(a, combine(b, c))`),
/// but need NOT be commutative (for example maximum-subarray summaries or matrix multiplication).
pub interface Monoid {
    fn empty() Self;
    fn combine(self: Self, other: Self) Self;
}

/// `pub` for linkage.
@no_const
pub struct MonoidFoldShared<T, M, FOLD> {
    pub fold: FOLD,
    pub items: *const T,
    pub out: *mut M,
}

/// Ordered chunk trampoline for `reduce_monoid_with`. `pub` for linkage.
pub unsafe fn monoid_fold_chunk<T, M: Monoid + Send, FOLD: fn(M, &T) M + Send + Sync>(e: *mut void) {
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut MonoidFoldShared<T, M, FOLD>;
    let fd = (*sh).fold;
    let items = (*sh).items;
    let mut acc = M::empty();
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    while next_range(ce, &mut lo, &mut hi) {
        for i in lo..hi {
            acc = fd(acc, &items[i]);
        }
    }
    (*sh).out[(*ce).idx] = acc;
    finish(ce);
}

/// `pub` for linkage.
@no_const
pub struct MonoidMapShared<T, M, MAP> {
    pub map: MAP,
    pub items: *const T,
    pub out: *mut M,
}

/// Ordered chunk trampoline for `map_reduce_monoid_with`. `pub` for linkage.
pub unsafe fn monoid_map_chunk<T, M: Monoid + Send, MAP: fn(&T) M + Send + Sync>(e: *mut void) {
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut MonoidMapShared<T, M, MAP>;
    let mp = (*sh).map;
    let items = (*sh).items;
    let mut acc = M::empty();
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    while next_range(ce, &mut lo, &mut hi) {
        for i in lo..hi {
            acc = acc.combine(mp(&items[i]));
        }
    }
    (*sh).out[(*ce).idx] = acc;
    finish(ce);
}

/// Parallel left-to-right reduction over an associative `Monoid`: forces `Schedule::Static` so chunk `k`
/// owns one contiguous ascending slice `[lo_k, hi_k)` (`partition_disjoint`) and combines chunk summaries
/// strictly left-to-right, preserving exact sequential semantics even for non-commutative monoids.
pub fn reduce_monoid<T, M: Monoid + Send, FOLD: fn(M, &T) M + Send + Sync>(items: []T, fold: FOLD) M
    panics if true
{
    return reduce_monoid_with::<T, M, FOLD>(items, Options::default(), fold);
}

/// `reduce_monoid` with explicit tuning options (`schedule` is forced to `Schedule::Static` to preserve
/// left-to-right chunk order).
pub fn reduce_monoid_with<T, M: Monoid + Send, FOLD: fn(M, &T) M + Send + Sync>(items: []T, opts: Options, fold: FOLD) M
    panics if true
{
    let mut ordered = opts;
    ordered.schedule = Static;
    let n = items.len();
    let nslots = chunk_count(n, ordered);
    if nslots == 0 {
        return M::empty();
    }
    if nslots == 1 {
        let mut acc = M::empty();
        for i in 0..n {
            acc = fold(acc, &items[i]);
        }
        return acc;
    }
    let mut g = Global {};
    let out = (unsafe g.alloc(array_bytes::<M>(nslots), alignof(M))) as *mut M;
    let mut sh = MonoidFoldShared::<T, M, FOLD> { fold: fold, items: items.as_ptr(), out: out };
    unsafe dispatch(n, ordered, monoid_fold_chunk::<T, M, FOLD>, &mut sh);
    let mut acc = unsafe {
        out[0]
    };
    for k in 1..nslots {
        let part = unsafe {
            out[k]
        };
        acc = acc.combine(part);
    }
    unsafe g.dealloc(out, nslots * sizeof(M), alignof(M));
    return acc;
}

/// Parallel left-to-right map-reduce over an associative `Monoid`: maps each element to `M`, folds each
/// contiguous static chunk left-to-right, and combines chunk summaries strictly left-to-right.
pub fn map_reduce_monoid<T, M: Monoid + Send, MAP: fn(&T) M + Send + Sync>(items: []T, map: MAP) M
    panics if true
{
    return map_reduce_monoid_with::<T, M, MAP>(items, Options::default(), map);
}

/// `map_reduce_monoid` with explicit tuning options (`schedule` is forced to `Schedule::Static` to preserve
/// left-to-right chunk order).
pub fn map_reduce_monoid_with<T, M: Monoid + Send, MAP: fn(&T) M + Send + Sync>(items: []T, opts: Options, map: MAP) M
    panics if true
{
    let mut ordered = opts;
    ordered.schedule = Static;
    let n = items.len();
    let nslots = chunk_count(n, ordered);
    if nslots == 0 {
        return M::empty();
    }
    if nslots == 1 {
        let mut acc = M::empty();
        for i in 0..n {
            acc = acc.combine(map(&items[i]));
        }
        return acc;
    }
    let mut g = Global {};
    let out = (unsafe g.alloc(array_bytes::<M>(nslots), alignof(M))) as *mut M;
    let mut sh = MonoidMapShared::<T, M, MAP> { map: map, items: items.as_ptr(), out: out };
    unsafe dispatch(n, ordered, monoid_map_chunk::<T, M, MAP>, &mut sh);
    let mut acc = unsafe {
        out[0]
    };
    for k in 1..nslots {
        let part = unsafe {
            out[k]
        };
        acc = acc.combine(part);
    }
    unsafe g.dealloc(out, nslots * sizeof(M), alignof(M));
    return acc;
}

// Independent one-shot sections.

/// One registered section: a type-erased closure box and the trampoline that runs it. `pub` for linkage.
@no_const
pub struct SectionJob {
    pub entry: fn(*mut void) void,
    pub env: *mut void,
}

extend SectionJob {
    // A section that runs `entry(env)` once: the call hands `env` over (`pre_of`).
    fn new(entry: fn(*mut void) void, env: *mut void) SectionJob
        requires pre_of(entry, env)
    {
        return SectionJob { entry: entry, env: env };
    }
}

/// The builder `sections` hands to its closure: call `add` once per independent piece of work.
@no_const
pub struct Sections {
    pub entries: Vector<SectionJob>, // `pub` for linkage: `add` and `sections` monomorphize at the call site
}

/// Runs one section: take the closure out of its box, release the box, call it. `pub` for linkage.
pub unsafe fn section_entry<F: fn() + Send + Sync>(env: *mut void)
    requires Global::owns(env, sizeof(F), alignof(F))
{
    let pp = env as *mut F;
    let f = pp[0];
    let mut g = Global {};
    g.dealloc(env, sizeof(F), alignof(F));
    f();
}

extend Sections {
    /// Register a section. Each `add` may take a different closure type: they are boxed and type-erased,
    /// so the sections need not be uniform.
    pub fn add<F: fn() + Send + Sync>(self: &mut Sections, f: F)
        panics if true
        ensures self.entries.len() == old(self.entries.len()) + 1
    {
        let mut g = Global {};
        let slot = (unsafe g.alloc(sizeof(F), alignof(F))) as *mut F;
        unsafe slot[0] = f;
        self.entries.push(SectionJob::new(unsafe section_entry::<F>, slot));
    }
    /// How many sections are registered.
    pub fn len(self: &Sections) usize
        ensures |r| r == self.entries.len()
    {
        return self.entries.len();
    }
}

/// `pub` for linkage.
@no_const
pub struct SectionsShared {
    pub jobs: *const SectionJob, // read-only: a section's closure box is reached through its own pointer
}

/// The `sections` chunk trampoline: non-generic, since the sections are already type-erased.
pub unsafe fn sections_chunk(e: *mut void) {
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut SectionsShared;
    let jobs = (*sh).jobs;
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    while next_range(ce, &mut lo, &mut hi) {
        for k in lo..hi {
            let j = jobs[k];
            let run = j.entry;
            run(j.env);
        }
    }
    finish(ce);
}

/// Run a set of unrelated one-shot tasks together and return once all of them are done:
///
///     parallel::sections(|s| {
///         s.add(|| load_assets());
///         s.add(|| compile_shaders());
///     });
///
/// One section per claim, so a slow section never holds up the others.
pub fn sections<F: fn(&mut Sections)>(build: F)
    panics if true
{
    let mut s = Sections { entries: Vector::<SectionJob>::new() };
    build(&mut s);
    let n = s.entries.len();
    if n > 0 {
        let view = s.entries[0..n];
        let mut sh = SectionsShared { jobs: view.ptr };
        unsafe dispatch(n, Options { schedule: Dynamic, grain_size: 1 }, sections_chunk, &mut sh);
    }
    // `s` (and its entry vector) is auto-freed at scope exit; each section's closure box was released by the
    // trampoline that ran it.
}
