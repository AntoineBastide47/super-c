// Fork-join data parallelism over the coroutine worker pool: parallel loops (`range`, `each`,
// `each_mut`, `chunks_mut`), reductions (`reduce`, `reduce_monoid`, `map_reduce_monoid`), and
// heterogeneous `sections`.
// Work is partitioned into stackless borrowed jobs (`runtime::submit_jobs`) while the caller parks
// until all chunks complete, so bodies (`fn(..) + Send + Sync`) may safely borrow caller locals.
import atomic;
import sc_runtime;
import std::parallel::runtime as runtime;
import std::parallel::atomics as atomics;
import std::cpu::topology as topo;
import std::spec::arith;

const CHUNKS_PER_WORKER: usize = 4;
const MIN_UNITS_PER_CHUNK: usize = 16;
const STACK_JOBS: usize = 64;
const REDUCE_STACK_SLOTS: usize = 32;
const LATCH_OS_SPINS: i32 = 128;

const LATCH_ACTIVE: i32 = 0;
const LATCH_CORO: i32 = 1;
const LATCH_OS: i32 = 2;
const LATCH_DONE: i32 = 3;

@thread_local
static mut TL_INLINE_STK: bool = false;

/// Work-partitioning strategy for parallel loops and reductions.
pub enum Schedule {
    Static, /// equal contiguous chunks assigned up front (lowest overhead for uniform work)
    Dynamic, /// workers claim `grain_size` indices at a time from a shared atomic cursor
    Guided, /// claims start large and shrink exponentially toward `grain_size`
}

/// Scheduling and worker-cap options for `*_with` parallel operations.
pub struct Options {
    pub schedule: Schedule, /// chunk partitioning strategy
    pub grain_size: usize, /// minimum indices per claim (`0` selects an automatic default)
    pub max_workers: usize, /// optional cap on active workers (`0` uses all scheduler workers)
}

extend Options {
    /// Return default static scheduling with automatic grain size and all scheduler workers.
    pub const fn default() Options
        ensures |r| r.grain_size == 0 && r.max_workers == 0
    {
        return Options { schedule: Static, grain_size: 0, max_workers: 0 };
    }

    /// Return static options capped to physical core count to avoid SMT L1d thrashing.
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

    /// Return static options capped to physical cores with grain sized to fit half of per-core LLC.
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

/// Caller-frame completion barrier synchronizing worker chunks with the initiating task; internal linkage struct.
@no_const
pub struct Latch {
    pub left: atomics::Atomic<i64>, /// atomic remaining chunk count
    pub waiter: i32, /// atomic waiter state (`LATCH_*`)
    pub oswake: i32, /// atomic OS-thread park word
    pub co: *mut runtime::Coroutine, /// parked caller coroutine, or null for OS thread
    pub token: u32, /// coroutine park token
}

/// Shared descriptor for one parallel dispatch batch; internal linkage struct.
@no_const
pub struct Batch {
    latch: *mut Latch,
    pub shared: *mut void, /// pointer to caller-typed closure/buffer payload
    cursor: atomics::Atomic<usize>,
    end: usize,
    grain: usize,
    mode: i32,
    nw: usize,
}

/// Per-chunk execution context passed to chunk trampolines; internal linkage struct.
@no_const
pub struct ChunkEnv {
    pub batch: *mut Batch, /// owning batch descriptor
    lo: usize,
    hi: usize,
    pub idx: usize, /// zero-based chunk ordinal
}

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

lemma window_disjoint(total: usize, size: usize, nc: usize, k1: usize, k2: usize)
    requires total > 0 && size > 0 && nc as int == (total as int + size as int - 1) / size as int && k1 < k2 && k2 < nc
    ensures k1 as int * size as int + size as int <= k2 as int * size as int
    ensures k2 as int * size as int < total as int
{
    window_bounds(total, size, nc, k2);
    assert (k1 as int + 1) * size as int == k1 as int * size as int + size as int by {};
    arith::mul_le(k1 as int + 1, k2 as int, size as int);
}

/// Borrowed scheduler job pairing a `Runnable` header with its [`ChunkEnv`]; internal linkage struct.
@no_const
pub struct ChunkJob {
    // Must be first so `*mut ChunkJob` aliases `*mut runtime::Runnable`.
    @ordered
    pub run: runtime::Runnable, /// scheduler job header (offset 0)
    pub env: ChunkEnv, /// chunk execution descriptor
}

/// Claim the next `[lo, hi)` work subrange for chunk `ce`, returning `false` when exhausted; internal linkage helper.
///
/// Safety: `ce` and `(*ce).batch` must point to live batch structures for the active dispatch.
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

/// Signal completion of chunk `ce`, waking the waiting caller if this is the final chunk; internal linkage helper.
///
/// Safety: `ce` must be called at most once per dispatched chunk while its batch latch is live.
pub unsafe fn finish(ce: *mut ChunkEnv)
    panics if true
{
    let l = (*(*ce).batch).latch;
    if l == null {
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

/// Return the exact chunk count that [`dispatch`] will create for `total` units under `opts`.
pub fn chunk_count(total: usize, opts: Options) usize
    ensures |r| total == 0 == (r == 0) && r <= total
{
    if total == 0 {
        return 0;
    }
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

unsafe fn dispatch_chunks(total: usize, nchunks: usize, opts: Options, entry: fn(*mut void) void, shared: *mut void)
    requires total == 0 == (nchunks == 0) && nchunks <= total
    panics if true
{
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

/// Partition `[0, total)` into chunks according to `opts`, run `entry` on each, and wait for all to complete; internal linkage helper.
///
/// Safety: `shared` must remain valid for concurrent reads by `entry` until `dispatch` returns.
pub unsafe fn dispatch(total: usize, opts: Options, entry: fn(*mut void) void, shared: *mut void)
    panics if true
{
    let nchunks = chunk_count(total, opts);
    dispatch_chunks(total, nchunks, opts, entry, shared);
}

/// Shared payload for [`range`] trampolines; internal linkage struct.
@no_const
pub struct RangeShared<F> {
    pub body: F, /// per-index callback
    pub start: usize, /// base index offset
}

/// Chunk trampoline for [`range`]; internal linkage hook.
///
/// Safety: `e` must point to a [`ChunkEnv`] whose batch payload is a live `RangeShared<F>`.
pub unsafe fn range_chunk<F: fn(usize) + Send + Sync>(e: *mut void) {
    let ce = e as *mut ChunkEnv;
    let sh = (*(*ce).batch).shared as *mut RangeShared<F>;
    let b = (*sh).body;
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

/// Run `body(i)` in parallel for every `i` in `r` using default static scheduling.
pub fn range<F: fn(usize) + Send + Sync>(r: Range<usize>, body: F)
    panics if true
{
    range_with(r, Options::default(), body);
}

/// Run `body(i)` in parallel for every `i` in `r` with explicit scheduling `opts`.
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

/// Shared payload for [`each`] trampolines; internal linkage struct.
@no_const
pub struct EachShared<T, F> {
    pub body: F, /// per-element callback
    pub items: *const T, /// base pointer of input slice
    pub len: usize, /// total element count for bounds checks
}

/// Chunk trampoline for [`each`]; internal linkage hook.
///
/// Safety: `e` must point to a [`ChunkEnv`] whose batch payload is a live `EachShared<T, F>`.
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
        assert(hi <= len, "parallel::each: chunk range past the end of the slice");
        for i in lo..hi {
            b(&items[i]);
        }
    }
    finish(ce);
}

/// Run `body(&elem)` in parallel over every element of `items` using default static scheduling.
pub fn each<T, F: fn(&T) + Send + Sync>(items: []T, body: F)
    panics if true
{
    each_with(items, Options::default(), body);
}

/// Run `body(&elem)` in parallel over `items` with explicit scheduling `opts`.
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

/// Shared payload for [`each_mut`] trampolines; internal linkage struct.
@no_const
pub struct EachMutShared<T, F> {
    pub body: F, /// per-element mutating callback
    pub items: *mut T, /// base pointer of mutable slice
    pub len: usize, /// total element count for bounds checks
}

/// Chunk trampoline for [`each_mut`]; internal linkage hook.
///
/// Safety: `e` must point to a [`ChunkEnv`] whose batch payload is a live `EachMutShared<T, F>` with disjoint index claims.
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
        assert(hi <= len, "parallel::each_mut: chunk range past the end of the slice");
        for i in lo..hi {
            b(&mut items[i]);
        }
    }
    finish(ce);
}

/// Run `body(&mut elem)` in parallel over disjoint elements of `items` using default static scheduling.
pub fn each_mut<T, F: fn(&mut T) + Send + Sync>(items: []mut T, body: F)
    panics if true
{
    each_mut_with(items, Options::default(), body);
}

/// Run `body(&mut elem)` in parallel over disjoint elements of `items` with explicit scheduling `opts`.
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

/// Shared payload for [`chunks_mut`] trampolines; internal linkage struct.
@no_const
pub struct ChunksShared<T, F> {
    pub body: F, /// per-window mutating callback
    pub items: *mut T, /// base pointer of mutable slice
    pub total: usize, /// total element count
    pub size: usize, /// window size in elements
}

/// Chunk trampoline for [`chunks_mut`]; internal linkage hook.
///
/// Safety: `e` must point to a [`ChunkEnv`] whose batch payload is a live `ChunksShared<T, F>`.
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
                n = total - at;
            }
            b(SliceMut::<T> { ptr: items + at, len: n });
        }
    }
    finish(ce);
}

/// Process non-overlapping mutable windows of `size` elements in parallel (the last window may be shorter).
///
/// Panics: `size == 0`.
pub fn chunks_mut<T, F: fn([]mut T) + Send + Sync>(items: []mut T, size: usize, body: F)
    panics if true
{
    chunks_mut_with(items, size, Options::default(), body);
}

/// Process mutable windows of `size` elements in parallel with explicit scheduling `opts`.
///
/// Panics: `size == 0`.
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
    let mut o = opts;
    if o.grain_size == 0 {
        o.grain_size = 1;
    }
    unsafe dispatch(nchunks, o, chunks_mut_chunk::<T, F>, &mut sh);
}

/// Shared payload for [`reduce`] trampolines; internal linkage struct.
@no_const
pub struct ReduceShared<T, A, MK, FOLD> {
    pub make: MK, /// per-chunk identity constructor
    pub fold: FOLD, /// element folding function
    pub items: *const T, /// base pointer of input slice
    pub out: *mut A, /// per-chunk accumulator output array indexed by `ChunkEnv.idx`
}

/// Chunk trampoline for [`reduce`]; internal linkage hook.
///
/// Safety: `e` must point to a [`ChunkEnv`] whose batch payload is a live `ReduceShared<T, A, MK, FOLD>`.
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
    (*sh).out[(*ce).idx] = acc;
    finish(ce);
}

/// Reduce `items` in parallel by creating a per-chunk accumulator with `make`, folding with
/// `fold`, and merging chunk results with associative `combine`.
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

@no_const
struct ReduceBuf<A>
    invariant self.heap == null || Global::owns(self.heap, self.heap_bytes, alignof(A))
{
    stack: Uninit<Array<A, REDUCE_STACK_SLOTS>>,
    heap: *mut A,
    heap_bytes: usize,
    nslots: usize,
    next: usize,
    ready: bool,
}

extend<A> ReduceBuf<A> {
    fn new(nslots: usize) ReduceBuf<A>
        panics if true
    {
        let mut heap: *mut A = null;
        let mut heap_bytes: usize = 0;
        if unlikely(nslots > REDUCE_STACK_SLOTS) {
            heap_bytes = array_bytes::<A>(nslots);
            let mut g = Global {};
            heap = (unsafe g.alloc(heap_bytes, alignof(A))) as *mut A;
        }
        return ReduceBuf::<A> {
            stack: Uninit::<Array<A, REDUCE_STACK_SLOTS>> { none: 0 },
            heap: heap,
            heap_bytes: heap_bytes,
            nslots: nslots,
            next: 0,
            ready: false,
        };
    }

    fn ptr(self: &mut ReduceBuf<A>) *mut A {
        if likely(self.heap == null) {
            return (unsafe {
                (&mut self.stack.value) as *mut Array<A, REDUCE_STACK_SLOTS>
            }) as *mut A;
        }
        return self.heap;
    }
}

extend<A> ReduceBuf<A> as Free {
    pub fn free(self: &mut ReduceBuf<A>) {
        if unlikely(self.ready && self.next < self.nslots) {
            let p = self.ptr();
            let mut k = self.next;
            while k < self.nslots {
                let vp = (&mut unsafe p[k]) as *mut A;
                vp.free();
                k = k + 1;
            }
        }
        if unlikely(self.heap != null) {
            let mut g = Global {};
            unsafe g.dealloc(self.heap, self.heap_bytes, alignof(A));
            self.heap = null;
        }
    }
}

/// Parallel reduction with explicit scheduling `opts`.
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
        return make();
    }
    if nslots == 1 {
        let mut acc = make();
        for i in 0..n {
            acc = fold(acc, &items[i]);
        }
        return acc;
    }
    let mut buf = ReduceBuf::<A>::new(nslots);
    let out = buf.ptr();
    let mut sh = ReduceShared::<T, A, MK, FOLD> { make: make, fold: fold, items: items.as_ptr(), out: out };
    unsafe dispatch_chunks(n, nslots, opts, reduce_chunk::<T, A, MK, FOLD>, &mut sh);
    buf.ready = true;
    let mut acc = unsafe {
        out[0]
    };
    buf.next = 1;
    while buf.next < nslots {
        let part = unsafe {
            out[buf.next]
        };
        buf.next = buf.next + 1;
        acc = combine(acc, part);
    }
    return acc;
}

/// Associative algebraic monoid for ordered chunked parallel reductions (need not be commutative).
pub interface Monoid {
    /// Return the two-sided identity element of the monoid.
    fn empty() Self;
    /// Associatively combine `self` (left) with `other` (right).
    fn combine(self: Self, other: Self) Self;
}

/// Shared payload for [`reduce_monoid`] trampolines; internal linkage struct.
@no_const
pub struct MonoidFoldShared<T, M, FOLD> {
    pub fold: FOLD, /// left-to-right element folding function
    pub items: *const T, /// base pointer of input slice
    pub out: *mut M, /// per-chunk summary output array
}

/// Ordered chunk trampoline for [`reduce_monoid_with`]; internal linkage hook.
///
/// Safety: `e` must point to a [`ChunkEnv`] whose batch payload is a live `MonoidFoldShared<T, M, FOLD>`.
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

/// Shared payload for [`map_reduce_monoid`] trampolines; internal linkage struct.
@no_const
pub struct MonoidMapShared<T, M, MAP> {
    pub map: MAP, /// per-element mapping function into `M`
    pub items: *const T, /// base pointer of input slice
    pub out: *mut M, /// per-chunk summary output array
}

/// Ordered chunk trampoline for [`map_reduce_monoid_with`]; internal linkage hook.
///
/// Safety: `e` must point to a [`ChunkEnv`] whose batch payload is a live `MonoidMapShared<T, M, MAP>`.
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

/// Perform an ordered left-to-right parallel reduction over an associative [`Monoid`].
pub fn reduce_monoid<T, M: Monoid + Send, FOLD: fn(M, &T) M + Send + Sync>(items: []T, fold: FOLD) M
    panics if true
{
    return reduce_monoid_with::<T, M, FOLD>(items, Options::default(), fold);
}

/// Ordered parallel [`Monoid`] reduction with tuning `opts` (`schedule` is forced to `Schedule::Static`).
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
    let mut buf = ReduceBuf::<M>::new(nslots);
    let out = buf.ptr();
    let mut sh = MonoidFoldShared::<T, M, FOLD> { fold: fold, items: items.as_ptr(), out: out };
    unsafe dispatch_chunks(n, nslots, ordered, monoid_fold_chunk::<T, M, FOLD>, &mut sh);
    buf.ready = true;
    let mut acc = unsafe {
        out[0]
    };
    buf.next = 1;
    while buf.next < nslots {
        let part = unsafe {
            out[buf.next]
        };
        buf.next = buf.next + 1;
        acc = acc.combine(part);
    }
    return acc;
}

/// Map each element into an associative [`Monoid`] and reduce strictly left-to-right in parallel.
pub fn map_reduce_monoid<T, M: Monoid + Send, MAP: fn(&T) M + Send + Sync>(items: []T, map: MAP) M
    panics if true
{
    return map_reduce_monoid_with::<T, M, MAP>(items, Options::default(), map);
}

/// Ordered parallel [`Monoid`] map-reduce with tuning `opts` (`schedule` is forced to `Schedule::Static`).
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
    let mut buf = ReduceBuf::<M>::new(nslots);
    let out = buf.ptr();
    let mut sh = MonoidMapShared::<T, M, MAP> { map: map, items: items.as_ptr(), out: out };
    unsafe dispatch_chunks(n, nslots, ordered, monoid_map_chunk::<T, M, MAP>, &mut sh);
    buf.ready = true;
    let mut acc = unsafe {
        out[0]
    };
    buf.next = 1;
    while buf.next < nslots {
        let part = unsafe {
            out[buf.next]
        };
        buf.next = buf.next + 1;
        acc = acc.combine(part);
    }
    return acc;
}

/// Type-erased heterogeneous section entry; internal linkage struct.
@no_const
pub struct SectionJob {
    pub entry: fn(*mut void) void, /// monomorphized section trampoline
    pub env: *mut void, /// heap-boxed section closure freed by `entry`
}

extend SectionJob {
    fn new(entry: fn(*mut void) void, env: *mut void) SectionJob
        requires pre_of(entry, env)
    {
        return SectionJob { entry: entry, env: env };
    }
}

/// Builder handed to [`sections`] for registering independent heterogeneous closures.
@no_const
pub struct Sections {
    pub entries: Vector<SectionJob>, /// registered type-erased section jobs
}

/// Trampoline executing and freeing one boxed closure registered via [`Sections::add`]; internal linkage hook.
///
/// Safety: `env` must be a uniquely owned `Global` allocation of `F`.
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
    /// Register an independent closure to execute in parallel when [`sections`] runs.
    pub fn add<F: fn() + Send + Sync>(self: &mut Sections, f: F)
        panics if true
        ensures self.entries.len() == old(self.entries.len()) + 1
    {
        let mut g = Global {};
        let slot = (unsafe g.alloc(sizeof(F), alignof(F))) as *mut F;
        unsafe slot[0] = f;
        self.entries.push(SectionJob::new(unsafe section_entry::<F>, slot));
    }
    /// Return the number of registered sections.
    pub fn len(self: &Sections) usize
        ensures |r| r == self.entries.len()
    {
        return self.entries.len();
    }
}

/// Shared payload for [`sections_chunk`]; internal linkage struct.
@no_const
pub struct SectionsShared {
    pub jobs: *const SectionJob, /// read-only array of registered section jobs
}

/// Chunk trampoline executing dynamic-scheduled sections; internal linkage hook.
///
/// Safety: `e` must point to a [`ChunkEnv`] whose batch payload is a live [`SectionsShared`].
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

/// Build a set of independent sections via `build` and run them in parallel with dynamic 1-unit grain.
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
}
