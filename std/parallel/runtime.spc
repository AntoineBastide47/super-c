// M:N stackful coroutine scheduler: lazily started fixed pool of OS worker threads running
// `launch` tasks and data-parallel jobs. Provides work-stealing deques, Vyukov injection ring,
// timer heap, single-winner park/wake protocol, cooperative cancellation, deadlock reporting,
// and bounded shutdown.

import atomic;
import stdlib;
import string as cstring;
import sc_runtime;
import std::parallel::platform as platform;
import std::mem::cache as mem_cache;
import std::mem::ptr;
import std::platform::numa as pnuma;
import std::platform::vm as vm;

extern "C" {
    fn sc_lk_bt_pause() void;
    fn sc_lk_bt_resume() void;
    fn __sc_set_preempt_hook(f: fn() void) void;
    fn __sc_set_cancel_hook(f: fn() i32) void;
    fn __sc_set_task_id(id: u64) void;
}

const STACK_SIZE_DEFAULT: usize = 262144;
static mut G_STACK_SIZE: usize = 0;
const POOL_BUDGET_DEFAULT: usize = 268435456;
static mut G_POOL_BUDGET: usize = 268435456;
/// Maximum inline closure bytes carried directly inside a [`Coroutine`] record (`spawn_coroutine_env`).
pub const ENV_INLINE: usize = 48;

/// Wake reason: park has not yet been claimed.
pub const WR_NONE: u32 = 0;
/// Wake reason: ordinary notification from a synchronization primitive.
pub const WR_NOTIFY: u32 = 1;
/// Wake reason: monotonic timer deadline expired.
pub const WR_TIMEOUT: u32 = 2;
/// Wake reason: cooperative cancellation request claimed the park.
pub const WR_CANCEL: u32 = 3;
/// Wake reason: runtime shutdown claimed the park.
pub const WR_SHUTDOWN: u32 = 4;
/// Wake reason: I/O reactor or proactor completion.
pub const WR_IO: u32 = 5;
/// Wake reason: blocking-pool call completed.
pub const WR_BLOCKING: u32 = 6;
const WR_BITS: u32 = 3;
const WR_MASK: u32 = 7;
static_assert(WR_BLOCKING <= WR_MASK, "every wake reason must fit the park_state claim bits");
static_assert(WR_NONE == 0, "an open park must read as unclaimed");

/// Park phase: coroutine is running normally, not in a park transition.
pub const PH_NOT_PARKING: u32 = 0;
/// Park phase: `park_begin` issued a token; waiting to enter context switch.
pub const PH_PREPARING: u32 = 1;
/// Park phase: coroutine is switching context back to its worker scheduler.
pub const PH_SWITCHING: u32 = 2;
/// Park phase: coroutine context is saved and commit callback completed.
pub const PH_PARKED: u32 = 3;
/// Park phase: a waker claimed the park and scheduled the coroutine to resume.
pub const PH_RESUMING: u32 = 4;
static_assert(PH_RESUMING <= WR_MASK, "every park phase must fit the park_phase tag bits");

/// Task lifecycle state: queued and waiting for a worker.
pub const TS_RUNNABLE: i32 = 0;
/// Task lifecycle state: executing on a worker (or parked when `park_phase` is parked).
pub const TS_RUNNING: i32 = 1;
/// Task lifecycle state: unwinding after accepting cancellation.
pub const TS_CLEANING: i32 = 2;
/// Task lifecycle state: body finished and awaiting slot release.
pub const TS_COMPLETED: i32 = 3;

/// Cancellation state: no cancellation requested.
pub const CS_NONE: i32 = 0;
/// Cancellation state: cancellation requested, not yet observed by the task.
pub const CS_REQUESTED: i32 = 1;
/// Cancellation state: task accepted cancellation and is unwinding.
pub const CS_ACCEPTED: i32 = 2;
/// Cancellation state: cancelled task finished cleanup.
pub const CS_FINISHED: i32 = 3;

/// Cancellation reason: none.
pub const CR_NONE: u32 = 0;
/// Cancellation reason: explicit user cancellation request.
pub const CR_USER: u32 = 1;
/// Cancellation reason: runtime shutdown.
pub const CR_SHUTDOWN: u32 = 2;
/// Cancellation reason: structured concurrency policy (e.g., sibling failure or deadline).
pub const CR_POLICY: u32 = 3;

/// Diagnostic wait kind: not waiting.
pub const WK_NONE: i32 = 0;
/// Diagnostic wait kind: blocked on a mutex.
pub const WK_MUTEX: i32 = 1;
/// Diagnostic wait kind: blocked on a condition variable.
pub const WK_CONDVAR: i32 = 2;
/// Diagnostic wait kind: blocked sending on a channel.
pub const WK_CHANNEL_SEND: i32 = 3;
/// Diagnostic wait kind: blocked receiving from a channel.
pub const WK_CHANNEL_RECV: i32 = 4;
/// Diagnostic wait kind: blocked in multi-arm `select`.
pub const WK_SELECT: i32 = 5;
/// Diagnostic wait kind: sleeping on a timer.
pub const WK_SLEEP: i32 = 6;
/// Diagnostic wait kind: waiting on I/O readiness or completion.
pub const WK_IO: i32 = 7;
/// Diagnostic wait kind: waiting on the blocking thread pool.
pub const WK_BLOCKING: i32 = 8;
/// Diagnostic wait kind: waiting on a `WaitGroup`.
pub const WK_WAIT_GROUP: i32 = 9;
/// Diagnostic wait kind: waiting on a `Semaphore`.
pub const WK_SEMAPHORE: i32 = 10;
/// Diagnostic wait kind: waiting on a `Barrier`.
pub const WK_BARRIER: i32 = 11;
/// Diagnostic wait kind: waiting on an `RwLock`.
pub const WK_RWLOCK: i32 = 12;
/// Diagnostic wait kind: waiting for a child task or task group to join.
pub const WK_TASK_JOIN: i32 = 13;

/// Maximum simultaneously held lock addresses tracked per task for deadlock cycle detection.
pub const HELD_LOCKS_MAX: usize = 16;

const SLOT_NONE: u32 = 4294967295;

/// Intrusive scheduler run-queue header shared by [`Coroutine`] (`RK_COROUTINE`) and
/// caller-owned data-parallel jobs (`RK_JOB`).
@no_const
pub struct Runnable {
    /// Intrusive next pointer used by overflow and yield queues.
    pub next: *mut Runnable,
    /// Closure or chunk trampoline invoked by the worker.
    pub entry: fn(*mut void) void,
    /// Closure environment or caller-owned chunk descriptor passed to `entry`.
    pub env: *mut void,
    /// Process-unique 1-based task identifier for panics and diagnostics.
    pub id: u64,
    /// Discriminator: [`RK_COROUTINE`] or [`RK_JOB`].
    pub kind: u32,
    /// Alignment padding.
    pub pad: u32,
}

/// [`Runnable::kind`] value identifying a stackful [`Coroutine`] record.
pub const RK_COROUTINE: u32 = 0;
/// [`Runnable::kind`] value identifying a caller-owned non-parking job record.
pub const RK_JOB: u32 = 1;

/// Stackful coroutine control block pooled across tasks on its own guard-paged stack.
///
/// `run` sits at offset 0 (`@ordered`) so `*mut Coroutine` casts directly to `*mut Runnable`.
@no_const
pub struct Coroutine {
    @ordered
    /// Embedded runnable header (must remain first field).
    pub run: Runnable,
    /// Saved register context pointer (`&ctx_mem` inline, or heap-allocated on fallback targets).
    pub ctx: *mut void,
    /// Low usable base address of the guard-paged stack mapping.
    pub stack: *mut void,
    /// Usable stack size in bytes (used for reuse and release).
    pub stack_size: usize,
    /// Atomic flag set when the coroutine body returns.
    pub done: i32,
    /// Non-zero while idle in the pool with stack pages madvised/decommitted.
    pub trimmed: i32,
    /// Active worker scheduler context pointer while switched in.
    pub sched_ctx: *mut void,
    /// Park hand-off callback executed on the worker after saving coroutine context.
    pub commit_fn: fn(*mut void) void,
    /// Argument forwarded to `commit_fn`.
    pub commit_arg: *mut void,
    /// Non-zero when yielding rather than parking, instructing the worker to re-enqueue.
    pub commit_requeue: i32,
    /// Non-zero once the initial stack context has been initialized.
    pub inited: i32,
    /// Atomic single-winner claim word: `(park_generation << WR_BITS) | wake_reason`.
    pub park_state: u32,
    /// Index in the scheduler's timer min-heap, or `-1` when unarmed.
    pub theap: i32,
    /// Armed monotonic wake deadline in nanoseconds.
    pub deadline: u64,
    /// Park generation token for the active park.
    pub tm_token: u32,
    /// Task registry slot index, or `SLOT_NONE` for jobs.
    pub slot: u32,
    /// Atomic `TS_*` lifecycle state.
    pub tstate: i32,
    /// Atomic `CS_*` cancellation state.
    pub cancel: i32,
    /// Atomic `CR_*` reason retained from the first cancellation request.
    pub cancel_reason: u32,
    /// Atomic `WR_CANCEL` or `WR_SHUTDOWN` wake reason used to claim a cancellable park.
    pub cancel_wake: u32,
    /// Atomic `(token << WR_BITS) | PH_*` park phase word.
    pub park_phase: u32,
    /// Atomic flag indicating whether the current park accepts cancellation wakes.
    pub park_cancellable: i32,
    /// Re-entrant cancellation-mask nesting depth (owner thread only).
    pub cmask: i32,
    /// Re-entrant preemption-mask nesting depth (owner thread only).
    pub pmask: i32,
    /// Atomic `WK_*` wait category for diagnostics.
    pub wait_kind: i32,
    /// Atomic wait target address for diagnostics.
    pub wait_obj: usize,
    /// Inherited task-scoped `within(...)` monotonic deadline in nanoseconds (`0` = none).
    pub scope_deadline: u64,
    /// Atomic count of in-flight worker park hand-off tails referencing this block.
    pub handoff: i32,
    /// Non-zero when the last checked call edge-returned poison during cancellation unwind.
    pub unwound: i32,
    /// Inline saved context storage when platform context fits.
    pub ctx_mem: Array<u64, 2>,
    /// Inline closure storage (`ENV_INLINE` bytes, 8-byte aligned).
    pub env_mem: Array<u64, 6>,
    /// Cancellation-source membership list unlinked before block recycling.
    pub memb: Membership,
    /// Task-local `std::alloc::stack` region pointer, or `null`.
    pub stk: *mut void,
    /// Atomic task ID known to hold or unblock the wait target (`0` if unknown).
    pub wait_holder: u64,
    /// Atomic auxiliary diagnostic counter (e.g., active channel senders).
    pub wait_aux_a: u64,
    /// Atomic auxiliary diagnostic counter (e.g., active channel receivers).
    pub wait_aux_b: u64,
    /// Atomic count of valid entries in `held_locks`.
    pub held_len: u32,
    /// Lock addresses currently held by this task for deadlock cycle detection.
    pub held_locks: Array<usize, 16>,
}

/// Per-task cancellation-source membership list with inline storage for the first record.
pub struct Membership {
    /// Head pointer of registered membership nodes, or `null` when empty.
    pub head: *mut void,
    /// Cleanup hook installed on first registration and invoked at task completion.
    pub hook: fn(*mut Membership) void,
    /// Inline storage for the first membership record so one registration allocates nothing.
    pub inline_mem: Array<u64, 6>,
}

static_assert(sizeof(Array<u64, 6>) == ENV_INLINE, "env_mem must hold ENV_INLINE bytes");

/// Generation-checked handle identifying one live slot in the task registry.
pub struct TaskKey {
    /// Registry slot index (`SLOT_NONE` when not a registered task).
    pub slot: u32,
    /// Monotonic slot generation rejecting stale keys after slot reuse.
    pub gen: u32,
}

/// Diagnostic snapshot row capturing the identity, lifecycle, and wait state of one live task.
pub struct TaskInfo {
    /// Registry key of the task.
    pub key: TaskKey,
    /// Process-unique 1-based task ID.
    pub id: u64,
    /// Snapshot `TS_*` lifecycle state.
    pub state: i32,
    /// Snapshot `PH_*` park phase.
    pub phase: u32,
    /// Snapshot `CS_*` cancellation state.
    pub cancel: i32,
    /// Snapshot `CR_*` cancellation reason.
    pub cancel_reason: u32,
    /// Snapshot `WK_*` wait category.
    pub wait_kind: i32,
    /// Snapshot wait target address.
    pub wait_obj: usize,
    /// Snapshot lock or resource holder task ID (`0` if unknown).
    pub wait_holder: u64,
    /// Snapshot auxiliary diagnostic count A.
    pub wait_aux_a: u64,
    /// Snapshot auxiliary diagnostic count B.
    pub wait_aux_b: u64,
    /// Snapshot lock addresses held by this task.
    pub held_locks: Array<usize, 16>,
    /// Number of valid entries in `held_locks`.
    pub held_len: u32,
    /// Whether the task is parked non-cancellably or running under a cancellation mask.
    pub masked: bool,
    /// Whether the coroutine body has returned.
    pub done: bool,
    /// Number of park hand-off tails still running on this block.
    pub handoff: i32,
}

const SLOT_READER_MASK: u64 = 0x7FFFu64;
const SLOT_WRITING: u64 = 0x8000u64;
const SLOT_GEN_STEP: u64 = 0x10000u64;

// Per-task slot in the global segmented `Registry` supporting lock-free cancellation and inspection.
// `state` implements a seqlock-plus-generation counter: odd values indicate an in-progress slot
// recycle/write; upper bits carry the ABA generation matched against `TaskKey`.
@no_const
struct TaskSlot
    invariant self.co == null || Global::owns(self.co, co_bytes(), CO_ALIGN)
{
    co: *mut Coroutine, // live coroutine occupying this slot, or null when free
    pub state: u64, // seqlock + generation tag (`bit 0` = writer active)
    pub next_free: i64, // intrusive freelist link index inside `Registry`, or -1
}

const REG_SEG_SIZE: usize = 256;
const REG_MAX_SEGS: usize = 4096;
static_assert(REG_SEG_SIZE * REG_MAX_SEGS >= 1000000, "the registry must hold a large fan-out");

// Segmented global registry of all live coroutine slots (`TaskSlot`), protected on growth/free-list
// mutations by `spin` while readers access immutable segment vectors lock-free via seqlocks.
@no_const
struct Registry {
    pub segs: Vector<Vector<TaskSlot>>, // fixed-size segments so existing `*mut TaskSlot` pointers never invalidate
    pub len: usize, // total slots allocated across all segments
    pub max: usize, // hard slot cap
    pub free_head: i64, // head index of the recycled-slot freelist, or -1
    pub spin: i32, // spinlock protecting `segs` growth and `free_head`
}

static mut G_REG: *mut Registry = null
    invariant G_REG == null || Global::owns(G_REG, sizeof(Registry), alignof(Registry));
static mut G_REG_PUB: usize = 0;

const DEQUE_CAP: usize = 256;
const INJ_CAP: usize = 16384;
const INJ_MASK: usize = INJ_CAP - 1;

@inline
const fn inj_slot_idx(pos: usize) usize {
    let raw = pos & INJ_MASK;
    return raw << 3 & INJ_MASK | raw >> 11;
}
const POOL_SHARDS: usize = 8;
const POOL_SHARD_MASK: usize = POOL_SHARDS - 1;
const BATCH_MAX: usize = 16;
const STEAL_MAX: usize = 32;
const CLAIM_RETRY: i32 = 4;
const Y_MAX: i32 = 32;
const STASH_MAX: i32 = 16;
const WASM_STASH_MAX: i32 = 64;
const WASM_POOL_CAP: i32 = 4096;

@platform(!wasm)
const SPIN_MAX: i32 = 2048;
@platform(!wasm)
const SPIN_IDLE: i32 = 512;
@platform(!wasm)
const SPIN_WOKE_IDLE: i32 = 32;
@platform(!wasm)
const SPIN_MIN: i32 = 64;

@platform(wasm)
const SPIN_MAX: i32 = 128;
@platform(wasm)
const SPIN_IDLE: i32 = 32;
@platform(wasm)
const SPIN_WOKE_IDLE: i32 = 16;
@platform(wasm)
const SPIN_MIN: i32 = 16;

const RN_STEAL_SPINS: i32 = 16;
const YQ_EVERY: u32 = 16;
const INJ_EVERY: u32 = 61;
const ID_BLOCK: u64 = 64;
const PROBE_EVERY: i32 = 1;
const RT_STATS: bool = false;
const RT_HOOKS: bool = false;
const LINE: usize = mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE;

@platform(wasm)
const WORKER_PAD_WORDS: usize = 7;

@platform(!wasm)
const WORKER_PAD_WORDS: usize = 1;

@arch(x86_64 | aarch64 | wasm32)
static_assert(sizeof(Worker) % LINE == 0, "Worker must be whole cache lines: adjust its padding");
@arch(x86_64 | aarch64 | wasm32)
static_assert(sizeof(Parker) % LINE == 0, "Parker must be whole cache lines: adjust its padding");

/// Returns whether scheduler statistics collection is compiled in.
pub const fn sched_stats_on() bool {
    return RT_STATS;
}

/// Process-wide scheduler counters summed over all workers (all zero unless [`sched_stats_on`] is true).
pub struct SchedStats {
    /// Tasks pushed onto a worker's local deque.
    pub pushes: u64,
    /// Pushes that spilled to the injection queue because the local deque was full.
    pub spills: u64,
    /// Tasks popped from a worker's local deque.
    pub pops: u64,
    /// Cumulative local deque occupancy sampled at each pop (divide by `pops` for mean).
    pub occupancy: u64,
    /// Work-stealing search invocations.
    pub steal_searches: u64,
    /// Victim deques probed during stealing.
    pub steal_probes: u64,
    /// Successful steals from a victim deque.
    pub steals: u64,
    /// Injection-queue slow-path lock acquisitions by takers.
    pub inj_locks: u64,
    /// Batches taken from the injection queue.
    pub inj_takes: u64,
    /// Tasks enqueued onto a worker's private FIFO yield queue.
    pub yields: u64,
    /// Yields that spilled from the private yield queue to the injection queue.
    pub yield_spills: u64,
    /// Parked worker wakeup signals issued.
    pub wakes: u64,
    /// Times a worker parked waiting for work.
    pub parks: u64,
    /// Spin iterations spent searching for work before parking.
    pub spin_iters: u64,
    /// Cycle counter delta spent searching between tasks.
    pub search_cycles: u64,
    /// Coroutine blocks reused from a worker's local stash without locking.
    pub stash_hits: u64,
    /// Shared task-block pool shard lock acquisitions.
    pub pool_locks: u64,
    /// Fresh coroutine blocks and guard-paged stacks mapped from the OS.
    pub block_allocs: u64,
}

extend SchedStats {
    /// Returns a zero-initialized [`SchedStats`] record.
    pub const fn zero() SchedStats {
        return SchedStats {
            pushes: 0,
            spills: 0,
            pops: 0,
            occupancy: 0,
            steal_searches: 0,
            steal_probes: 0,
            steals: 0,
            inj_locks: 0,
            inj_takes: 0,
            yields: 0,
            yield_spills: 0,
            wakes: 0,
            parks: 0,
            spin_iters: 0,
            search_cycles: 0,
            stash_hits: 0,
            pool_locks: 0,
            block_allocs: 0,
        };
    }
}

/// Returns whether race-hunt scheduling hooks are compiled in.
pub const fn sched_hooks_on() bool {
    return RT_HOOKS;
}

/// Race-hunt hook fired after a thief reads a victim batch and before its head CAS.
pub const HOOK_STEAL_READ: i32 = 1;
static mut G_HOOK_POINT: i32 = 0;
static mut G_HOOK_NS: u64 = 0;

/// Arms race-hunt hook `point` so the first thread reaching it spins for `ns` nanoseconds.
pub fn sched_hook_arm(point: i32, ns: u64) {
    unsafe atomic::store_u64(&mut G_HOOK_NS, ns, 0);
    unsafe atomic::store_i32(&mut G_HOOK_POINT, point, 2);
}

/// Spins for the armed delay when `point` matches the active race-hunt hook.
pub fn hook_delay(point: i32) {
    if unsafe atomic::load_i32(&mut G_HOOK_POINT, 1) != point {
        return;
    }
    let until = platform::now_ns() + unsafe atomic::load_u64(&mut G_HOOK_NS, 0);
    while platform::now_ns() < until {
        sc_runtime::sc_rt_cpu_relax();
    }
}

static mut G_STATS_EXT: SchedStats = SchedStats::zero();

/// Cache-line-aligned per-worker state holding the local Chase-Lev deque, yield queue,
/// recycled block stash, and per-worker completion counters.
@no_const
@ordered
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
pub struct Worker {
    // Keep ring pointers and head/tail on line 0; counters sit on following lines to avoid false sharing.
    /// Power-of-two ring buffer storage for the local work-stealing deque.
    pub buf: Vector<*mut Runnable>,
    /// Atomic deque head index CAS'd by both owner and thieves.
    pub head: usize,
    /// Atomic deque tail index written only by the owning worker.
    pub tail: usize,
    /// Per-worker xorshift PRNG state for victim selection.
    pub rng: u64,
    /// Dequeue tick counter used to poll the global injection queue periodically for fairness.
    pub tick: u32,
    /// Zero-based worker index within the scheduler.
    pub idx: usize,
    /// Back-pointer to the owning [`Scheduler`].
    pub sched: *mut Scheduler,
    /// Head of the worker's lock-free local stash of recycled [`Coroutine`] blocks.
    pub bhead: *mut Coroutine,
    /// Atomic count of blocks held in the worker's local stash.
    pub blen: i32,
    /// Head of the worker's private FIFO yield queue.
    pub yhead: *mut Runnable,
    /// Tail of the worker's private FIFO yield queue.
    pub ytail: *mut Runnable,
    /// Length of the private yield queue (spills above `Y_MAX`).
    pub ylen: i32,
    /// Atomic LIFO single-slot next-to-run pointer (`*mut Runnable` address).
    pub runnext: usize,
    /// Padding to separate hot deque/`runnext` fields from completion counters.
    pub pad: Array<u64, WORKER_PAD_WORDS>,
    /// Atomic count of tasks completed on this worker.
    pub done: u64,
    /// Atomic count of cancelled tasks completed on this worker.
    pub cancelled: u64,
    /// Atomic count of tasks spawned on this worker.
    pub spawned: u64,
    /// Next task ID in this worker's pre-allocated ID chunk.
    pub id_next: u64,
    /// Exclusive upper bound of this worker's pre-allocated task ID chunk.
    pub id_end: u64,
    /// Per-worker scheduler statistics counters.
    pub st: SchedStats,
}

const PK_ARMED: i32 = 0;
const PK_NOTIFIED: i32 = 1;
const PK_PARKED: i32 = 2;
const PK_WAKING: i32 = 3;
const PK_AWAKE: i32 = 4;

const SPIN_NONE: i32 = 0;
const SPIN_ACTIVE: i32 = 1;
const SPIN_WAKING: i32 = 2;

/// Cache-line-aligned per-worker futex parking word.
@no_const
@ordered
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
pub struct Parker {
    /// Atomic `PK_*` worker parking state.
    pub state: i32,
}

/// Entry in the scheduler's monotonic timer min-heap.
@no_const
pub struct TimerEntry {
    /// Monotonic wake deadline in nanoseconds.
    pub deadline: u64,
    /// Monotonic arm sequence breaking equal-deadline ties deterministically.
    pub seq: u64,
    /// Parked coroutine to wake when `deadline` elapses.
    pub co: *mut Coroutine,
    /// Park token matched against `co.park_state` to ignore stale timers.
    pub token: u32,
    /// Alignment padding.
    pub pad: u32,
}

const TH_NONE: i32 = -1;
const TIMER_INIT_CAP: usize = 64;
const TIMER_MAX: usize = REG_SEG_SIZE * REG_MAX_SEGS;
const PROMOTE_BATCH: i32 = 1024;
const CO_ALIGN: usize = 128;
const fn co_bytes() usize {
    return (sizeof(Coroutine) + CO_ALIGN - 1) / CO_ALIGN * CO_ALIGN;
}

fn co_alloc() *mut Coroutine
    ensures |r| Global::owns(r, co_bytes(), CO_ALIGN)
{
    let mut g = Global {};
    return (unsafe g.alloc(co_bytes(), CO_ALIGN)) as *mut Coroutine;
}

fn co_free(co: *mut Coroutine)
    requires Global::owns(co, co_bytes(), CO_ALIGN)
{
    let mut g = Global {};
    unsafe g.dealloc(co, co_bytes(), CO_ALIGN);
}

const fn sched_bytes() usize {
    return (sizeof(Scheduler) + CO_ALIGN - 1) / CO_ALIGN * CO_ALIGN;
}

fn sched_alloc() *mut Scheduler
    ensures |r| Global::owns(r, sched_bytes(), CO_ALIGN)
{
    let mut g = Global {};
    return (unsafe g.alloc(sched_bytes(), CO_ALIGN)) as *mut Scheduler;
}

fn sched_free(s: *mut Scheduler)
    requires s == null || Global::owns(s, sched_bytes(), CO_ALIGN)
{
    if s != null {
        let mut g = Global {};
        unsafe g.dealloc(s, sched_bytes(), CO_ALIGN);
    }
}

// Owned raw heap buffer of `n` `Copy` elements (used for the scheduler timer min-heap) freed on drop.
struct RawBuf<T: Copy>
    invariant self.n as int * sizeof(T) as int <= isize::MAX as int && (self.p == null || Global::owns(
        self.p,
        self.n * sizeof(T),
        alignof(T),
    ))
{
    p: *mut T,
    n: usize,
}

extend<T: Copy> RawBuf<T> {
    const fn empty() RawBuf<T> {
        return RawBuf::<T> { p: null, n: 0 };
    }

    fn uninit(n: usize) RawBuf<T>
        panics if sizeof(T) != 0 && n as int > isize::MAX as int / sizeof(T) as int
    {
        let mut g = Global {};
        let p = (unsafe g.alloc(array_bytes::<T>(n), alignof(T))) as *mut T;
        return RawBuf::<T> { p: p, n: n };
    }
}

extend<T: Copy> RawBuf<T> as Free {
    fn free(self: &mut RawBuf<T>) {
        if self.p != null {
            let mut g = Global {};
            unsafe g.dealloc(self.p, self.n * sizeof(T), alignof(T));
        }
        self.p = null;
        self.n = 0;
    }
}

/// Single slot in the lock-free Vyukov MPMC injection ring.
@no_const
@ordered
pub struct InjSlot {
    /// Atomic turn counter coordinating producer and consumer access.
    pub seq: usize,
    /// Queued runnable pointer stored when published.
    pub val: *mut Runnable,
}

/// Cache-line-aligned shard of the shared recycled [`Coroutine`] block pool.
@no_const
@ordered
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
pub struct PoolShard {
    /// Head of warm (resident-stack) recycled blocks.
    pub free_head: *mut Coroutine,
    /// Head of cold (trimmed-stack) recycled blocks.
    pub cold_head: *mut Coroutine,
    /// Atomic count of warm and cold blocks in this shard.
    pub len: i32,
    /// Maximum blocks retained by this shard.
    pub cap: i32,
    /// Shard spinlock protecting `free_head` and `cold_head`.
    pub spin: i32,
}

/// Central M:N scheduler state with cache-line-isolated read-only pointers, Vyukov injection
/// ring cursors, overflow fallback queue, spinning coordination, and timer heap.
@no_const
@ordered
pub struct Scheduler
    invariant self.nw as int <= isize::MAX as int / sizeof(Worker) as int
    invariant self.nw as int <= isize::MAX as int / sizeof(Parker) as int
    invariant self.deques == null || Global::owns(self.deques, array_bytes::<Worker>(self.nw), LINE)
    invariant self.parkers == null || Global::owns(self.parkers, array_bytes::<Parker>(self.nw), LINE)
    invariant self.inj_ring == null || Global::owns(self.inj_ring, array_bytes::<InjSlot>(INJ_CAP), LINE)
    invariant self.shards == null || Global::owns(self.shards, array_bytes::<PoolShard>(POOL_SHARDS), LINE)
{
    deques: *mut Worker,
    nw: usize,
    parkers: *mut Parker,
    inj_ring: *mut InjSlot,
    shards: *mut PoolShard,
    /// Cached pointer to `idle` bitmask words avoiding `Vector` indirection.
    pub idle_ptr: *mut u64,
    /// Number of 64-bit words in `idle` (`(nw + 63) / 64`).
    pub idle_words: usize,
    /// Maximum total blocks retained across all shared pool shards.
    pub free_cap: i32,
    /// Maximum blocks retained in each worker's local stash.
    pub stash_max: i32,
    /// Atomic bitmask storage with one bit per idle worker.
    pub idle: Vector<u64>,
    /// OS thread handles for spawned workers.
    pub workers: Vector<*mut void>,
    /// Cache-line padding after read-only fields.
    pub pad_ro: Array<u64, 2>,
    /// Atomic next enqueue position in `inj_ring`.
    pub inj_tail: usize,
    /// Cache-line padding isolating `inj_tail`.
    pub pad_injt: Array<u64, 15>,
    /// Atomic next dequeue position in `inj_ring`.
    pub inj_head: usize,
    /// Atomic count of queued tasks across `inj_ring` and the overflow list.
    pub inj_len: i32,
    /// Atomic count of tasks on the overflow linked list.
    pub ovf_len: i32,
    /// Cache-line padding isolating `inj_head`.
    pub pad_injh: Array<u64, 14>,
    /// Head of the overflow injection linked list.
    pub ovf_head: *mut Runnable,
    /// Tail of the overflow injection linked list.
    pub ovf_tail: *mut Runnable,
    /// Spinlock guarding the overflow list.
    pub ovf_lock: i32,
    /// Alignment padding for the overflow line.
    pub pad_ovf0: i32,
    /// Cache-line padding isolating overflow list state.
    pub pad_ovf: Array<u64, 13>,
    /// Atomic flag indicating an active spinning worker searching for work.
    pub spinning: i32,
    /// Atomic adaptive spin budget (`SPIN_MIN..SPIN_MAX`).
    pub spin_budget: i32,
    /// Atomic flag set once shutdown has commenced.
    pub shutting_down: i32,
    /// Alignment padding for the spinning line.
    pub pad_spin0: i32,
    /// Cache-line padding isolating spinning/shutdown state.
    pub pad_spin: Array<u64, 14>,
    /// Atomic monotonic timestamp of the last idle pool trim batch.
    pub last_trim: u64,
    /// Three-state inline futex lock guarding the timer heap and `shutting_down`.
    pub timer_lock: i32,
    /// Atomic count of armed timers so workers skip `timer_lock` when empty.
    pub timer_len: i32,
    /// Atomic worker index currently parked on the earliest timer deadline, or `-1`.
    pub timer_waiter: i32,
    /// Alignment padding for the timer line.
    pub pad_tm0: i32,
    /// Monotonic timer arm sequence counter.
    pub timer_seq: u64,
    timers: RawBuf<TimerEntry>,
}

static mut G_STATE: i32 = 0;
static mut G_SCHED: *mut Scheduler = null
    invariant G_SCHED == null || Global::owns(G_SCHED, sched_bytes(), CO_ALIGN);
static mut G_NWORKERS: usize = 0;
static mut G_NEXT_ID: u64 = 0;
static mut G_SPAWNED_EXT: u64 = 0;
static mut G_SPAWNED_BASE: u64 = 0;
static mut G_DONE_BASE: u64 = 0;
static mut G_CANCELLED_BASE: u64 = 0;
static mut G_CLOSED: i32 = 0;
static mut G_SHUTDOWN_TRIED: i32 = 0;

static mut G_TRACE: i32 = 0;
static mut G_DEADLOCK_DETECT: i32 = 0;
static mut G_EXT_WAITERS: i32 = 0;
static mut G_DROP_WAIT_MS: i64 = -1;

@thread_local
static mut TL_SCOPE_DEADLINE: u64 = 0;

@thread_local
static mut TL_ID_NEXT: u64 = 0;
@thread_local
static mut TL_ID_END: u64 = 0;
@thread_local
static mut TL_SHARD_RR: usize = 0;

static mut G_SEED: u64 = 0;
static mut G_SHUFFLE_READY: bool = false;
static mut G_DET: u64 = 0;
static mut G_GATE: i32 = 0;
static mut G_SEEN: i32 = 0;
static mut G_ACTIVE: i32 = 0;

const fn io_noop_poll(_me: usize) bool {
    return false;
}
const fn io_noop_pending(_me: usize) bool {
    return false;
}
const fn io_noop_park(_me: usize, _timeout_ns: i64) bool {
    return false;
}
const fn io_noop_wake(_me: usize) {}
const fn io_noop_exit(_me: usize) {}

static mut G_IO_HOOKS_ON: i32 = 0;
static mut G_IO_POLL: fn(usize) bool = io_noop_poll;
static mut G_IO_PENDING: fn(usize) bool = io_noop_pending;
static mut G_IO_PARK: fn(usize, i64) bool = io_noop_park;
static mut G_IO_WAKE: fn(usize) void = io_noop_wake;
static mut G_IO_EXIT: fn(usize) void = io_noop_exit;

/// Installs per-worker completion I/O poll/park/wake hooks for the worker loop.
///
/// Safety: Hooks must remain valid until [`clear_io_hooks`] is called during teardown.
pub unsafe fn set_io_hooks(
    poll: fn(usize) bool,
    pending: fn(usize) bool,
    park: fn(usize, i64) bool,
    wake: fn(usize) void,
    on_exit: fn(usize) void,
) {
    {
        G_IO_POLL = poll;
        G_IO_PENDING = pending;
        G_IO_PARK = park;
        G_IO_WAKE = wake;
        G_IO_EXIT = on_exit;
        atomic::store_i32(&mut G_IO_HOOKS_ON, 1, 2);
    }
}

/// Removes per-worker completion I/O hooks during teardown.
///
/// Safety: Must be called only after no in-flight I/O completions depend on the hooks.
pub unsafe fn clear_io_hooks() {
    {
        atomic::store_i32(&mut G_IO_HOOKS_ON, 0, 2);
        G_IO_POLL = io_noop_poll;
        G_IO_PENDING = io_noop_pending;
        G_IO_PARK = io_noop_park;
        G_IO_WAKE = io_noop_wake;
        G_IO_EXIT = io_noop_exit;
    }
}

/// Wakes every futex-parked or ring-parked worker thread so shutdown or drain reaches all rings.
///
/// Safety: Scheduler global state must be initialized or null.
pub unsafe fn wake_all_workers() {
    let s = running();
    if s == null {
        return;
    }
    let nw = (*s).nw;
    for i in 0..nw {
        wake_parked(s, i);
        if unlikely(atomic::load_i32(&mut G_IO_HOOKS_ON, 1) != 0) {
            let wake_fn = G_IO_WAKE;
            wake_fn(i);
        }
    }
}

@noinline
@cold
fn tracing_init() bool {
    let p = &mut unsafe G_TRACE;
    let e = stdlib::getenv("SC_TASK_TRACE");
    let t = if e != null && unsafe *e != 0 as char && unsafe *e != '0' {
        2
    } else {
        1
    };
    unsafe atomic::store_i32(p, t, 0);
    return t == 2;
}

/// Returns whether scheduler event tracing (`SC_TRACE`) is enabled.
pub fn tracing() bool {
    let t = unsafe atomic::load_i32(&mut G_TRACE, 0);
    if likely(t != 0) {
        return t == 2;
    }
    return tracing_init();
}

/// Enables or disables automatic runtime deadlock cycle abort detection.
pub fn set_deadlock_detect(on: bool) {
    unsafe atomic::store_i32(
        &mut G_DEADLOCK_DETECT,
        if on {
            2
        } else {
            1
        },
        0,
    );
}

@noinline
@cold
fn deadlock_detect_init() bool {
    let p = &mut unsafe G_DEADLOCK_DETECT;
    let e = stdlib::getenv("SC_DEADLOCK_DETECT");
    let t = if e != null && unsafe *e != 0 as char && unsafe *e != '0' {
        2
    } else {
        1
    };
    unsafe atomic::store_i32(p, t, 0);
    return t == 2;
}

/// Returns whether automatic runtime deadlock detection is currently active.
pub fn deadlock_detect_on() bool {
    let t = unsafe atomic::load_i32(&mut G_DEADLOCK_DETECT, 0);
    if likely(t != 0) {
        return t == 2;
    }
    return deadlock_detect_init();
}

/// Marks that a plain OS thread is entering a blocking synchronization wait for deadlock tracking.
@noinline
@cold
pub fn ext_wait_enter() {
    if unlikely(deadlock_detect_on()) {
        let _ = unsafe atomic::add_i32(&mut G_EXT_WAITERS, 1, 4);
    }
}

/// Marks that a plain OS thread has left a blocking synchronization wait.
@noinline
@cold
pub fn ext_wait_leave() {
    if unlikely(deadlock_detect_on()) {
        let _ = unsafe atomic::add_i32(&mut G_EXT_WAITERS, -1, 4);
    }
}

/// Returns the configured destructor wait limit in milliseconds (`SC_DROP_WAIT_MS`), or `0`.
pub fn drop_wait_ms() u64 {
    let p = &mut unsafe G_DROP_WAIT_MS;
    let mut v = unsafe atomic::load_i64(p, 0);
    if v < 0 {
        let e = stdlib::get_env("SC_DROP_WAIT_MS");
        v = if e.is_some() {
            switch e.unwrap().as_str().parse_u64() {
                Some(ms) => ms as i64,
                None => 0i64,
            }
        } else {
            0i64
        };
        unsafe atomic::store_i64(p, v, 0);
    }
    return if v > 0 {
        v as u64
    } else {
        0u64
    };
}

/// Returns the active task-scoped `within(...)` monotonic deadline in nanoseconds, or `0`.
pub fn current_deadline() u64 {
    let co = current();
    if co != null {
        return unsafe (*co).scope_deadline;
    }
    return unsafe TL_SCOPE_DEADLINE;
}

/// Returns `true` if the current task has an active `within(...)` deadline that has elapsed.
pub fn deadline_expired() bool {
    let d = current_deadline();
    return d != 0 && platform::now_ns() >= d;
}

/// Enters a task-scoped deadline keeping the tighter of `deadline` and any enclosing deadline,
/// returning the previous deadline to pass to [`scope_deadline_exit`].
pub fn scope_deadline_enter(deadline: u64) u64 {
    let co = current();
    if co != null {
        let prev = unsafe (*co).scope_deadline;
        if prev == 0 || deadline != 0 && deadline < prev {
            unsafe (*co).scope_deadline = deadline;
        }
        return prev;
    }
    let prev = unsafe TL_SCOPE_DEADLINE;
    if prev == 0 || deadline != 0 && deadline < prev {
        unsafe TL_SCOPE_DEADLINE = deadline;
    }
    return prev;
}

/// Restores the task-scoped deadline saved by [`scope_deadline_enter`].
pub fn scope_deadline_exit(prev: u64) {
    let co = current();
    if co != null {
        unsafe (*co).scope_deadline = prev;
        return;
    }
    unsafe TL_SCOPE_DEADLINE = prev;
}

fn det_next() u64 {
    let mut x = unsafe G_DET;
    if x == 0 {
        x = 0x9e3779b97f4a7c15u64;
    }
    x = x ^ x >> 12;
    x = x ^ x << 25;
    x = x ^ x >> 27;
    unsafe G_DET = x;
    return x.wrapping_mul(0x2545F4914F6CDD1Du64);
}

/// Emits one trace line recording `event` for task `id` when [`tracing`] is enabled.
@noinline
@cold
pub fn trace(event: str, id: u64) {
    eprintln("[task {}] {}", id, event);
}

const fn commit_nop(_p: *mut void) {}

fn next_task_id_w(w: *mut Worker) u64 {
    if w == null {
        let _ = unsafe atomic::add_u64(&mut G_SPAWNED_EXT, 1, 0);
        if unlikely(unsafe TL_ID_NEXT == unsafe TL_ID_END) {
            let base = unsafe atomic::add_u64(&mut G_NEXT_ID, ID_BLOCK, 0) + 1;
            unsafe TL_ID_NEXT = base;
            unsafe TL_ID_END = base + ID_BLOCK;
        }
        let id = unsafe TL_ID_NEXT;
        unsafe TL_ID_NEXT = id + 1;
        return id;
    }
    unsafe atomic::store_u64(&mut (*w).spawned, (*w).spawned + 1, 0);
    if unlikely(unsafe (*w).id_next == unsafe (*w).id_end) {
        let base = unsafe atomic::add_u64(&mut G_NEXT_ID, ID_BLOCK, 0) + 1;
        unsafe (*w).id_next = base;
        unsafe (*w).id_end = base + ID_BLOCK;
    }
    let id = unsafe (*w).id_next;
    unsafe (*w).id_next = id + 1;
    return id;
}

fn claim(co: *mut Coroutine, token: u32, reason: u32) bool {
    let p = &mut unsafe (*co).park_state;
    return unsafe atomic::cas_u32(p, token, token | reason, false, 4, 0);
}

fn reg_limit() usize {
    let full = REG_SEG_SIZE * REG_MAX_SEGS;
    let p = stdlib::get_env("SC_TASK_LIMIT");
    if p.is_none() {
        return full;
    }
    return switch p.unwrap().as_str().parse_u64() {
        Some(v) => if v < full as u64 {
            v as usize
        } else {
            full
        },
        None => full,
    };
}

fn reg_init() {
    let mut g = Global {};
    let r = (unsafe g.alloc(sizeof(Registry), alignof(Registry))) as *mut Registry;
    unsafe r[0] = Registry {
        segs: Vector::<Vector<TaskSlot>>::with_capacity(REG_MAX_SEGS),
        len: 0,
        max: reg_limit(),
        free_head: -1,
        spin: 0,
    };
    unsafe G_REG = r;
    unsafe atomic::store_ptr(&mut G_REG_PUB, r as usize, 2);
}

fn reg_load() *mut Registry {
    return ptr::from_addr_mut::<Registry>(unsafe atomic::load_ptr(&G_REG_PUB, 1));
}

fn reg_slot(r: *mut Registry, idx: usize) *mut TaskSlot
    panics if false
{
    let seg = unsafe (*((*r).segs.as_mut_ptr() + idx / REG_SEG_SIZE)).as_mut_ptr();
    return unsafe (seg + idx % REG_SEG_SIZE);
}

fn reg_grow(r: *mut Registry) {
    let mut seg = Vector::<TaskSlot>::with_capacity(REG_SEG_SIZE);
    for _i in 0..REG_SEG_SIZE {
        seg.push(TaskSlot { co: null, state: 0, next_free: -1 });
    }
    unsafe (*r).segs.push(seg);
}

fn slot_write_begin(sl: *mut TaskSlot) u64 {
    let prev = unsafe atomic::add_u64(&mut (*sl).state, SLOT_GEN_STEP | SLOT_WRITING, 3);
    if unlikely((prev & SLOT_READER_MASK) != 0) {
        while (unsafe atomic::load_u64(&mut (*sl).state, 1) & SLOT_READER_MASK) != 0 {
            sc_runtime::sc_rt_cpu_relax();
        }
    }
    return (prev & ~(SLOT_READER_MASK | SLOT_WRITING)).wrapping_add(SLOT_GEN_STEP);
}

fn slot_write_end(sl: *mut TaskSlot, done_state: u64) {
    unsafe atomic::store_u64(&mut (*sl).state, done_state, 2);
}

fn slot_read_lock(sl: *mut TaskSlot) u32 {
    loop {
        let cur = unsafe atomic::load_u64(&mut (*sl).state, 1);
        if (cur & SLOT_WRITING) != 0 || (cur & SLOT_READER_MASK) == SLOT_READER_MASK {
            sc_runtime::sc_rt_cpu_relax();
            continue;
        }
        if unsafe atomic::cas_u64(&mut (*sl).state, cur, cur + 1, false, 1, 0) {
            return (cur >> 16) as u32;
        }
    }
}

fn slot_read_lock_gen(sl: *mut TaskSlot, want_gen: u32) bool {
    loop {
        let cur = unsafe atomic::load_u64(&mut (*sl).state, 1);
        if (cur >> 16) as u32 != want_gen {
            return false;
        }
        if (cur & SLOT_WRITING) != 0 || (cur & SLOT_READER_MASK) == SLOT_READER_MASK {
            sc_runtime::sc_rt_cpu_relax();
            continue;
        }
        if unsafe atomic::cas_u64(&mut (*sl).state, cur, cur + 1, false, 1, 0) {
            return true;
        }
    }
}

fn slot_read_unlock(sl: *mut TaskSlot) {
    let _ = unsafe atomic::sub_u64(&mut (*sl).state, 1, 2);
}

fn reg_assign(co: *mut Coroutine) bool
    requires Global::owns(co, co_bytes(), CO_ALIGN)
    ensures |ok| ok || Global::owns(co, co_bytes(), CO_ALIGN)
    panics if true
{
    let r = unsafe G_REG;
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*r).spin);
    let mut idx: usize = 0;
    if unsafe (*r).free_head >= 0 {
        idx = (unsafe (*r).free_head) as usize;
        let sl0 = reg_slot(r, idx);
        unsafe (*r).free_head = unsafe (*sl0).next_free;
    } else {
        idx = unsafe (*r).len;
        if idx >= REG_SEG_SIZE * REG_MAX_SEGS || idx >= unsafe (*r).max {
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*r).spin);
            return false;
        }
        if idx / REG_SEG_SIZE >= unsafe (*r).segs.len() {
            reg_grow(r);
        }
        unsafe atomic::store_usize(&mut (*r).len, idx + 1, 2);
    }
    let sl = reg_slot(r, idx);
    let done_st = slot_write_begin(sl);
    unsafe (*sl).co = co;
    unsafe (*co).slot = idx as u32;
    slot_write_end(sl, done_st);
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*r).spin);
    return true;
}

fn reg_take(co: *mut Coroutine) *mut Coroutine
    ensures |b| b == null || Global::owns(b, co_bytes(), CO_ALIGN)
{
    if unsafe (*co).slot == SLOT_NONE || unsafe G_REG == null {
        return null;
    }
    let r = unsafe G_REG;
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*r).spin);
    let sl = reg_slot(r, (unsafe (*co).slot) as usize);
    let done_st = slot_write_begin(sl);
    let b = unsafe (*sl).co;
    unsafe (*sl).co = null;
    slot_write_end(sl, done_st);
    unsafe (*sl).next_free = unsafe (*r).free_head;
    unsafe (*r).free_head = unsafe (*co).slot;
    unsafe (*co).slot = SLOT_NONE;
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*r).spin);
    return b;
}

fn reg_free() {
    let r = unsafe G_REG;
    if r == null {
        return;
    }
    unsafe G_REG = null;
    unsafe atomic::store_ptr(&mut G_REG_PUB, 0, 2);
    let mut g = Global {};
    unsafe (*r).segs.free();
    unsafe g.dealloc(r, sizeof(Registry), alignof(Registry));
}

fn reg_read(sl: *mut TaskSlot, idx: usize, out: &mut TaskInfo) bool {
    let gen = slot_read_lock(sl);
    let co = unsafe (*sl).co;
    if co == null {
        slot_read_unlock(sl);
        return false;
    }
    let mut st = unsafe atomic::load_i32(&mut (*co).tstate, 1);
    if st == TS_COMPLETED {
        slot_read_unlock(sl);
        return false;
    }
    if unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_ACCEPTED {
        st = TS_CLEANING;
    }
    let ph = unsafe atomic::load_u32(&mut (*co).park_phase, 1);
    let parked_masked = (ph & WR_MASK) == PH_PARKED && unsafe atomic::load_i32(&mut (*co).park_cancellable, 1) == 0;
    let mut hl = Array::<usize, 16> {};
    let mut hlen = unsafe atomic::load_u32(&mut (*co).held_len, 1);
    if hlen as usize > HELD_LOCKS_MAX {
        hlen = HELD_LOCKS_MAX as u32;
    }
    for k in 0..hlen as usize {
        hl[k] = unsafe atomic::load_usize(&mut (*co).held_locks[k], 0);
    }
    *out = TaskInfo {
        key: TaskKey { slot: idx as u32, gen: gen },
        id: unsafe atomic::load_u64(&mut (*co).run.id, 1),
        state: st,
        phase: ph & WR_MASK,
        cancel: unsafe atomic::load_i32(&mut (*co).cancel, 1),
        cancel_reason: unsafe atomic::load_u32(&mut (*co).cancel_reason, 1),
        wait_kind: unsafe atomic::load_i32(&mut (*co).wait_kind, 1),
        wait_obj: unsafe atomic::load_usize(&mut (*co).wait_obj, 1),
        wait_holder: unsafe atomic::load_u64(&mut (*co).wait_holder, 1),
        wait_aux_a: unsafe atomic::load_u64(&mut (*co).wait_aux_a, 1),
        wait_aux_b: unsafe atomic::load_u64(&mut (*co).wait_aux_b, 1),
        held_locks: hl,
        held_len: hlen,
        masked: parked_masked,
        done: unsafe atomic::load_i32(&mut (*co).done, 1) != 0,
        handoff: unsafe atomic::load_i32(&mut (*co).handoff, 1),
    };
    slot_read_unlock(sl);
    return true;
}

/// Appends diagnostic snapshots of all live registered tasks into `out` in stable slot order.
pub fn task_snapshot(out: &mut Vector<TaskInfo>) {
    let r = reg_load();
    if r == null {
        return;
    }
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*r).spin);
    for idx in 0..unsafe (*r).len {
        let sl = reg_slot(r, idx);
        let mut info = TaskInfo {
            key: TaskKey { slot: 0, gen: 0 },
            id: 0,
            state: 0,
            phase: 0,
            cancel: 0,
            cancel_reason: 0,
            wait_kind: 0,
            wait_obj: 0,
            wait_holder: 0,
            wait_aux_a: 0,
            wait_aux_b: 0,
            held_locks: Array::<usize, 16> {},
            held_len: 0,
            masked: false,
            done: false,
            handoff: 0,
        };
        if reg_read(sl, idx, &mut info) {
            out.push(info);
        }
    }
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*r).spin);
}

/// Returns the count of live registered tasks whose recorded wait kind equals `kind` (`WK_*`).
pub fn tasks_waiting(kind: i32) usize {
    let r = reg_load();
    if r == null {
        return 0;
    }
    let mut n: usize = 0;
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*r).spin);
    for idx in 0..unsafe (*r).len {
        let sl = reg_slot(r, idx);
        let _gen = slot_read_lock(sl);
        let co = unsafe (*sl).co;
        if co != null && unsafe atomic::load_i32(&mut (*co).tstate, 4) != TS_COMPLETED && unsafe atomic::load_i32(
            &mut (*co).wait_kind,
            4,
        ) == kind {
            n = n + 1;
        }
        slot_read_unlock(sl);
    }
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*r).spin);
    return n;
}

/// Returns the registry [`TaskKey`] of the running coroutine, or an invalid key off a task.
pub fn current_key() TaskKey {
    let co = current();
    if co == null || unsafe (*co).slot == SLOT_NONE {
        return TaskKey { slot: SLOT_NONE, gen: 0 };
    }
    let r = unsafe G_REG;
    let sl = reg_slot(r, (unsafe (*co).slot) as usize);
    return TaskKey { slot: unsafe (*co).slot, gen: (unsafe atomic::load_u64(&mut (*sl).state, 1) >> 16) as u32 };
}

extend TaskKey {
    /// Returns whether this key identifies a registered coroutine rather than a plain thread or job.
    pub const fn is_task(self: &TaskKey) bool {
        return self.slot != SLOT_NONE;
    }
}

fn dq_head(w: *mut Worker) *mut usize {
    return &mut unsafe (*w).head;
}

fn dq_tail(w: *mut Worker) *mut usize {
    return &mut unsafe (*w).tail;
}

fn slot_load(w: *mut Worker, i: usize) *mut Runnable {
    return ptr::from_addr_mut::<Runnable>(
        unsafe atomic::load_ptr(((*w).buf.as_ptr() + i % DEQUE_CAP) as *const usize, 0),
    );
}

fn slot_store(w: *mut Worker, i: usize, co: *mut Runnable) {
    unsafe atomic::store_ptr(((*w).buf.as_mut_ptr() + i % DEQUE_CAP) as *mut usize, co as usize, 0);
}

fn dq_push(w: *mut Worker, co: *mut Runnable) bool {
    let t = unsafe atomic::load_usize(dq_tail(w), 0);
    let h = unsafe atomic::load_usize(dq_head(w), 1);
    if t - h >= DEQUE_CAP {
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.spills, 1);
        }
        return false;
    }
    slot_store(w, t, co);
    unsafe atomic::store_usize(dq_tail(w), t + 1, 2);
    if sched_stats_on() {
        stat_bump(&mut unsafe (*w).st.pushes, 1);
    }
    return true;
}

fn dq_pop(w: *mut Worker) *mut Runnable {
    let t = unsafe atomic::load_usize(dq_tail(w), 0);
    let mut tries: i32 = 0;
    while tries < CLAIM_RETRY {
        tries = tries + 1;
        let h = unsafe atomic::load_usize(dq_head(w), 1);
        if h == t {
            return null;
        }
        let co = slot_load(w, h);
        if unsafe atomic::cas_usize(dq_head(w), h, h + 1, false, 3, 0) {
            if sched_stats_on() {
                stat_bump(&mut unsafe (*w).st.pops, 1);
                stat_bump(&mut unsafe (*w).st.occupancy, (t - h) as u64);
            }
            return co;
        }
    }
    return null;
}

fn dq_steal(victim: *mut Worker, thief: *mut Worker) *mut Runnable {
    if unsafe atomic::load_usize(dq_tail(victim), 0) == unsafe atomic::load_usize(dq_head(victim), 0) {
        return null;
    }
    let mut tries: i32 = 0;
    while tries < CLAIM_RETRY {
        tries = tries + 1;
        let h = unsafe atomic::load_usize(dq_head(victim), 1);
        let t = unsafe atomic::load_usize(dq_tail(victim), 1);
        if t == h {
            return null;
        }
        let avail = t - h;
        let mut n = avail - avail / 2;
        if n > STEAL_MAX {
            n = STEAL_MAX;
        }
        let th = unsafe atomic::load_usize(dq_head(thief), 1);
        let tt = unsafe atomic::load_usize(dq_tail(thief), 0);
        let room = DEQUE_CAP - (tt - th) + 1;
        if n > room {
            n = room;
        }
        if n == 0 {
            return null;
        }
        let first = slot_load(victim, h);
        for i in 1..n {
            slot_store(thief, tt + i - 1, slot_load(victim, h + i));
        }
        if sched_hooks_on() {
            hook_delay(HOOK_STEAL_READ);
        }
        if !unsafe atomic::cas_usize(dq_head(victim), h, h + n, false, 3, 0) {
            continue;
        }
        if n > 1 {
            unsafe atomic::store_usize(dq_tail(thief), tt + n - 1, 2);
        }
        return first;
    }
    return null;
}

fn dq_empty(w: *mut Worker) bool {
    return unsafe atomic::load_usize(dq_tail(w), 1) == unsafe atomic::load_usize(dq_head(w), 1) && unsafe atomic::load_usize(
        &mut (*w).runnext,
        1,
    ) == 0;
}

fn yq_push(w: *mut Worker, co: *mut Runnable) bool {
    if unsafe (*w).ylen >= Y_MAX {
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.yield_spills, 1);
        }
        return false;
    }
    if sched_stats_on() {
        stat_bump(&mut unsafe (*w).st.yields, 1);
    }
    unsafe (*co).next = null;
    if unsafe (*w).ytail == null {
        unsafe (*w).yhead = co;
    } else {
        unsafe (*(*w).ytail).next = co;
    }
    unsafe (*w).ytail = co;
    unsafe (*w).ylen = unsafe (*w).ylen + 1;
    return true;
}

fn yq_pop(w: *mut Worker) *mut Runnable {
    let co = unsafe (*w).yhead;
    if co == null {
        return null;
    }
    unsafe (*w).yhead = unsafe (*co).next;
    if unsafe (*w).yhead == null {
        unsafe (*w).ytail = null;
    }
    unsafe (*co).next = null;
    unsafe (*w).ylen = unsafe (*w).ylen - 1;
    return co;
}

fn ovf_lock(s: *mut Scheduler) {
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*s).ovf_lock);
}

fn ovf_unlock(s: *mut Scheduler) {
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*s).ovf_lock);
}

fn ring_push(s: *mut Scheduler, co: *mut Runnable) bool {
    let ring = unsafe (*s).inj_ring;
    let mut pos = unsafe atomic::load_usize(&mut (*s).inj_tail, 0);
    loop {
        let sl = unsafe (ring + inj_slot_idx(pos));
        let seq = unsafe atomic::load_usize(&mut (*sl).seq, 1);
        let dif = seq as isize - pos as isize;
        if dif == 0 {
            if unsafe atomic::cas_usize(&mut (*s).inj_tail, pos, pos + 1, false, 0, 0) {
                unsafe (*sl).val = co;
                unsafe atomic::store_usize(&mut (*sl).seq, pos + 1, 2);
                let _ = unsafe atomic::add_i32(&mut (*s).inj_len, 1, 2);
                return true;
            }
            pos = unsafe atomic::load_usize(&mut (*s).inj_tail, 0);
        } else if dif < 0 {
            return false;
        } else {
            pos = unsafe atomic::load_usize(&mut (*s).inj_tail, 0);
        }
    }
}

fn ring_push_chain(s: *mut Scheduler, head: *mut Runnable, n: i32, rem_n: &mut i32) *mut Runnable {
    let ring = unsafe (*s).inj_ring;
    let mut cur = head;
    let mut left = n;
    while left > 0 && cur != null {
        let mut want = left as usize;
        if want > 64 {
            want = 64;
        }
        let mut pos = unsafe atomic::load_usize(&mut (*s).inj_tail, 0);
        let mut fit: usize = 0;
        loop {
            let sl0 = unsafe (ring + inj_slot_idx(pos));
            let seq0 = unsafe atomic::load_usize(&mut (*sl0).seq, 1);
            let dif0 = seq0 as isize - pos as isize;
            if dif0 < 0 {
                *rem_n = left;
                return cur;
            }
            if dif0 > 0 {
                pos = unsafe atomic::load_usize(&mut (*s).inj_tail, 0);
                continue;
            }
            fit = 1;
            while fit < want {
                let slk = unsafe (ring + inj_slot_idx(pos + fit));
                if unsafe atomic::load_usize(&mut (*slk).seq, 1) != pos + fit {
                    break;
                }
                fit = fit + 1;
            }
            if unsafe atomic::cas_usize(&mut (*s).inj_tail, pos, pos + fit, false, 0, 0) {
                break;
            }
            pos = unsafe atomic::load_usize(&mut (*s).inj_tail, 0);
        }
        for i in 0..fit {
            let nxt = unsafe (*cur).next;
            unsafe (*cur).next = null;
            let sli = unsafe (ring + inj_slot_idx(pos + i));
            unsafe (*sli).val = cur;
            unsafe atomic::store_usize(&mut (*sli).seq, pos + i + 1, 2);
            cur = nxt;
        }
        let _ = unsafe atomic::add_i32(&mut (*s).inj_len, fit as i32, 2);
        left = left - fit as i32;
    }
    *rem_n = 0;
    return null;
}

fn ovf_push_chain(s: *mut Scheduler, head: *mut Runnable, tail: *mut Runnable, n: i32) {
    unsafe (*tail).next = null;
    ovf_lock(s);
    if unsafe (*s).ovf_tail == null {
        unsafe (*s).ovf_head = head;
    } else {
        unsafe (*(*s).ovf_tail).next = head;
    }
    unsafe (*s).ovf_tail = tail;
    unsafe atomic::store_i32(&mut (*s).ovf_len, (*s).ovf_len + n, 2);
    let _ = unsafe atomic::add_i32(&mut (*s).inj_len, n, 2);
    ovf_unlock(s);
}

fn push_chain(s: *mut Scheduler, head: *mut Runnable, tail: *mut Runnable, n: i32) {
    let mut rem_n: i32 = 0;
    let rem = ring_push_chain(s, head, n, &mut rem_n);
    if unlikely(rem != null) {
        ovf_push_chain(s, rem, tail, rem_n);
    }
}

fn ring_take_batch(s: *mut Scheduler, w: *mut Worker, approx_len: i32, t0: usize, room: usize) *mut Runnable {
    let ring = unsafe (*s).inj_ring;
    let nw = unsafe (*s).nw;
    let mut max_extra = if approx_len > 1 {
        (approx_len - 1) as usize / nw
    } else {
        0usize
    };
    if max_extra > BATCH_MAX {
        max_extra = BATCH_MAX;
    }
    if max_extra > room {
        max_extra = room;
    }
    let want = 1 + max_extra;
    let mut pos = unsafe atomic::load_usize(&mut (*s).inj_head, 0);
    loop {
        let sl0 = unsafe (ring + inj_slot_idx(pos));
        let seq0 = unsafe atomic::load_usize(&mut (*sl0).seq, 1);
        let dif0 = seq0 as isize - (pos + 1) as isize;
        if dif0 < 0 {
            return null;
        }
        if dif0 > 0 {
            pos = unsafe atomic::load_usize(&mut (*s).inj_head, 0);
            continue;
        }
        let mut n: usize = 1;
        while n < want {
            let slk = unsafe (ring + inj_slot_idx(pos + n));
            if unsafe atomic::load_usize(&mut (*slk).seq, 1) != pos + n + 1 {
                break;
            }
            n = n + 1;
        }
        if unsafe atomic::cas_usize(&mut (*s).inj_head, pos, pos + n, false, 1, 0) {
            let first = unsafe (*sl0).val;
            unsafe atomic::store_usize(&mut (*sl0).seq, pos + INJ_CAP, 2);
            let taken = n - 1;
            if taken > 0 {
                for k in 0..taken {
                    let slk = unsafe (ring + inj_slot_idx(pos + 1 + k));
                    let v = unsafe (*slk).val;
                    unsafe atomic::store_usize(&mut (*slk).seq, pos + 1 + k + INJ_CAP, 2);
                    slot_store(w, t0 + k, v);
                }
                unsafe atomic::store_usize(dq_tail(w), t0 + taken, 2);
                if sched_stats_on() {
                    stat_bump(&mut unsafe (*w).st.pushes, taken as u64);
                }
            }
            let prev_len = unsafe atomic::sub_i32(&mut (*s).inj_len, n as i32, 2);
            if sched_stats_on() {
                stat_bump(&mut unsafe (*w).st.inj_takes, 1);
            }
            if prev_len - n as i32 > 0 {
                let idx = claim_idle(s);
                if idx >= 0 {
                    wake_parked(s, idx as usize);
                }
            }
            return first;
        }
        pos = unsafe atomic::load_usize(&mut (*s).inj_head, 0);
    }
}

fn inj_empty(s: *mut Scheduler) bool {
    return unsafe atomic::load_usize(&mut (*s).inj_head, 1) == unsafe atomic::load_usize(&mut (*s).inj_tail, 1) && unsafe atomic::load_i32(
        &mut (*s).ovf_len,
        1,
    ) == 0;
}

fn take_injection(s: *mut Scheduler, w: *mut Worker) *mut Runnable {
    let approx = unsafe atomic::load_i32(&mut (*s).inj_len, 1);
    if approx <= 0 {
        return null;
    }
    let t0 = unsafe atomic::load_usize(dq_tail(w), 0);
    let h = unsafe atomic::load_usize(dq_head(w), 1);
    let room = DEQUE_CAP - (t0 - h);
    let got = ring_take_batch(s, w, approx, t0, room);
    if got != null {
        return got;
    }
    if likely(unsafe atomic::load_i32(&mut (*s).ovf_len, 1) <= 0) {
        return null;
    }
    ovf_lock(s);
    if sched_stats_on() {
        stat_bump(&mut unsafe (*w).st.inj_locks, 1);
    }
    let co = unsafe (*s).ovf_head;
    if co == null {
        ovf_unlock(s);
        return null;
    }
    let mut cur = unsafe (*co).next;
    unsafe (*co).next = null;
    let rem = unsafe (*s).ovf_len - 1;
    let mut n = rem as usize / unsafe (*s).nw;
    if n > BATCH_MAX {
        n = BATCH_MAX;
    }
    if n > room {
        n = room;
    }
    let mut batch = Uninit::<Array<*mut Runnable, BATCH_MAX>> { none: 0 };
    let bp = ((&mut batch.value) as *mut Array<*mut Runnable, BATCH_MAX>) as *mut *mut Runnable;
    let mut taken: usize = 0;
    while taken < n && cur != null {
        let next = unsafe (*cur).next;
        unsafe (*cur).next = null;
        unsafe bp[taken] = cur;
        cur = next;
        taken = taken + 1;
    }
    unsafe (*s).ovf_head = cur;
    if cur == null {
        unsafe (*s).ovf_tail = null;
    }
    let popped = 1 + taken as i32;
    unsafe atomic::store_i32(&mut (*s).ovf_len, (*s).ovf_len - popped, 2);
    let prev_len = unsafe atomic::sub_i32(&mut (*s).inj_len, popped, 2);
    ovf_unlock(s);
    if sched_stats_on() {
        stat_bump(&mut unsafe (*w).st.inj_takes, 1);
    }
    if taken > 0 {
        for k in 0..taken {
            slot_store(w, t0 + k, unsafe bp[k]);
        }
        unsafe atomic::store_usize(dq_tail(w), t0 + taken, 2);
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.pushes, taken as u64);
        }
    }
    if prev_len - popped > 0 {
        let idx = claim_idle(s);
        if idx >= 0 {
            wake_parked(s, idx as usize);
        }
    }
    return co;
}

fn inject(s: *mut Scheduler, co: *mut Runnable) {
    unsafe (*co).next = null;
    if unlikely(!ring_push(s, co)) {
        ovf_push_chain(s, co, co, 1);
    }
    signal_work(s);
}

fn inject_chain(s: *mut Scheduler, head: *mut Runnable, tail: *mut Runnable, n: i32) {
    push_chain(s, head, tail, n);
    if n <= 1 {
        signal_work(s);
    } else {
        signal_work_n(s, n as usize);
    }
}

fn claim_worker(s: *mut Scheduler, idx: usize) bool {
    let word = unsafe ((*s).idle_ptr + idx / 64);
    let bit = 1u64 << (idx % 64) as u64;
    return (unsafe atomic::and_u64(word, ~bit, 4) & bit) != 0;
}

fn claim_idle(s: *mut Scheduler) i64 {
    let base = unsafe (*s).idle_ptr;
    for wi in 0..unsafe (*s).idle_words {
        let word = unsafe (base + wi);
        loop {
            let cur = unsafe atomic::load_u64(word, 0);
            if cur == 0 {
                break;
            }
            let bit = cur & cur.wrapping_neg();
            if unsafe atomic::cas_u64(word, cur, cur ^ bit, false, 4, 0) {
                let idx = bit.trailing_zeros();
                return (wi * 64 + idx) as i64;
            }
        }
    }
    return -1;
}

fn wake_parked(s: *mut Scheduler, idx: usize) {
    if sched_stats_on() {
        stat_wake(s);
    }
    let pk = unsafe ((*s).parkers + idx);
    let mut cur = unsafe atomic::load_i32(&mut (*pk).state, 1);
    loop {
        if cur != PK_ARMED && cur != PK_PARKED {
            return;
        }
        if unsafe atomic::cas_i32(&mut (*pk).state, cur, PK_NOTIFIED, false, 3, 1) {
            if cur == PK_PARKED {
                unsafe sc_runtime::sc_rt_unpark_one(&mut (*pk).state);
                if unlikely(unsafe atomic::load_i32(&mut G_IO_HOOKS_ON, 1) != 0) {
                    let wake_fn = unsafe G_IO_WAKE;
                    wake_fn(idx);
                }
            }
            return;
        }
        cur = unsafe atomic::load_i32(&mut (*pk).state, 1);
    }
}

fn wake_parked_waking(s: *mut Scheduler, idx: usize) {
    if sched_stats_on() {
        stat_wake(s);
    }
    let pk = unsafe ((*s).parkers + idx);
    let mut cur = unsafe atomic::load_i32(&mut (*pk).state, 1);
    loop {
        if cur != PK_ARMED && cur != PK_PARKED {
            let _ = unsafe atomic::cas_i32(&mut (*s).spinning, SPIN_WAKING, SPIN_NONE, false, 2, 0);
            return;
        }
        if unsafe atomic::cas_i32(&mut (*pk).state, cur, PK_WAKING, false, 3, 1) {
            if cur == PK_PARKED {
                unsafe sc_runtime::sc_rt_unpark_one(&mut (*pk).state);
                if unlikely(unsafe atomic::load_i32(&mut G_IO_HOOKS_ON, 1) != 0) {
                    let wake_fn = unsafe G_IO_WAKE;
                    wake_fn(idx);
                }
            }
            return;
        }
        cur = unsafe atomic::load_i32(&mut (*pk).state, 1);
    }
}

fn stat_wake(s: *mut Scheduler) {
    let w = my_worker(s);
    if w != null {
        stat_bump(&mut unsafe (*w).st.wakes, 1);
    } else {
        let _ = unsafe atomic::add_u64(&mut G_STATS_EXT.wakes, 1, 0);
    }
}

fn has_idle(s: *mut Scheduler) bool {
    let base = unsafe (*s).idle_ptr;
    for wi in 0..unsafe (*s).idle_words {
        if unsafe atomic::load_u64(base + wi, 4) != 0 {
            return true;
        }
    }
    return false;
}

fn signal_work(s: *mut Scheduler) {
    atomic::fence(4);
    if unsafe atomic::load_i32(&mut (*s).spinning, 4) != SPIN_NONE {
        return;
    }
    if !has_idle(s) {
        return;
    }
    if !unsafe atomic::cas_i32(&mut (*s).spinning, SPIN_NONE, SPIN_WAKING, false, 4, 0) {
        return;
    }
    let idx = claim_idle(s);
    if idx < 0 {
        let _ = unsafe atomic::cas_i32(&mut (*s).spinning, SPIN_WAKING, SPIN_NONE, false, 2, 0);
        return;
    }
    wake_parked_waking(s, idx as usize);
}

fn signal_work_n(s: *mut Scheduler, n: usize) {
    atomic::fence(4);
    let mut wakes = n;
    let nw = unsafe (*s).nw;
    if wakes > nw {
        wakes = nw;
    }
    if unsafe atomic::load_i32(&mut (*s).spinning, 4) != 0 {
        if wakes <= 1 {
            return;
        }
        wakes = wakes - 1;
    }
    for _ in 0..wakes {
        let idx = claim_idle(s);
        if idx < 0 {
            break;
        }
        wake_parked(s, idx as usize);
    }
}

fn enqueue_runnable(s: *mut Scheduler, co: *mut Coroutine) {
    unsafe atomic::store_i32(&mut (*co).tstate, TS_RUNNABLE, 0);
    enqueue_run(s, co as *mut Runnable);
}

fn enqueue_run_w(s: *mut Scheduler, w: *mut Worker, co: *mut Runnable) {
    if w != null {
        if likely(!unsafe G_SHUFFLE_READY) {
            let rn = &mut unsafe (*w).runnext;
            let prev = ptr::from_addr_mut::<Runnable>(unsafe atomic::swap_usize(rn, co as usize, 3));
            if prev == null {
                signal_work(s);
                return;
            }
            if dq_push(w, prev) {
                signal_work(s);
                return;
            }
            inject(s, prev);
            return;
        }
        if dq_push(w, co) {
            signal_work(s);
            return;
        }
    }
    inject(s, co);
}

fn enqueue_run(s: *mut Scheduler, co: *mut Runnable) {
    enqueue_run_w(s, my_worker(s), co);
}

fn timer_less(a: *const TimerEntry, b: *const TimerEntry) bool {
    return unsafe (*a).deadline < unsafe (*b).deadline || unsafe (*a).deadline == unsafe (*b).deadline && unsafe (*a).seq < unsafe (*b).seq;
}

fn timer_place(s: *mut Scheduler, i: usize, e: TimerEntry) {
    unsafe (*s).timers.p[i] = e;
    unsafe atomic::store_i32(&mut (*e.co).theap, i as i32, 2);
}

fn timer_sift_up(s: *mut Scheduler, from: usize) {
    let mut i = from;
    let e = unsafe (*s).timers.p[i];
    while i > 0 {
        let parent = (i - 1) / 2;
        if !timer_less(&e, unsafe ((*s).timers.p + parent)) {
            break;
        }
        timer_place(s, i, unsafe (*s).timers.p[parent]);
        i = parent;
    }
    timer_place(s, i, e);
}

fn timer_sift_down(s: *mut Scheduler, from: usize, len: usize) {
    let mut i = from;
    let e = unsafe (*s).timers.p[i];
    loop {
        let mut child = 2 * i + 1;
        if child >= len {
            break;
        }
        if child + 1 < len && timer_less(unsafe ((*s).timers.p + child + 1), unsafe ((*s).timers.p + child)) {
            child = child + 1;
        }
        if !timer_less(unsafe ((*s).timers.p + child), &e) {
            break;
        }
        timer_place(s, i, unsafe (*s).timers.p[child]);
        i = child;
    }
    timer_place(s, i, e);
}

fn timer_reserve(s: *mut Scheduler, len: usize) {
    if len < unsafe (*s).timers.n {
        return;
    }
    if len >= TIMER_MAX {
        panic("scheduler: the timer heap is full (one armed timer per registrable task)");
    }
    let mut ncap = if unsafe (*s).timers.n == 0 {
        TIMER_INIT_CAP
    } else {
        unsafe (*s).timers.n * 2
    };
    if ncap > TIMER_MAX {
        ncap = TIMER_MAX;
    }
    timer_resize(s, ncap, len);
}

fn timer_shrink(s: *mut Scheduler, len: usize) {
    let cap = unsafe (*s).timers.n;
    if cap > TIMER_INIT_CAP && len < cap / 4 {
        timer_resize(s, cap / 2, len);
    }
}

fn timer_resize(s: *mut Scheduler, ncap: usize, len: usize) {
    let nt = RawBuf::<TimerEntry>::uninit(ncap);
    let to = nt.p;
    let from = unsafe (*s).timers.p;
    for i in 0..len {
        unsafe to[i] = unsafe from[i];
    }
    let _old = replace(&mut unsafe (*s).timers, nt);
}

fn timer_top(s: *mut Scheduler) u64 {
    if unsafe atomic::load_i32(&mut (*s).timer_len, 1) == 0 {
        return 0;
    }
    return unsafe (*s).timers.p[0].deadline;
}

@platform(windows)
const TIMER_LOCK_SPINS: i32 = 256;

@platform(macos | ios | linux | android | wasm)
const TIMER_LOCK_SPINS: i32 = 32;

fn timer_lock_acquire(s: *mut Scheduler) {
    let w = &mut unsafe (*s).timer_lock;
    if likely(unsafe atomic::cas_i32(w, 0, 1, false, 1, 0)) {
        return;
    }
    let mut spins: i32 = 0;
    while spins < TIMER_LOCK_SPINS {
        if unsafe atomic::load_i32(w, 0) == 0 && unsafe atomic::cas_i32(w, 0, 1, false, 1, 0) {
            return;
        }
        sc_runtime::sc_rt_cpu_relax();
        spins = spins + 1;
    }
    let mut cur = unsafe atomic::swap_i32(w, 2, 1);
    while cur != 0 {
        unsafe sc_runtime::sc_rt_park(w, 2, -1);
        cur = unsafe atomic::swap_i32(w, 2, 1);
    }
}

fn timer_lock_release(s: *mut Scheduler) {
    let w = &mut unsafe (*s).timer_lock;
    if likely(unsafe atomic::cas_i32(w, 1, 0, false, 2, 0)) {
        return;
    }
    unsafe atomic::store_i32(w, 0, 2);
    unsafe sc_runtime::sc_rt_unpark_one(w);
}

fn arm_timer(s: *mut Scheduler, co: *mut Coroutine, dl: u64) i64 {
    let len = (unsafe (*s).timer_len) as usize;
    timer_reserve(s, len);
    let seq = unsafe (*s).timer_seq;
    unsafe (*s).timer_seq = seq + 1;
    timer_place(s, len, TimerEntry { deadline: dl, seq: seq, co: co, token: unsafe (*co).tm_token, pad: 0 });
    timer_sift_up(s, len);
    unsafe atomic::store_i32(&mut (*s).timer_len, (len + 1) as i32, 2);
    if unsafe (*co).theap == 0 {
        let tw = unsafe atomic::load_i32(&mut (*s).timer_waiter, 1);
        if tw >= 0 && claim_worker(s, tw as usize) {
            return tw;
        }
        return claim_idle(s);
    }
    return -1;
}

fn timer_remove_at(s: *mut Scheduler, i: usize) {
    let len = (unsafe (*s).timer_len) as usize - 1;
    unsafe atomic::store_i32(&mut (*s).timer_len, len as i32, 2);
    unsafe atomic::store_i32(&mut (*(*s).timers.p[i].co).theap, TH_NONE, 2);
    if i != len {
        timer_place(s, i, unsafe (*s).timers.p[len]);
        if i > 0 && timer_less(unsafe ((*s).timers.p + i), unsafe ((*s).timers.p + (i - 1) / 2)) {
            timer_sift_up(s, i);
        } else {
            timer_sift_down(s, i, len);
        }
    }
    timer_shrink(s, len);
}

fn disarm_timer(s: *mut Scheduler, co: *mut Coroutine) {
    let i = unsafe (*co).theap;
    if i == TH_NONE {
        return;
    }
    timer_remove_at(s, i as usize);
}

fn promote_expired(
    s: *mut Scheduler,
    out_head: &mut *mut Runnable,
    out_tail: &mut *mut Runnable,
    woken: &mut i32,
    more_due: &mut bool,
) bool {
    *out_head = null;
    *out_tail = null;
    *woken = 0;
    *more_due = false;
    if unsafe atomic::load_i32(&mut (*s).timer_len, 1) == 0 {
        return false;
    }
    let mut any = false;
    let mut n: i32 = 0;
    let mut head: *mut Runnable = null;
    let mut tail: *mut Runnable = null;
    let now = platform::now_ns();
    while unsafe atomic::load_i32(&mut (*s).timer_len, 0) != 0 && unsafe (*s).timers.p[0].deadline <= now {
        if n == PROMOTE_BATCH {
            *more_due = true;
            break;
        }
        n = n + 1;
        let co = unsafe (*s).timers.p[0].co;
        let token = unsafe (*s).timers.p[0].token;
        timer_remove_at(s, 0);
        any = true;
        if claim(co, token, WR_TIMEOUT) {
            let r = co as *mut Runnable;
            unsafe (*r).next = null;
            if tail == null {
                head = r;
            } else {
                unsafe (*tail).next = r;
            }
            tail = r;
            *woken = *woken + 1;
        }
    }
    *out_head = head;
    *out_tail = tail;
    return any;
}

fn steal_any(s: *mut Scheduler, me: usize, rn_victim: &mut i32, rn_tick: &mut u32, rn_seen: &mut i32) *mut Runnable {
    let nw = unsafe (*s).nw;
    if nw < 2 {
        return null;
    }
    let w = unsafe ((*s).deques + me);
    let mut r = unsafe (*w).rng;
    r = r ^ r << 13;
    r = r ^ r >> 7;
    r = r ^ r << 17;
    unsafe (*w).rng = r;
    let start = ((r & 0xFFFFFFFFu64) * nw as u64 >> 32) as usize;
    if sched_stats_on() {
        stat_bump(&mut unsafe (*w).st.steal_searches, 1);
    }
    let mut v = start;
    let mut cand_idx: i32 = -1;
    let mut cand_vp: *mut Worker = null;
    for _k in 0..nw {
        let cur = v;
        v = v + 1;
        if v == nw {
            v = 0;
        }
        if cur == me {
            continue;
        }
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.steal_probes, 1);
        }
        let vp = unsafe ((*s).deques + cur);
        let co = dq_steal(vp, w);
        if co != null {
            if sched_stats_on() {
                stat_bump(&mut unsafe (*w).st.steals, 1);
            }
            if unlikely(tracing()) {
                trace("stolen", unsafe (*co).id);
            }
            return co;
        }
        if unsafe atomic::load_usize(&mut (*vp).runnext, 0) != 0 {
            if cur as i32 == *rn_victim || cand_vp == null {
                cand_idx = cur as i32;
                cand_vp = vp;
            }
        }
    }
    if cand_vp != null {
        let vtick = unsafe atomic::load_u32(&mut (*cand_vp).tick, 0);
        if cand_idx == *rn_victim && vtick == *rn_tick {
            *rn_seen = *rn_seen + 1;
            if *rn_seen >= RN_STEAL_SPINS {
                let vrn_p = &mut unsafe (*cand_vp).runnext;
                let vrn = unsafe atomic::load_usize(vrn_p, 0);
                if vrn != 0 && unsafe atomic::cas_usize(vrn_p, vrn, 0, false, 3, 0) {
                    *rn_victim = -1;
                    *rn_seen = 0;
                    let co = ptr::from_addr_mut::<Runnable>(vrn);
                    if sched_stats_on() {
                        stat_bump(&mut unsafe (*w).st.steals, 1);
                    }
                    if unlikely(tracing()) {
                        trace("stolen", unsafe (*co).id);
                    }
                    return co;
                }
                *rn_seen = 0;
            }
        } else {
            *rn_victim = cand_idx;
            *rn_tick = vtick;
            *rn_seen = 1;
        }
    } else {
        *rn_victim = -1;
        *rn_seen = 0;
    }
    return null;
}

fn all_deques_empty(s: *mut Scheduler) bool {
    for i in 0..unsafe (*s).nw {
        if !dq_empty(unsafe ((*s).deques + i)) {
            return false;
        }
    }
    return true;
}

fn find_work(
    s: *mut Scheduler,
    w: *mut Worker,
    me: usize,
    shared: bool,
    sweep: bool,
    rn_victim: &mut i32,
    rn_tick: &mut u32,
    rn_seen: &mut i32,
) *mut Runnable {
    if unsafe G_SHUFFLE_READY {
        while unsafe (*w).ylen > 0 {
            let y = yq_pop(w);
            if y == null {
                break;
            }
            if !dq_push(w, y) {
                return y;
            }
        }
        if shared {
            let mut inj = take_injection(s, w);
            while inj != null {
                if !dq_push(w, inj) {
                    return inj;
                }
                inj = take_injection(s, w);
            }
        }
        let h = unsafe atomic::load_usize(dq_head(w), 1);
        let t = unsafe atomic::load_usize(dq_tail(w), 1);
        if h < t {
            let avail = t - h;
            if avail > 1 {
                let pick_off = det_next() as usize % avail;
                if pick_off != 0 {
                    let a = slot_load(w, h);
                    let b = slot_load(w, h + pick_off);
                    slot_store(w, h, b);
                    slot_store(w, h + pick_off, a);
                }
            }
            return dq_pop(w);
        }
        return null;
    }
    let t = unsafe (*w).tick + 1;
    unsafe atomic::store_u32(&mut (*w).tick, t, 0);
    if t % YQ_EVERY == 0 {
        let y = yq_pop(w);
        if y != null {
            return y;
        }
    }
    if shared && t % INJ_EVERY == 0 {
        let first = take_injection(s, w);
        if first != null {
            return first;
        }
    }
    let rn_p = &mut unsafe (*w).runnext;
    if (t & 7) != 0 && unsafe atomic::load_usize(rn_p, 0) != 0 {
        let rn = ptr::from_addr_mut::<Runnable>(unsafe atomic::swap_usize(rn_p, 0, 1));
        if rn != null {
            return rn;
        }
    }
    let local = dq_pop(w);
    if local != null {
        return local;
    }
    if unsafe atomic::load_usize(rn_p, 0) != 0 {
        let rn = ptr::from_addr_mut::<Runnable>(unsafe atomic::swap_usize(rn_p, 0, 1));
        if rn != null {
            return rn;
        }
    }
    let yielded = yq_pop(w);
    if yielded != null {
        return yielded;
    }
    if shared {
        let injected = take_injection(s, w);
        if injected != null {
            return injected;
        }
    }
    if !sweep {
        return null;
    }
    return steal_any(s, me, rn_victim, rn_tick, rn_seen);
}

// Main work-acquisition loop for scheduler worker `me`: returns the next runnable coroutine/job,
// or null when the scheduler is shutting down and all queues and timers are drained.
// Progresses through: (1) local deque / injection / work-stealing + I/O polling, (2) adaptive spinning
// (at most one active spinning worker via `s.spinning`), (3) expired-timer promotion, and
// (4) idle bitmask publication + SeqCst recheck + OS/IO park (`sc_rt_park` / `G_IO_PARK`).
fn dequeue_runnable(s: *mut Scheduler, me: usize) *mut Runnable {
    let w = unsafe ((*s).deques + me);
    let mut spins: i32 = 0;
    let mut spinning = false;
    let mut woke_idle = false;
    let mut rn_victim: i32 = -1;
    let mut rn_tick: u32 = 0;
    let mut rn_seen: i32 = 0;
    let mut t0: u64 = 0;
    if sched_stats_on() {
        t0 = sc_runtime::sc_rt_cycles();
    }
    let mut replay_deadline: u64 = 0;
    loop {
        if unsafe G_SEED != 0 && unsafe G_ACTIVE == 0 {
            replay_gate_wait(s, me, replay_deadline);
            unsafe G_ACTIVE = 1;
        }
        if unlikely(unsafe atomic::load_i32(&mut G_IO_HOOKS_ON, 1) != 0) && spins == 0 && (unsafe (*w).tick & 7) == 0 {
            let poll_fn = unsafe G_IO_POLL;
            let _ = poll_fn(me);
        }
        let co = if spins == 0 || unlikely(unsafe G_SHUFFLE_READY) {
            find_work(s, w, me, true, true, &mut rn_victim, &mut rn_tick, &mut rn_seen)
        } else {
            let mut got: *mut Runnable = null;
            if spinning {
                got = take_injection(s, w);
            }
            if got == null && spins % PROBE_EVERY == 0 {
                got = steal_any(s, me, &mut rn_victim, &mut rn_tick, &mut rn_seen);
            }
            got
        };
        if co == null && spins == 0 && unlikely(unsafe atomic::load_i32(&mut G_IO_HOOKS_ON, 1) != 0) {
            let poll_fn = unsafe G_IO_POLL;
            if poll_fn(me) {
                continue;
            }
        }
        if co != null {
            if spinning {
                unsafe atomic::store_i32(&mut (*s).spinning, 0, 2);
                if spins > 0 {
                    let b = unsafe atomic::load_i32(&mut (*s).spin_budget, 0);
                    if b < SPIN_MAX {
                        unsafe atomic::store_i32(&mut (*s).spin_budget, b * 2, 0);
                    }
                }
                if unsafe atomic::load_i32(&mut (*s).inj_len, 1) > 0 {
                    signal_work(s);
                }
            }
            if sched_stats_on() {
                stat_bump(&mut unsafe (*w).st.search_cycles, sc_runtime::sc_rt_cycles() - t0);
            }
            return co;
        }
        // Phase 2: adaptive spinning (single active spinner probes injection/victims up to `spin_budget`).
        if !spinning && spins == 0 {
            let cur_sp = unsafe atomic::load_i32(&mut (*s).spinning, 1);
            if cur_sp != SPIN_ACTIVE {
                spinning = unsafe atomic::cas_i32(&mut (*s).spinning, cur_sp, SPIN_ACTIVE, false, 4, 0);
            }
        }
        let budget = if spinning {
            unsafe atomic::load_i32(&mut (*s).spin_budget, 0)
        } else if woke_idle {
            SPIN_WOKE_IDLE
        } else {
            SPIN_IDLE
        };
        if spins < budget {
            spins = spins + 1;
            if sched_stats_on() {
                stat_bump(&mut unsafe (*w).st.spin_iters, 1);
            }
            sc_runtime::sc_rt_cpu_relax();
            continue;
        }
        if spinning {
            unsafe atomic::store_i32(&mut (*s).spinning, 0, 2);
            spinning = false;
            let b = unsafe atomic::load_i32(&mut (*s).spin_budget, 0);
            if b > SPIN_MIN {
                unsafe atomic::store_i32(&mut (*s).spin_budget, b / 2, 0);
            }
        }
        // Phase 3: promote due timers, detect shutdown drain, or read next wakeup deadline `dl`.
        let mut dl: u64 = 0;
        if unsafe atomic::load_i32(&mut (*s).timer_len, 1) != 0 || unsafe atomic::load_i32(&mut (*s).shutting_down, 1) != 0 || unsafe G_SEED != 0 {
            timer_lock_acquire(s);
            let mut head: *mut Runnable = null;
            let mut tail: *mut Runnable = null;
            let mut woken: i32 = 0;
            let mut more_due = false;
            if promote_expired(s, &mut head, &mut tail, &mut woken, &mut more_due) {
                spins = 0;
                timer_lock_release(s);
                if more_due {
                    let idx = claim_idle(s);
                    if idx >= 0 {
                        wake_parked(s, idx as usize);
                    }
                }
                if head != null {
                    if likely(!unsafe G_SHUFFLE_READY) {
                        let first = head;
                        let rest = unsafe (*first).next;
                        unsafe (*first).next = null;
                        if rest != null {
                            push_chain(s, rest, tail, woken - 1);
                            let mut k: i32 = 1;
                            while k < woken {
                                let idx = claim_idle(s);
                                if idx < 0 {
                                    break;
                                }
                                wake_parked(s, idx as usize);
                                k = k + 1;
                            }
                        }
                        if sched_stats_on() {
                            stat_bump(&mut unsafe (*w).st.search_cycles, sc_runtime::sc_rt_cycles() - t0);
                        }
                        return first;
                    }
                    push_chain(s, head, tail, woken);
                }
                continue;
            }
            if unsafe (*s).shutting_down != 0 {
                let drained = unsafe atomic::load_i32(&mut (*s).timer_len, 0) == 0 && inj_empty(s) && all_deques_empty(
                    s,
                );
                if drained {
                    timer_lock_release(s);
                    return null;
                }
            }
            if unsafe G_SEED != 0 {
                replay_deadline = timer_top(s);
                timer_lock_release(s);
                if replay_deadline == 0 && deadlock_detect_on() {
                    deadlock_check_and_abort(s);
                }
                unsafe G_ACTIVE = 0;
                spins = 0;
                continue;
            }
            dl = timer_top(s);
            timer_lock_release(s);
        }
        pool_trim(s);

        // Phase 4: arm parker, publish idle bit + SeqCst fence, re-check work/timers/I/O, then park.
        let pk = unsafe ((*s).parkers + me);
        unsafe atomic::store_i32(&mut (*pk).state, PK_ARMED, 2);
        let word = unsafe ((*s).idle_ptr + me / 64);
        let bit = 1u64 << (me % 64) as u64;
        let _ = unsafe atomic::or_u64(word, bit, 4);
        atomic::fence(4);
        let due = dl != 0 && dl <= platform::now_ns();
        let stopping = unsafe atomic::load_i32(&mut (*s).shutting_down, 1) != 0;
        let armed = dl == 0 && unsafe atomic::load_i32(&mut (*s).timer_len, 1) != 0;
        let mut io_ready = false;
        if unlikely(unsafe atomic::load_i32(&mut G_IO_HOOKS_ON, 1) != 0) {
            let poll_fn = unsafe G_IO_POLL;
            io_ready = poll_fn(me);
        }
        if unsafe atomic::load_i32(&mut (*s).inj_len, 1) > 0 || due || stopping || armed || io_ready {
            let _ = unsafe atomic::and_u64(word, ~bit, 4);
            if unsafe atomic::swap_i32(&mut (*pk).state, PK_AWAKE, 1) == PK_WAKING {
                spinning = unsafe atomic::cas_i32(&mut (*s).spinning, SPIN_WAKING, SPIN_ACTIVE, false, 4, 0);
            }
            spins = 0;
            continue;
        }
        if dl == 0 && unlikely(deadlock_detect_on()) && all_other_idle(s, me) && inj_empty(s) && all_deques_empty(s) {
            deadlock_check_and_abort(s);
        }
        let timed = dl != 0 && unsafe atomic::cas_i32(&mut (*s).timer_waiter, -1, me as i32, false, 4, 0);
        let mut park_t0: u64 = 0;
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.parks, 1);
            park_t0 = sc_runtime::sc_rt_cycles();
        }
        if unsafe atomic::cas_i32(&mut (*pk).state, PK_ARMED, PK_PARKED, false, 4, 1) {
            let use_io_park = unlikely(unsafe atomic::load_i32(&mut G_IO_HOOKS_ON, 1) != 0) && {
                let pend_fn = unsafe G_IO_PENDING;
                pend_fn(me)
            };
            if use_io_park {
                let park_fn = unsafe G_IO_PARK;
                let pend_fn = unsafe G_IO_PENDING;
                if timed {
                    let now = platform::now_ns();
                    if dl > now {
                        let _ = park_fn(me, (dl - now) as i64);
                    }
                } else {
                    while unsafe atomic::load_i32(&mut (*pk).state, 1) == PK_PARKED && pend_fn(me) {
                        if park_fn(me, -1) {
                            break;
                        }
                    }
                }
            } else if timed {
                let now = platform::now_ns();
                if dl > now {
                    unsafe sc_runtime::sc_rt_park(&mut (*pk).state, PK_PARKED, (dl - now) as i64);
                }
            } else {
                while unsafe atomic::load_i32(&mut (*pk).state, 1) == PK_PARKED {
                    unsafe sc_runtime::sc_rt_park(&mut (*pk).state, PK_PARKED, -1);
                }
            }
        }
        let _ = unsafe atomic::and_u64(word, ~bit, 4);
        let prev_pk = unsafe atomic::swap_i32(&mut (*pk).state, PK_AWAKE, 1);
        if prev_pk == PK_WAKING {
            spinning = unsafe atomic::cas_i32(&mut (*s).spinning, SPIN_WAKING, SPIN_ACTIVE, false, 4, 0);
        }
        let worked = prev_pk == PK_NOTIFIED || prev_pk == PK_WAKING;
        if sched_stats_on() {
            t0 = t0 + (sc_runtime::sc_rt_cycles() - park_t0);
        }
        if timed {
            unsafe atomic::store_i32(&mut (*s).timer_waiter, -1, 2);
            if worked && unsafe atomic::load_i32(&mut (*s).timer_len, 1) != 0 {
                let idx = claim_idle(s);
                if idx >= 0 {
                    wake_parked(s, idx as usize);
                }
            }
        }
        woke_idle = true;
        rn_victim = -1;
        rn_seen = 0;
        spins = 0;
    }
}

fn replay_gate_wait(s: *mut Scheduler, _me: usize, nearest_deadline: u64) {
    let start = platform::now_ns();
    loop {
        let g = unsafe atomic::load_i32(&mut G_GATE, 1);
        if g != unsafe G_SEEN || unsafe atomic::load_i32(&mut (*s).shutting_down, 1) != 0 {
            unsafe G_SEEN = g;
            break;
        }
        if nearest_deadline != 0 && nearest_deadline <= platform::now_ns() {
            break;
        }
        if unsafe atomic::load_i32(&mut (*s).inj_len, 1) > 0 && platform::now_ns() - start > 20000000 {
            break;
        }
        unsafe sc_runtime::sc_rt_park(&mut G_GATE, g, 5000000i64);
    }
}

/// Releases the deterministic replay token before a plain OS thread blocks (no-op outside replay).
pub fn replay_release() {
    if unsafe G_SEED == 0 {
        return;
    }
    let s = running();
    if s == null {
        return;
    }
    let _ = unsafe atomic::add_i32(&mut G_GATE, 1, 2);
    unsafe sc_runtime::sc_rt_unpark_one(&mut G_GATE);
}

fn coroutine_start(arg: *mut void) {
    let co = arg as *mut Coroutine;
    let e = unsafe (*co).run.entry;
    e(unsafe (*co).run.env);
    unsafe atomic::store_i32(&mut (*co).done, 1, 0);
    unsafe sc_runtime::sc_rt_ctx_switch((*co).ctx, (*co).sched_ctx);
}

fn block_bytes() usize {
    if direct_wasm_launch() {
        return sizeof(WasmLaunchNode);
    }
    return unsafe G_STACK_SIZE + platform::page_size() + co_bytes();
}

fn shard_pop_locked(sh: *mut PoolShard) *mut Coroutine {
    let mut co = unsafe (*sh).free_head;
    if co != null {
        unsafe (*sh).free_head = (unsafe (*co).run.next) as *mut Coroutine;
        return co;
    }
    co = unsafe (*sh).cold_head;
    if co != null {
        unsafe (*sh).cold_head = (unsafe (*co).run.next) as *mut Coroutine;
    }
    return co;
}

fn shard_hint(w: *mut Worker) usize {
    if w != null {
        return unsafe (*w).idx & POOL_SHARD_MASK;
    }
    let rr = unsafe TL_SHARD_RR;
    unsafe TL_SHARD_RR = rr + 1;
    return rr & POOL_SHARD_MASK;
}

fn pool_take(s: *mut Scheduler) *mut Coroutine {
    let base = unsafe (*s).shards;
    let start = unsafe TL_SHARD_RR & POOL_SHARD_MASK;
    for k in 0..POOL_SHARDS {
        let idx = start + k & POOL_SHARD_MASK;
        let sh = unsafe (base + idx);
        if unsafe atomic::load_i32(&mut (*sh).len, 1) <= 0 {
            continue;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*sh).spin);
        let co = shard_pop_locked(sh);
        if co != null {
            unsafe atomic::store_i32(&mut (*sh).len, (*sh).len - 1, 2);
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
            unsafe TL_SHARD_RR = idx;
            return co;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
    }
    return null;
}

fn pool_put(s: *mut Scheduler, co: *mut Coroutine) bool {
    let base = unsafe (*s).shards;
    let start = shard_hint(null);
    for k in 0..POOL_SHARDS {
        let sh = unsafe (base + (start + k & POOL_SHARD_MASK));
        if unsafe atomic::load_i32(&mut (*sh).len, 1) >= unsafe (*sh).cap {
            continue;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*sh).spin);
        if unsafe (*sh).len < unsafe (*sh).cap {
            unsafe (*co).run.next = (unsafe (*sh).free_head) as *mut Runnable;
            unsafe (*sh).free_head = co;
            unsafe atomic::store_i32(&mut (*sh).len, (*sh).len + 1, 2);
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
            return true;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
    }
    return false;
}

const TRIM_BATCH: i32 = 32;
const TRIM_INTERVAL_NS: u64 = 10000000;

fn pool_trim(s: *mut Scheduler) {
    if direct_wasm_launch() {
        return;
    }
    let base = unsafe (*s).shards;
    let mut any = false;
    for k in 0..POOL_SHARDS {
        if unsafe atomic::load_i32(&mut (*(base + k)).len, 1) > 0 {
            any = true;
            break;
        }
    }
    if !any {
        return;
    }
    let now = platform::now_ns();
    let last = unsafe atomic::load_u64(&mut (*s).last_trim, 1);
    if now < last + TRIM_INTERVAL_NS || !unsafe atomic::cas_u64(&mut (*s).last_trim, last, now, false, 4, 0) {
        return;
    }
    let mut rem = TRIM_BATCH;
    for k in 0..POOL_SHARDS {
        if rem <= 0 {
            break;
        }
        let sh = unsafe (base + k);
        if unsafe atomic::load_i32(&mut (*sh).len, 1) <= 0 {
            continue;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*sh).spin);
        let mut batch: *mut Coroutine = null;
        while rem > 0 && unsafe (*sh).free_head != null {
            let co = unsafe (*sh).free_head;
            unsafe (*sh).free_head = (unsafe (*co).run.next) as *mut Coroutine;
            unsafe (*co).run.next = batch as *mut Runnable;
            batch = co;
            rem = rem - 1;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
        if batch == null {
            continue;
        }
        let mut co = batch;
        while co != null {
            if unsafe (*co).trimmed == 0 && unsafe sc_runtime::sc_rt_stack_reclaim((*co).stack, (*co).stack_size) == 0 {
                unsafe (*co).trimmed = 1;
            }
            co = (unsafe (*co).run.next) as *mut Coroutine;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*sh).spin);
        co = batch;
        while co != null {
            let nxt = (unsafe (*co).run.next) as *mut Coroutine;
            unsafe (*co).run.next = (unsafe (*sh).cold_head) as *mut Runnable;
            unsafe (*sh).cold_head = co;
            co = nxt;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
    }
}

fn release_block(co: *mut Coroutine) {
    if direct_wasm_launch() {
        let node = co as *mut WasmLaunchNode;
        unsafe stdlib::free(node);
        return;
    }
    let b = reg_take(co);
    release_parts(co);
    if b != null {
        co_free(b);
    }
}

fn release_parts(co: *mut Coroutine) {
    unsafe sc_runtime::sc_rt_stack_free((*co).stack, (*co).stack_size);
    if unsafe (*co).ctx == ((&mut unsafe (*co).ctx_mem[0]) as *mut u64) as *mut void {
        unsafe sc_runtime::sc_rt_ctx_drop((*co).ctx);
    } else {
        unsafe sc_runtime::sc_rt_ctx_free((*co).ctx);
    }
}

fn pool_drain(s: *mut Scheduler) {
    let base = unsafe (*s).shards;
    for k in 0..POOL_SHARDS {
        let sh = unsafe (base + k);
        let mut co = unsafe (*sh).free_head;
        while co != null {
            let nxt = (unsafe (*co).run.next) as *mut Coroutine;
            release_block(co);
            co = nxt;
        }
        unsafe (*sh).free_head = null;
        co = unsafe (*sh).cold_head;
        while co != null {
            let nxt = (unsafe (*co).run.next) as *mut Coroutine;
            release_block(co);
            co = nxt;
        }
        unsafe (*sh).cold_head = null;
        unsafe (*sh).len = 0;
    }
}

fn pool_take_chain(s: *mut Scheduler, w: *mut Worker, n: i32, got: &mut i32) *mut Coroutine {
    *got = 0;
    let base = unsafe (*s).shards;
    let start = shard_hint(w);
    for idx in 0..POOL_SHARDS {
        let sh = unsafe (base + (start + idx & POOL_SHARD_MASK));
        if unsafe atomic::load_i32(&mut (*sh).len, 1) <= 0 {
            continue;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*sh).spin);
        let mut head: *mut Coroutine = null;
        let mut k: i32 = 0;
        while k < n {
            let co = shard_pop_locked(sh);
            if co == null {
                break;
            }
            unsafe (*co).run.next = head as *mut Runnable;
            head = co;
            k = k + 1;
        }
        if k > 0 {
            unsafe atomic::store_i32(&mut (*sh).len, (*sh).len - k, 2);
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
            *got = k;
            return head;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
    }
    return null;
}

fn pool_put_chain(s: *mut Scheduler, w: *mut Worker, head: *mut Coroutine) {
    if head == null {
        return;
    }
    let base = unsafe (*s).shards;
    let start = shard_hint(w);
    let mut co = head;
    for idx in 0..POOL_SHARDS {
        if co == null {
            break;
        }
        let sh = unsafe (base + (start + idx & POOL_SHARD_MASK));
        if unsafe atomic::load_i32(&mut (*sh).len, 1) >= unsafe (*sh).cap {
            continue;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*sh).spin);
        let mut k: i32 = 0;
        while co != null && unsafe (*sh).len + k < unsafe (*sh).cap {
            let nxt = (unsafe (*co).run.next) as *mut Coroutine;
            unsafe (*co).run.next = (unsafe (*sh).free_head) as *mut Runnable;
            unsafe (*sh).free_head = co;
            k = k + 1;
            co = nxt;
        }
        if k > 0 {
            unsafe atomic::store_i32(&mut (*sh).len, (*sh).len + k, 2);
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
    }
    while co != null {
        let nxt = (unsafe (*co).run.next) as *mut Coroutine;
        release_block(co);
        co = nxt;
    }
}

fn my_worker(s: *mut Scheduler) *mut Worker {
    let wi = sc_runtime::sc_rt_widx_get();
    if wi < 0 || wi as usize >= unsafe (*s).nw {
        return null;
    }
    return unsafe ((*s).deques + wi as usize);
}

fn take_block_w(s: *mut Scheduler, w: *mut Worker) *mut Coroutine {
    if w == null || unsafe (*s).stash_max == 0 {
        return pool_take(s);
    }
    let co = unsafe (*w).bhead;
    if co != null {
        unsafe (*w).bhead = (unsafe (*co).run.next) as *mut Coroutine;
        unsafe atomic::store_i32(&mut (*w).blen, (*w).blen - 1, 0);
        unsafe (*co).run.next = null;
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.stash_hits, 1);
        }
        return co;
    }
    if sched_stats_on() {
        stat_bump(&mut unsafe (*w).st.pool_locks, 1);
    }
    let mut got: i32 = 0;
    let chain = pool_take_chain(s, w, unsafe (*s).stash_max, &mut got);
    if chain == null {
        return null;
    }
    unsafe (*w).bhead = (unsafe (*chain).run.next) as *mut Coroutine;
    unsafe atomic::store_i32(&mut (*w).blen, got - 1, 0);
    unsafe (*chain).run.next = null;
    return chain;
}

fn free_coroutine(s: *mut Scheduler, co: *mut Coroutine) {
    let w = my_worker(s);
    if w == null || unsafe (*s).stash_max == 0 {
        if !pool_put(s, co) {
            release_block(co);
        }
        return;
    }
    if unsafe (*w).blen >= unsafe (*s).stash_max {
        let full = unsafe (*w).bhead;
        unsafe (*w).bhead = null;
        unsafe atomic::store_i32(&mut (*w).blen, 0, 0);
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.pool_locks, 1);
        }
        pool_put_chain(s, w, full);
    }
    unsafe (*co).run.next = (unsafe (*w).bhead) as *mut Runnable;
    unsafe (*w).bhead = co;
    unsafe atomic::store_i32(&mut (*w).blen, (*w).blen + 1, 0);
}

fn stash_flush(s: *mut Scheduler, w: *mut Worker) {
    let head = unsafe (*w).bhead;
    unsafe (*w).bhead = null;
    unsafe atomic::store_i32(&mut (*w).blen, 0, 0);
    pool_put_chain(s, w, head);
}

@platform(wasm)
const WASM_THREADED: bool = (TARGET_FEATURES[0] >> 61 & 1) != 0;

@platform(wasm)
const fn direct_wasm_launch() bool {
    return WASM_THREADED;
}

@platform(!wasm)
const fn direct_wasm_launch() bool {
    return false;
}

// Compact direct-execution task block used on threaded Wasm (`run` at offset 0).
@ordered
struct WasmLaunchNode {
    pub run: Runnable,
    pub env_mem: Array<u64, 6>,
}

// OS worker-thread entry point (`arg = *mut Worker`): pins to NUMA node when available, initializes
// the worker's scheduler context, then runs `dequeue_runnable` -> dispatch/context-switch ->
// completion cleanup or park-commit + cancellable-park race re-check until shutdown.
fn worker_main(arg: *mut void) *mut void {
    let w = arg as *mut Worker;
    let s = unsafe (*w).sched;
    let me = unsafe (*w).idx;
    let numa_nodes = pnuma::node_count();
    if numa_nodes > 1 {
        let _ = pnuma::pin_thread_to_node(me % numa_nodes);
    }
    unsafe sc_runtime::sc_rt_widx_set(me as i32);
    unsafe sc_runtime::sc_rt_stack_guard_install();
    unsafe sc_runtime::sc_rt_stack_note_size(G_STACK_SIZE);
    let mut sched_mem = Array::<u64, 2>::new();
    let ctx_inline = sc_runtime::sc_rt_ctx_inline_size() != 0;
    let sched_ctx = if ctx_inline {
        ((&mut sched_mem[0]) as *mut u64) as *mut void
    } else {
        unsafe sc_runtime::sc_rt_ctx_alloc()
    };
    if sched_ctx == null {
        panic("scheduler: cannot allocate a worker context");
    }
    loop {
        let r = dequeue_runnable(s, me);
        if r == null {
            break;
        }
        let kind = unsafe (*r).kind;
        if kind != RK_COROUTINE {
            let je = unsafe (*r).entry;
            let env = unsafe (*r).env;
            let id = unsafe (*r).id;
            unsafe sc_runtime::sc_rt_tls_set(r);
            unsafe __sc_set_task_id(id);
            je(env);
            unsafe __sc_set_task_id(0);
            unsafe sc_runtime::sc_rt_tls_set(null);
            unsafe atomic::store_u64(&mut (*w).done, (*w).done + 1, 2);
            continue;
        }
        if direct_wasm_launch() {
            let je = unsafe (*r).entry;
            let env = unsafe (*r).env;
            let id = unsafe (*r).id;
            unsafe sc_runtime::sc_rt_tls_set(r);
            unsafe __sc_set_task_id(id);
            je(env);
            unsafe __sc_set_task_id(0);
            unsafe sc_runtime::sc_rt_tls_set(null);
            free_coroutine(s, r as *mut Coroutine);
            unsafe atomic::store_u64(&mut (*w).done, (*w).done + 1, 2);
            continue;
        }
        let co = r as *mut Coroutine;
        unsafe (*co).sched_ctx = sched_ctx;
        unsafe atomic::store_i32(&mut (*co).tstate, TS_RUNNING, 0);
        if unsafe (*co).inited == 0 {
            unsafe sc_runtime::sc_rt_ctx_init((*co).ctx, (*co).stack, (*co).stack_size, coroutine_start, co);
            unsafe (*co).inited = 1;
        }
        unsafe sc_runtime::sc_rt_tls_set(co);
        unsafe __sc_set_task_id((*co).run.id);
        unsafe sc_lk_bt_pause();
        unsafe sc_runtime::sc_rt_stk_enter((*co).stk);
        unsafe sc_runtime::sc_rt_ctx_switch(sched_ctx, (*co).ctx);
        unsafe (*co).stk = unsafe sc_runtime::sc_rt_stk_leave();
        unsafe sc_lk_bt_resume();
        unsafe __sc_set_task_id(0);
        unsafe sc_runtime::sc_rt_tls_set(null);
        // Post-switch handling: reclaim completed coroutine, requeue yielded coroutine, or run park commit + cancel re-check.
        if unsafe (*co).done != 0 {
            if unlikely(tracing()) {
                trace("complete", unsafe (*co).run.id);
            }
            while unsafe atomic::load_i32(&mut (*co).handoff, 1) != 0 {
                sc_runtime::sc_rt_cpu_relax();
            }
            if unsafe (*co).memb.head != null {
                let hook = unsafe (*co).memb.hook;
                hook(&mut unsafe (*co).memb);
            }
            if unsafe (*co).stk != null {
                unsafe sc_runtime::sc_rt_stk_release((*co).stk);
                unsafe (*co).stk = null;
            }
            if unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_ACCEPTED {
                unsafe atomic::store_i32(&mut (*co).cancel, CS_FINISHED, 2);
                unsafe atomic::store_u64(&mut (*w).cancelled, (*w).cancelled + 1, 0);
                if unlikely(tracing()) {
                    trace("task reclaimed", unsafe (*co).run.id);
                }
            }
            unsafe atomic::store_i32(&mut (*co).tstate, TS_COMPLETED, 2);
            free_coroutine(s, co);
            unsafe atomic::store_u64(&mut (*w).done, (*w).done + 1, 2);
        } else if unsafe (*co).commit_requeue != 0 {
            unsafe (*co).commit_requeue = 0;
            if !yq_push(w, r) {
                inject(s, r);
            }
        } else {
            let commit = unsafe (*co).commit_fn;
            let arg = unsafe (*co).commit_arg;
            let dl = unsafe (*co).deadline;
            let token = unsafe (*co).tm_token;
            let _ = unsafe atomic::add_i32(&mut (*co).handoff, 1, 2);
            if dl != 0 {
                timer_lock_acquire(s);
                let wake_idx = arm_timer(s, co, dl);
                timer_lock_release(s);
                if wake_idx >= 0 {
                    wake_parked(s, wake_idx as usize);
                }
            }
            commit(arg);
            if unsafe atomic::cas_u32(&mut (*co).park_phase, token | PH_SWITCHING, token | PH_PARKED, false, 4, 0) {
                if unsafe atomic::load_i32(&mut (*co).cancel, 4) == CS_REQUESTED {
                    if unsafe atomic::load_i32(&mut (*co).park_cancellable, 1) != 0 {
                        let wr = unsafe atomic::load_u32(&mut (*co).cancel_wake, 1);
                        if claim(co, token, wr) {
                            if unlikely(tracing()) {
                                trace("cancel wake won", unsafe (*co).run.id);
                            }
                            enqueue_runnable(s, co);
                        }
                    }
                }
            }
            let _ = unsafe atomic::sub_i32(&mut (*co).handoff, 1, 3);
        }
    }
    if unlikely(unsafe atomic::load_i32(&mut G_IO_HOOKS_ON, 1) != 0) {
        let exit_fn = unsafe G_IO_EXIT;
        exit_fn(me);
    }
    stash_flush(s, w);
    if ctx_inline {
        unsafe sc_runtime::sc_rt_ctx_drop(sched_ctx);
    } else {
        unsafe sc_runtime::sc_rt_ctx_free(sched_ctx);
    }
    unsafe sc_runtime::sc_rt_widx_set(-1);
    return null;
}

fn release_unstarted(s: *mut Scheduler)
    requires Global::owns(s, sched_bytes(), CO_ALIGN)
    panics if true
{
    for i in 0..unsafe (*s).nw {
        unsafe (*((*s).deques + i)).buf.free();
    }
    release_arrays(s);
    unsafe (*s).workers.free();
    sched_free(s);
}

fn release_arrays(s: *mut Scheduler) {
    unsafe (*s).timers.free();
    unsafe (*s).idle.free();
    let mut g = Global {};
    let nw = unsafe (*s).nw;
    let pk = unsafe (*s).parkers;
    let dq = unsafe (*s).deques;
    let ir = unsafe (*s).inj_ring;
    let sh = unsafe (*s).shards;
    unsafe (*s).parkers = null;
    unsafe (*s).deques = null;
    unsafe (*s).inj_ring = null;
    unsafe (*s).shards = null;
    if pk != null {
        unsafe g.dealloc(pk, array_bytes::<Parker>(nw), LINE);
    }
    if dq != null {
        unsafe g.dealloc(dq, array_bytes::<Worker>(nw), LINE);
    }
    if ir != null {
        unsafe g.dealloc(ir, array_bytes::<InjSlot>(INJ_CAP), LINE);
    }
    if sh != null {
        unsafe g.dealloc(sh, array_bytes::<PoolShard>(POOL_SHARDS), LINE);
    }
}

fn stash_cap(nw: usize) i32 {
    let cap_max = if direct_wasm_launch() {
        WASM_STASH_MAX
    } else {
        STASH_MAX
    };
    let per = unsafe G_POOL_BUDGET / block_bytes() / (nw + 1);
    return if per < cap_max as usize {
        per as i32
    } else {
        cap_max
    };
}

fn pool_cap(nw: usize, stash: i32) i32 {
    let n = unsafe G_POOL_BUDGET / block_bytes() - nw * stash as usize;
    if direct_wasm_launch() && n > WASM_POOL_CAP as usize {
        return WASM_POOL_CAP;
    }
    if n > 2147483647 {
        return 2147483647;
    }
    return n as i32;
}

// Allocate and initialize the singleton `Scheduler` (workers, parkers, Vyukov injection ring,
// sharded coroutine pool, idle bitmap), install preemption/cancel hooks, and spawn `nw` OS threads.
// Panics if zero worker threads can be created.
fn build_scheduler() *mut Scheduler
    panics if true
    ensures |r| Global::owns(r, sched_bytes(), CO_ALIGN)
{
    let mut g = Global {};
    let s = sched_alloc();
    unsafe G_SEED = resolve_seed();
    unsafe G_DET = unsafe G_SEED;
    if unsafe G_SEED != 0 {
        unsafe G_NWORKERS = 1;
    }
    let nw = if unsafe G_NWORKERS > 0 {
        unsafe G_NWORKERS
    } else {
        platform::ncpu()
    };
    let deques = (unsafe g.alloc(array_bytes::<Worker>(nw), LINE)) as *mut Worker;
    let parkers = (unsafe g.alloc(array_bytes::<Parker>(nw), LINE)) as *mut Parker;
    pnuma::warm_topology();
    if pnuma::node_count() > 1 {
        let dq_bytes = array_bytes::<Worker>(nw);
        if dq_bytes >= 4096 {
            let _ = unsafe pnuma::set_memory_policy(deques, dq_bytes, pnuma::MemPolicy::Interleave(0));
        }
        let pk_bytes = array_bytes::<Parker>(nw);
        if pk_bytes >= 4096 {
            let _ = unsafe pnuma::set_memory_policy(parkers, pk_bytes, pnuma::MemPolicy::Interleave(0));
        }
    }
    let inj_ring = (unsafe g.alloc(array_bytes::<InjSlot>(INJ_CAP), LINE)) as *mut InjSlot;
    for i in 0..INJ_CAP {
        unsafe inj_ring[inj_slot_idx(i)] = InjSlot { seq: i, val: null };
    }
    let shards = (unsafe g.alloc(array_bytes::<PoolShard>(POOL_SHARDS), LINE)) as *mut PoolShard;
    let words = (nw + 63) / 64;
    let mut idle = Vector::<u64>::with_capacity(words);
    for _i in 0..words {
        idle.push(0);
    }
    let idle_ptr = idle.as_mut_ptr();
    let stash = stash_cap(nw);
    let fcap = pool_cap(nw, stash);
    let base_cap = fcap / POOL_SHARDS as i32;
    let rem_cap = fcap % POOL_SHARDS as i32;
    for i in 0..POOL_SHARDS {
        let sc = base_cap + if i as i32 < rem_cap {
            1
        } else {
            0
        };
        unsafe shards[i] = PoolShard { free_head: null, cold_head: null, len: 0, cap: sc, spin: 0 };
    }
    unsafe s[0] = Scheduler {
        deques: deques,
        nw: nw,
        parkers: parkers,
        inj_ring: inj_ring,
        shards: shards,
        idle_ptr: idle_ptr,
        idle_words: words,
        free_cap: fcap,
        stash_max: stash,
        idle: idle,
        workers: Vector::<*mut void>::new(),
        pad_ro: Array::<u64, 2>::new(),
        inj_tail: 0,
        pad_injt: Array::<u64, 15>::new(),
        inj_head: 0,
        inj_len: 0,
        ovf_len: 0,
        pad_injh: Array::<u64, 14>::new(),
        ovf_head: null,
        ovf_tail: null,
        ovf_lock: 0,
        pad_ovf0: 0,
        pad_ovf: Array::<u64, 13>::new(),
        spinning: 0,
        spin_budget: SPIN_MAX,
        shutting_down: 0,
        pad_spin0: 0,
        pad_spin: Array::<u64, 14>::new(),
        last_trim: 0,
        timer_lock: 0,
        timer_len: 0,
        timer_waiter: -1,
        pad_tm0: 0,
        timer_seq: 0,
        timers: RawBuf::<TimerEntry>::empty(),
    };
    for i in 0..nw
        invariant Global::owns(s, sched_bytes(), CO_ALIGN)
    {
        unsafe parkers[i] = Parker { state: PK_AWAKE };
    }
    for i in 0..nw
        invariant Global::owns(s, sched_bytes(), CO_ALIGN)
    {
        let buf = Vector::<*mut Runnable>::with_capacity(DEQUE_CAP);
        let seed = 0x9e3779b97f4a7c15u64.wrapping_add((i as u64 + 1).wrapping_mul(0x632be59bd9b4e019));
        unsafe deques[i] = Worker {
            buf: buf,
            head: 0,
            tail: 0,
            rng: seed,
            tick: 0,
            idx: i,
            sched: s,
            bhead: null,
            blen: 0,
            yhead: null,
            ytail: null,
            ylen: 0,
            runnext: 0,
            pad: Array::<u64, WORKER_PAD_WORDS>::new(),
            done: 0,
            cancelled: 0,
            spawned: 0,
            id_next: 0,
            id_end: 0,
            st: SchedStats::zero(),
        };
    }
    // Spawn OS worker threads; tolerate partial thread-creation failure as long as >= 1 worker starts.
    unsafe sc_runtime::sc_rt_stack_note_size(G_STACK_SIZE);
    unsafe __sc_set_preempt_hook(preempt_yield);
    unsafe __sc_set_cancel_hook(cancel_safepoint_tick);
    let mut started: usize = 0;
    let mut rc: i32 = 0;
    for i in 0..nw
        invariant Global::owns(s, sched_bytes(), CO_ALIGN) && started <= i
    {
        let mut h: *mut void = null;
        rc = unsafe sc_runtime::sc_rt_thread_create(&mut h, worker_main, deques + i);
        if rc != 0 {
            break;
        }
        unsafe (*s).workers.push(h);
        started = started + 1;
    }
    if started == 0 {
        release_unstarted(s);
        panic("scheduler: cannot create a worker thread");
    }
    if started < nw {
        eprintln("super-c: scheduler started {} of {} workers (thread creation failed with code {})", started, nw, rc);
    }
    return s;
}

fn running() *mut Scheduler {
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 1) != 2 {
        return null;
    }
    return unsafe G_SCHED;
}

/// Lazily starts the worker pool if not yet running and returns the global [`Scheduler`] pointer.
pub fn ensure_started() *mut Scheduler {
    unsafe {
        let sp = (&mut G_STATE) as *mut i32;
        if atomic::load_i32(sp, 1) == 2 {
            return G_SCHED;
        }
        if atomic::cas_i32(sp, 0, 1, false, 4, 0) {
            G_STACK_SIZE = stack_size();
            reg_init();
            let s = build_scheduler();
            G_SCHED = s;
            atomic::store_i32(sp, 2, 2);
            return s;
        }
        while atomic::load_i32(sp, 1) != 2 {
            sc_runtime::sc_rt_thread_yield();
        }
        return G_SCHED;
    }
}

/// Per-closure trampoline that moves `F` out of its heap box, frees the box, and invokes it.
///
/// Safety: `env` must be a heap allocation of `F` produced by [`submit`].
pub unsafe fn job_entry<F: fn move()>(env: *mut void)
    requires Global::owns(env, sizeof(F), alignof(F))
{
    let pp = env as *mut F;
    let f = unsafe {
        pp[0]
    };
    let mut g = Global {};
    g.dealloc(env, sizeof(F), alignof(F));
    f();
}

/// Per-closure trampoline for a closure stored inline inside `Coroutine.env_mem`.
///
/// Safety: `env` must point to an initialized inline `F` inside the active coroutine block.
pub unsafe fn job_entry_inline<F: fn move()>(env: *mut void) {
    let pp = env as *mut F;
    let f = unsafe {
        pp[0]
    };
    f();
}

/// Spawns a coroutine executing `entry(env)` on a guard-paged stack.
///
/// Safety: `entry` and `env` must remain valid until `entry` consumes `env`.
pub unsafe fn spawn_coroutine(entry: fn(*mut void) void, env: *mut void)
    requires pre_of(entry, env)
    panics if true
{
    spawn_coroutine_env(entry, env, null, 0);
}

fn prefault_stack_top(stk: *mut void, size: usize) {
    let pg = sc_runtime::sc_rt_page_size();
    if pg == 0 || size == 0 {
        return;
    }
    let two_pg = if pg <= usize::MAX / 2 {
        pg * 2
    } else {
        pg
    };
    let n = if size < two_pg {
        size
    } else {
        two_pg
    };
    let top = unsafe (stk as *mut u8 + (size - n));
    let _ = unsafe vm::advise(top, n, vm::Advice::WillNeed);
}

/// Spawns a coroutine copying `inline_len` (`<= ENV_INLINE`) bytes from `inline_src` into the
/// block's inline closure storage and passing its address to `entry`.
///
/// Safety: `inline_src` must be readable for `inline_len` bytes and ownership must be transferred.
pub unsafe fn spawn_coroutine_env(entry: fn(*mut void) void, env: *mut void, inline_src: *const void, inline_len: usize)
    requires inline_len == 0 && pre_of(entry, env) || inline_len != 0 && pre_any(entry)
    panics if true
{
    if direct_wasm_launch() {
        let s = ensure_started();
        let w = my_worker(s);
        let mut node = take_block_w(s, w) as *mut WasmLaunchNode;
        if node == null {
            if sched_stats_on() && w != null {
                stat_bump(&mut (*w).st.block_allocs, 1);
            }
            node = stdlib::malloc(sizeof(WasmLaunchNode)) as *mut WasmLaunchNode;
            if node == null {
                panic("scheduler: cannot allocate a wasm task block");
            }
        }
        let mut envp = env;
        if inline_len != 0 {
            envp = &mut (*node).env_mem[0];
            let _ = cstring::memcpy(envp, inline_src, inline_len);
        }
        let tid = next_task_id_w(w);
        (*node).run = Runnable { next: null, entry: entry, env: envp, id: tid, kind: RK_COROUTINE, pad: 0 };
        if unlikely(tracing()) {
            trace("spawn coroutine", tid);
        }
        enqueue_run_w(s, w, node as *mut Runnable);
        return;
    }
    let s = ensure_started();
    let w = my_worker(s);
    let mut co = take_block_w(s, w);
    let mut pst: u32 = 0;
    let mut reuse_slot: *mut TaskSlot = null;
    let mut reuse_done_state: u64 = 0;
    // 1. Obtain a coroutine block (fresh guarded stack + context, or recycled pooled block under seqlock).
    let fresh = co == null;
    if fresh {
        if sched_stats_on() && w != null {
            stat_bump(&mut (*w).st.block_allocs, 1);
        }
        co = co_alloc();
        let size = G_STACK_SIZE;
        let stk = sc_runtime::sc_rt_stack_alloc(size);
        if stk == null {
            co_free(co);
            panic("scheduler: cannot map a guarded task stack");
        }
        prefault_stack_top(stk, size);
        let mut ctx: *mut void = null;
        let cs = sc_runtime::sc_rt_ctx_inline_size();
        if cs != 0 && cs <= sizeof(Array<u64, 2>) {
            (*co).ctx_mem = Array::<u64, 2>::new();
            ctx = &mut (*co).ctx_mem[0];
        } else {
            ctx = sc_runtime::sc_rt_ctx_alloc();
            if ctx == null {
                sc_runtime::sc_rt_stack_free(stk, size);
                co_free(co);
                panic("scheduler: cannot allocate a task context");
            }
        }
        (*co).ctx = ctx;
        (*co).stack = stk;
        (*co).stack_size = size;
        (*co).slot = SLOT_NONE;
        (*co).theap = TH_NONE;
        (*co).wait_holder = 0;
        (*co).wait_aux_a = 0;
        (*co).wait_aux_b = 0;
        (*co).held_len = 0;
    } else {
        pst = atomic::load_u32(&mut (*co).park_state, 0);
        sc_runtime::sc_rt_ctx_drop((*co).ctx);
        if unlikely((*co).trimmed != 0) {
            sc_runtime::sc_rt_stack_reuse((*co).stack, (*co).stack_size);
            prefault_stack_top((*co).stack, (*co).stack_size);
        }
        if (*co).slot != SLOT_NONE {
            let sl = reg_slot(G_REG, (*co).slot as usize);
            reuse_done_state = slot_write_begin(sl);
            reuse_slot = sl;
        }
        if unlikely(deadlock_detect_on()) {
            (*co).wait_holder = 0;
            (*co).wait_aux_a = 0;
            (*co).wait_aux_b = 0;
            (*co).held_len = 0;
        }
    }
    // 2. Copy optional inline closure payload, reset per-task metadata, publish slot, and enqueue.
    let mut envp = env;
    if inline_len != 0 {
        envp = &mut (*co).env_mem[0];
        let _ = cstring::memcpy(envp, inline_src, inline_len);
    }
    let tid = next_task_id_w(w);
    (*co).run = Runnable { next: null, entry: entry, env: envp, id: tid, kind: RK_COROUTINE, pad: 0 };
    (*co).done = 0;
    (*co).trimmed = 0;
    (*co).sched_ctx = null;
    (*co).commit_fn = commit_nop;
    (*co).commit_arg = null;
    (*co).commit_requeue = 0;
    (*co).inited = 0;
    atomic::store_u32(&mut (*co).park_state, pst, 0);
    (*co).deadline = 0;
    (*co).tm_token = 0;
    (*co).tstate = TS_RUNNABLE;
    (*co).cancel = CS_NONE;
    (*co).cancel_reason = CR_NONE;
    (*co).cancel_wake = 0;
    (*co).park_phase = pst & ~WR_MASK | PH_NOT_PARKING;
    (*co).park_cancellable = 0;
    (*co).cmask = 0;
    (*co).pmask = 0;
    (*co).wait_kind = WK_NONE;
    (*co).wait_obj = 0;
    (*co).scope_deadline = current_deadline();
    (*co).handoff = 0;
    (*co).unwound = 0;
    (*co).memb.head = null;
    (*co).stk = null;
    if fresh {
        if !reg_assign(co) {
            release_parts(co);
            co_free(co);
            panic("scheduler: the task registry is full (one slot per live task)");
        }
    } else if reuse_slot != null {
        slot_write_end(reuse_slot, reuse_done_state);
    }
    if unlikely(tracing()) {
        trace("spawn coroutine", tid);
    }
    enqueue_run_w(s, w, co as *mut Runnable);
}

/// Initializes a caller-owned non-parking [`Runnable`] job header (`RK_JOB`).
///
/// Safety: `r` must point to valid writable storage that outlives `entry(env)`.
pub unsafe fn job_init(r: *mut Runnable, entry: fn(*mut void) void, env: *mut void) {
    r[0] = Runnable { next: null, entry: entry, env: env, id: 0, kind: RK_JOB, pad: 0 };
}

/// Submits a contiguous array of `n` caller-owned [`Runnable`] jobs spaced `stride` bytes apart.
///
/// Safety: All `n` job records must remain valid until each job signals completion inside `entry`.
pub unsafe fn submit_jobs(first: *mut Runnable, stride: usize, n: usize) {
    if n == 0 {
        return;
    }
    let s = ensure_started();
    let base = atomic::add_u64(&mut G_NEXT_ID, n as u64, 0) + 1;
    let wi = sc_runtime::sc_rt_widx_get();
    let on_pool = wi >= 0 && wi as usize < (*s).nw;
    let do_trace = unlikely(tracing());
    if on_pool {
        let w = (*s).deques + wi as usize;
        atomic::store_u64(&mut (*w).spawned, (*w).spawned + n as u64, 0);
        let t0 = atomic::load_usize(dq_tail(w), 0);
        let h = atomic::load_usize(dq_head(w), 1);
        let avail = DEQUE_CAP - (t0 - h);
        let push_n = if n < avail {
            n
        } else {
            avail
        };
        for i in 0..push_n {
            let r = (first as *mut u8 + i * stride) as *mut Runnable;
            (*r).id = base + i as u64;
            if do_trace {
                trace("spawn job", (*r).id);
            }
            slot_store(w, t0 + i, r);
        }
        if push_n > 0 {
            atomic::store_usize(dq_tail(w), t0 + push_n, 2);
            if sched_stats_on() {
                stat_bump(&mut (*w).st.pushes, push_n as u64);
            }
        }
        if push_n < n {
            if sched_stats_on() {
                stat_bump(&mut (*w).st.spills, (n - push_n) as u64);
            }
            let mut head: *mut Runnable = null;
            let mut tail: *mut Runnable = null;
            let mut chained: i32 = 0;
            for i in push_n..n {
                let r = (first as *mut u8 + i * stride) as *mut Runnable;
                (*r).id = base + i as u64;
                if do_trace {
                    trace("spawn job", (*r).id);
                }
                if tail == null {
                    head = r;
                } else {
                    (*tail).next = r;
                }
                tail = r;
                chained = chained + 1;
            }
            inject_chain(s, head, tail, chained);
        }
        if push_n > 0 {
            if push_n == 1 {
                signal_work(s);
            } else {
                signal_work_n(s, 2);
            }
        }
        return;
    }
    let _ = atomic::add_u64(&mut G_SPAWNED_EXT, n as u64, 0);
    let mut head: *mut Runnable = null;
    let mut tail: *mut Runnable = null;
    for i in 0..n {
        let r = (first as *mut u8 + i * stride) as *mut Runnable;
        (*r).id = base + i as u64;
        if do_trace {
            trace("spawn job", (*r).id);
        }
        if tail == null {
            head = r;
        } else {
            (*tail).next = r;
        }
        tail = r;
    }
    inject_chain(s, head, tail, n as i32);
}

/// Returns whether shutdown has closed the runtime to new task submissions.
pub fn closed() bool {
    return unsafe atomic::load_i32(&mut G_CLOSED, 1) != 0;
}

/// Spawns detached `Send + 'static` closure `f` onto the M:N coroutine scheduler.
pub fn submit<F: fn move() + Send + 'static>(f: F) {
    if closed() {
        return;
    }
    if sizeof(F) <= ENV_INLINE && alignof(F) <= 8 {
        let src = (&f) as *const F;
        unsafe spawn_coroutine_env(job_entry_inline::<F>, null, src, sizeof(F));
        forget(f);
        return;
    }
    let mut g = Global {};
    let slot = (unsafe g.alloc(sizeof(F), alignof(F))) as *mut F;
    unsafe slot[0] = f;
    unsafe spawn_coroutine(job_entry::<F>, slot);
}

/// Returns the currently executing [`Coroutine`] on this worker, or `null` on a plain thread or job.
pub fn current() *mut Coroutine {
    if direct_wasm_launch() {
        return null;
    }
    let t = (unsafe sc_runtime::sc_rt_tls_get()) as *mut Runnable;
    if t != null && unsafe (*t).kind != RK_COROUTINE {
        return null;
    }
    return t as *mut Coroutine;
}

/// Returns the running coroutine's [`Membership`] list, or `null` off a coroutine.
pub fn current_membership() *mut Membership {
    let co = current();
    if co == null || unsafe (*co).slot == SLOT_NONE {
        return null;
    }
    return &mut unsafe (*co).memb;
}

/// Returns `true` when executing inside a non-parking data-parallel job (`RK_JOB`).
pub fn in_job() bool {
    let t = (unsafe sc_runtime::sc_rt_tls_get()) as *mut Runnable;
    return t != null && unsafe (*t).kind != RK_COROUTINE;
}

/// Begins a park cycle on `co` and returns the unique generation token for this wait.
///
/// Safety: Must be called only by the coroutine currently running as `co`.
pub unsafe fn park_begin(co: *mut Coroutine) u32 {
    let p = &mut (*co).park_state;
    let t = (atomic::load_u32(p, 0) >> WR_BITS) + 1 << WR_BITS;
    atomic::store_u32(p, t, 4);
    atomic::store_u32(&mut (*co).park_phase, t | PH_PREPARING, 2);
    return t;
}

/// Suspends the current coroutine until woken or `deadline` (`0` = untimed), invoking
/// `commit(arg)` on the worker after context save, and returns the winning `WR_*` wake reason.
///
/// Safety: `token` must come from [`park_begin`] on the current coroutine and `commit`/`arg` must
/// be safe to execute on the worker thread after saving context.
@noinline
@cold
pub unsafe fn park_timed(token: u32, deadline: u64, commit: fn(*mut void) void, arg: *mut void, cancellable: bool) u32 {
    let co = current();
    if unlikely(tracing()) {
        trace(
            if deadline != 0 {
                "park (timed)"
            } else {
                "park"
            },
            (*co).run.id,
        );
    }
    let c = cancellable && (*co).cmask == 0 && atomic::load_i32(&mut (*co).cancel, 0) != CS_ACCEPTED;
    atomic::store_i32(
        &mut (*co).park_cancellable,
        if c {
            1
        } else {
            0
        },
        2,
    );
    let mut eff_dl = deadline;
    let mut drop_capped = false;
    if cancellable && (*co).cmask == 0 {
        let sd = (*co).scope_deadline;
        if sd != 0 && (eff_dl == 0 || sd < eff_dl) {
            eff_dl = sd;
        }
    }
    if (*co).cmask > 0 {
        let dms = drop_wait_ms();
        if dms > 0 {
            let cap_dl = deadline_after(dms.saturating_mul(1000000u64));
            if eff_dl == 0 || cap_dl < eff_dl {
                eff_dl = cap_dl;
                drop_capped = true;
            }
        }
    }
    (*co).commit_fn = commit;
    (*co).commit_arg = arg;
    (*co).deadline = eff_dl;
    (*co).tm_token = token;
    atomic::store_u32(&mut (*co).park_phase, token | PH_SWITCHING, 2);
    sc_runtime::sc_rt_ctx_switch((*co).ctx, (*co).sched_ctx);
    let reason = atomic::load_u32(&mut (*co).park_state, 1) & WR_MASK;
    atomic::store_u32(&mut (*co).park_phase, token | PH_RESUMING, 0);
    atomic::store_i32(&mut (*co).park_cancellable, 0, 0);
    if drop_capped && reason == WR_TIMEOUT {
        eprintln("super-c: task {} destructor wait exceeded SC_DROP_WAIT_MS ({} ms)", (*co).run.id, drop_wait_ms());
        stdlib::abort();
    }
    return reason;
}

/// Suspends the current coroutine without a deadline; equivalent to [`park_timed`] with `deadline = 0`.
///
/// Safety: Same preconditions as [`park_timed`].
pub unsafe fn park_current(token: u32, commit: fn(*mut void) void, arg: *mut void, cancellable: bool) u32 {
    return park_timed(token, 0, commit, arg, cancellable);
}

/// Marks the current park cycle completely finished after registrations and wait notes are cleared.
///
/// Safety: Must be called only by the coroutine currently running as `co`.
pub unsafe fn park_done(co: *mut Coroutine) {
    let t = atomic::load_u32(&mut (*co).park_state, 0) & ~WR_MASK;
    atomic::store_u32(&mut (*co).park_phase, t | PH_NOT_PARKING, 0);
}

/// Attempts to wake `co` matching `token` with [`WR_NOTIFY`], returning `true` if this call won.
///
/// Safety: `co` must remain a live coroutine allocation while the caller holds its queue lock.
pub unsafe fn wake(co: *mut Coroutine, token: u32) bool {
    return wake_as(co, token, WR_NOTIFY);
}

/// Attempts to wake `co` matching `token` with explicit `reason` (`WR_*`), returning `true` if won.
///
/// Safety: `co` must remain a live coroutine allocation while the caller holds its registration.
pub unsafe fn wake_as(co: *mut Coroutine, token: u32, reason: u32) bool {
    if !claim(co, token, reason) {
        return false;
    }
    if unlikely(tracing()) {
        trace("wake", (*co).run.id);
    }
    enqueue_runnable(G_SCHED, co);
    return true;
}

/// Claims `co`'s park token with `reason` without yet scheduling it; pair with [`run_claimed`].
///
/// Safety: Every claimed coroutine must subsequently be passed to [`run_claimed`].
pub unsafe fn claim_wake(co: *mut Coroutine, token: u32, reason: u32) bool {
    return claim(co, token, reason);
}

/// Enqueues a chain of `n` [`claim_wake`] winners linked via `run.next` from `head` to `tail`.
///
/// Safety: Every node in the chain must have been claimed by [`claim_wake`] and not yet submitted.
pub unsafe fn run_claimed(head: *mut Coroutine, tail: *mut Coroutine, n: i32) {
    let s = G_SCHED;
    let mut co = head;
    let mut left = n;
    while left > 0 {
        atomic::store_i32(&mut (*co).tstate, TS_RUNNABLE, 0);
        if unlikely(tracing()) {
            trace("wake", (*co).run.id);
        }
        co = (*co).run.next as *mut Coroutine;
        left = left - 1;
    }
    if n == 1 {
        enqueue_run(s, head as *mut Runnable);
        return;
    }
    inject_chain(s, head as *mut Runnable, tail as *mut Runnable, n);
}

/// Removes `co`'s armed timer entry if woken before its deadline; must be called before re-parking.
///
/// Safety: Must be called only by the coroutine currently running as `co`.
pub unsafe fn cancel_timer(co: *mut Coroutine) {
    if likely(atomic::load_i32(&mut (*co).theap, 1) == TH_NONE) {
        return;
    }
    let s = G_SCHED;
    if s == null {
        return;
    }
    timer_lock_acquire(s);
    disarm_timer(s, co);
    timer_lock_release(s);
}

/// Cooperatively requests cancellation of the task identified by `key` with `reason` (`CR_*`).
///
/// Returns `true` if `key` still named a live task; retains the first request's reason.
pub fn request_cancel(key: TaskKey, reason: u32) bool {
    return request_cancel_wake(key, reason, WR_CANCEL);
}

fn request_cancel_wake(key: TaskKey, reason: u32, wr: u32) bool {
    let r = reg_load();
    if key.slot == SLOT_NONE || r == null {
        return false;
    }
    if key.slot as usize >= unsafe atomic::load_usize(&mut (*r).len, 1) {
        return false;
    }
    let sl = reg_slot(r, key.slot as usize);
    if !slot_read_lock_gen(sl, key.gen) {
        return false;
    }
    let co = unsafe (*sl).co;
    let live = co != null && unsafe atomic::load_i32(&mut (*co).tstate, 1) != TS_COMPLETED;
    if live {
        request_cancel_co(co, reason, wr);
    }
    slot_read_unlock(sl);
    return live;
}

fn request_cancel_co(co: *mut Coroutine, reason: u32, wr: u32) {
    let _ = unsafe atomic::cas_u32(&mut (*co).cancel_reason, CR_NONE, reason, false, 4, 0);
    let _ = unsafe atomic::cas_u32(&mut (*co).cancel_wake, 0, wr, false, 4, 0);
    if !unsafe atomic::cas_i32(&mut (*co).cancel, CS_NONE, CS_REQUESTED, false, 4, 0) {
        return;
    }
    if unlikely(tracing()) {
        trace("cancel requested", unsafe (*co).run.id);
    }
    cancel_nudge(co);
}

fn cancel_nudge(co: *mut Coroutine) {
    let mut looks: i32 = 0;
    while looks < 64 {
        looks = looks + 1;
        let ps = unsafe atomic::load_u32(&mut (*co).park_state, 4);
        if (ps & WR_MASK) != 0 {
            if unlikely(tracing()) {
                trace("cancel wake lost to another waker", unsafe (*co).run.id);
            }
            return;
        }
        let ph = unsafe atomic::load_u32(&mut (*co).park_phase, 4);
        if ph == (ps | PH_PARKED) {
            if unsafe atomic::load_i32(&mut (*co).park_cancellable, 1) == 0 {
                return;
            }
            let wr = unsafe atomic::load_u32(&mut (*co).cancel_wake, 1);
            if claim(co, ps, wr) {
                if unlikely(tracing()) {
                    trace("cancel wake won", unsafe (*co).run.id);
                }
                enqueue_runnable(unsafe G_SCHED, co);
                return;
            }
            continue;
        }
        if ph >> WR_BITS != ps >> WR_BITS {
            continue;
        }
        return;
    }
}

/// Returns `true` if a cancellation request is pending (not yet accepted) on the current task.
pub fn cancel_requested() bool {
    let co = current();
    if co == null {
        return false;
    }
    return unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_REQUESTED;
}

/// Returns `true` if the current task has accepted cancellation and is unwinding.
pub fn cancelling() bool {
    let co = current();
    if co == null {
        return false;
    }
    return unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_ACCEPTED;
}

/// Accepts a pending cancellation on the current task after wait cleanup has completed (idempotent).
pub fn cancel_accept() {
    let co = current();
    if co == null {
        return;
    }
    if unsafe atomic::cas_i32(&mut (*co).cancel, CS_REQUESTED, CS_ACCEPTED, false, 4, 0) {
        if unlikely(tracing()) {
            trace("cleanup begin", unsafe (*co).run.id);
        }
    }
}

/// Accepts a pending cancellation after a cancellable wait removed all external registrations,
/// returning `true` when cleanup unwind must begin.
pub fn cancel_after_wait(cancellable: bool) bool {
    if !cancellable {
        return false;
    }
    let co = current();
    if co == null || unsafe (*co).cmask != 0 {
        return false;
    }
    if unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_REQUESTED {
        cancel_accept();
    }
    return unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_ACCEPTED;
}

/// Compiler-emitted cancellation-edge probe: `0` normal, `1` unwound poison, `2` real value
/// returned while task accepted cancellation.
pub fn cancel_probe() i32 {
    let co = current();
    if co == null {
        return 0;
    }
    if unsafe (*co).unwound != 0 {
        return 1;
    }
    if unsafe (*co).cmask != 0 {
        return 0;
    }
    if unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_ACCEPTED {
        return 2;
    }
    return 0;
}

/// Compiler-inserted entry hook for a cancellation cleanup ladder; masks nested cancellation edges.
@cold
pub fn cancel_ladder_begin() {
    let co = current();
    if co == null {
        return;
    }
    unsafe (*co).unwound = 0;
    unsafe (*co).cmask = unsafe (*co).cmask.wrapping_add(1);
}

/// Compiler-inserted exit hook for a cancellation cleanup ladder; restores mask and marks unwind.
@cold
pub fn cancel_ladder_end() {
    let co = current();
    if co == null {
        return;
    }
    unsafe (*co).cmask = unsafe (*co).cmask.wrapping_sub(1);
    unsafe (*co).unwound = 1;
}

fn cancel_safepoint_tick() i32 {
    if cancel_point() {
        return 1;
    }
    return 0;
}

/// Explicit cooperative cancellation point; accepts a pending unmasked request and returns `true`
/// when the caller must unwind.
pub fn cancel_point() bool {
    let co = current();
    if co == null {
        return false;
    }
    if unsafe (*co).cmask != 0 {
        return false;
    }
    if unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_REQUESTED {
        cancel_accept();
    }
    return unsafe atomic::load_i32(&mut (*co).cancel, 1) == CS_ACCEPTED;
}

/// Enters a re-entrant cancellation-masked region where waits and `cancel_point` ignore cancels.
pub fn cancel_mask_enter() {
    let co = current();
    if co == null {
        return;
    }
    unsafe (*co).cmask = unsafe (*co).cmask.wrapping_add(1);
}

/// Leaves a cancellation-masked region entered via [`cancel_mask_enter`].
pub fn cancel_mask_exit() {
    let co = current();
    if co == null {
        return;
    }
    if unsafe (*co).cmask <= 0 {
        panic("cancel_mask_exit without a matching cancel_mask_enter");
    }
    unsafe (*co).cmask = unsafe (*co).cmask.wrapping_sub(1);
}

/// Enters a re-entrant preemption-masked region keeping the current worker across loop safepoints.
pub fn preempt_mask_enter() {
    let co = current();
    if co == null {
        return;
    }
    unsafe (*co).pmask = unsafe (*co).pmask + 1;
}

/// Leaves a preemption-masked region entered via [`preempt_mask_enter`].
pub fn preempt_mask_exit() {
    let co = current();
    if co == null {
        return;
    }
    if unsafe (*co).pmask <= 0 {
        panic("preempt_mask_exit without a matching preempt_mask_enter");
    }
    unsafe (*co).pmask = unsafe (*co).pmask - 1;
}

/// Returns the current coroutine's stable task ID, or `0` on a plain thread or job.
pub fn current_task_id() u64 {
    let co = current();
    if co == null {
        return 0;
    }
    return unsafe (*co).run.id;
}

/// Records lock address `addr` as held by the current coroutine for deadlock cycle detection.
@noinline
@cold
pub fn lock_note_acquire(addr: usize) {
    let co = current();
    if co == null || addr == 0 {
        return;
    }
    let n = (unsafe (*co).held_len) as usize;
    if n < HELD_LOCKS_MAX {
        unsafe atomic::store_usize(&mut (*co).held_locks[n], addr, 0);
        unsafe atomic::store_u32(&mut (*co).held_len, (n + 1) as u32, 2);
    }
}

/// Removes lock address `addr` from the current coroutine's held-lock diagnostic set.
@noinline
@cold
pub fn lock_note_release(addr: usize) {
    let co = current();
    if co == null || addr == 0 {
        return;
    }
    let n = (unsafe (*co).held_len) as usize;
    let mut k = n;
    while k > 0 {
        k -= 1;
        if unsafe (*co).held_locks[k] == addr {
            let mut j = k;
            while j + 1 < n {
                let nxt = unsafe (*co).held_locks[j + 1];
                unsafe atomic::store_usize(&mut (*co).held_locks[j], nxt, 0);
                j += 1;
            }
            unsafe atomic::store_u32(&mut (*co).held_len, (n - 1) as u32, 2);
            return;
        }
    }
}

/// Records wait kind `kind` (`WK_*`) and target `obj` on `co` for diagnostics.
///
/// Safety: `co` must be the currently executing coroutine.
pub unsafe fn wait_note_co(co: *mut Coroutine, kind: i32, obj: usize) {
    atomic::store_usize(&mut (*co).wait_obj, obj, 0);
    atomic::store_i32(&mut (*co).wait_kind, kind, 2);
}

/// Records wait metadata plus optional holder task ID and resource counts on `co`.
///
/// Safety: `co` must be the currently executing coroutine.
pub unsafe fn wait_note_ex_co(co: *mut Coroutine, kind: i32, obj: usize, holder: u64, aux_a: u64, aux_b: u64) {
    if unlikely(deadlock_detect_on() || holder != 0 || aux_a != 0 || aux_b != 0) {
        atomic::store_u64(&mut (*co).wait_holder, holder, 0);
        atomic::store_u64(&mut (*co).wait_aux_a, aux_a, 0);
        atomic::store_u64(&mut (*co).wait_aux_b, aux_b, 0);
    }
    atomic::store_usize(&mut (*co).wait_obj, obj, 0);
    atomic::store_i32(&mut (*co).wait_kind, kind, 2);
}

/// Clears diagnostic wait metadata on `co`.
///
/// Safety: `co` must be the currently executing coroutine.
pub unsafe fn wait_clear_co(co: *mut Coroutine) {
    atomic::store_i32(&mut (*co).wait_kind, WK_NONE, 0);
    atomic::store_usize(&mut (*co).wait_obj, 0, 0);
    if unlikely(deadlock_detect_on()) {
        atomic::store_u64(&mut (*co).wait_holder, 0, 0);
        atomic::store_u64(&mut (*co).wait_aux_a, 0, 0);
        atomic::store_u64(&mut (*co).wait_aux_b, 0, 0);
    }
}

/// Records wait kind `kind` (`WK_*`) and target `obj` on the current task for diagnostics.
pub fn wait_note(kind: i32, obj: usize) {
    let co = current();
    if co == null {
        return;
    }
    unsafe wait_note_co(co, kind, obj);
}

/// Records wait metadata plus optional holder task ID and auxiliary counts on the current task.
pub fn wait_note_ex(kind: i32, obj: usize, holder: u64, aux_a: u64, aux_b: u64) {
    let co = current();
    if co == null {
        return;
    }
    unsafe wait_note_ex_co(co, kind, obj, holder, aux_a, aux_b);
}

/// Clears the current task's diagnostic wait metadata before cancellation propagation.
pub fn wait_clear() {
    let co = current();
    if co == null {
        return;
    }
    unsafe wait_clear_co(co);
}

/// Returns the total number of tasks that completed via accepted cancellation.
pub fn cancelled_tasks() usize {
    let mut n = unsafe atomic::load_u64(&mut G_CANCELLED_BASE, 1);
    let s = running();
    if s != null {
        for i in 0..unsafe (*s).nw {
            n = n + unsafe atomic::load_u64(&mut (*((*s).deques + i)).cancelled, 1);
        }
    }
    return n as usize;
}

/// Computes a saturated monotonic deadline `ns` nanoseconds from now.
pub fn deadline_after(ns: u64) u64 {
    return platform::now_ns().saturating_add(ns);
}

/// Suspends for `ns` nanoseconds, parking on the timer heap inside a coroutine or sleeping on OS threads.
pub fn sleep_ns(ns: i64) {
    if ns <= 0 {
        return;
    }
    let mut dl = deadline_after(ns as u64);
    let sd = current_deadline();
    if sd != 0 && sd < dl {
        dl = sd;
    }
    let now = platform::now_ns();
    if dl <= now {
        return;
    }
    let co = current();
    if co == null {
        replay_release();
        let rem = dl - now;
        let clamped = if rem > 9223372036854775807u64 {
            9223372036854775807i64
        } else {
            rem as i64
        };
        sc_runtime::sc_rt_sleep_ns(clamped);
        return;
    }
    wait_note(WK_SLEEP, 0);
    let token = unsafe park_begin(co);
    let _ = unsafe park_timed(token, dl, commit_nop, null, true);
    unsafe cancel_timer(co);
    wait_clear();
    unsafe park_done(co);
    let _ = cancel_after_wait(true);
}

/// Returns the current coroutine's process-unique ID, or `0` on a plain thread.
pub fn current_id() u64 {
    let t = (unsafe sc_runtime::sc_rt_tls_get()) as *mut Coroutine;
    if t == null {
        return 0;
    }
    return unsafe (*t).run.id;
}

/// Returns total spawned tasks (coroutines and jobs) summed across off-pool and worker counters.
pub fn spawned_tasks() usize {
    let mut n = unsafe atomic::load_u64(&mut G_SPAWNED_EXT, 1) + unsafe atomic::load_u64(&mut G_SPAWNED_BASE, 1);
    let s = running();
    if s != null {
        for i in 0..unsafe (*s).nw {
            n = n + unsafe atomic::load_u64(&mut (*((*s).deques + i)).spawned, 1);
        }
    }
    return n as usize;
}

/// Returns total completed tasks summed across all worker counters.
pub fn completed_tasks() usize {
    let mut n = unsafe atomic::load_u64(&mut G_DONE_BASE, 1);
    let s = running();
    if s != null {
        for i in 0..unsafe (*s).nw {
            n = n + unsafe atomic::load_u64(&mut (*((*s).deques + i)).done, 1);
        }
    }
    return n as usize;
}

/// Returns process-wide scheduler statistics summed across all workers.
pub fn sched_stats() SchedStats {
    let mut t = SchedStats::zero();
    if !sched_stats_on() {
        return t;
    }
    stats_add(&mut t, &unsafe G_STATS_EXT);
    let s = running();
    if s == null {
        return t;
    }
    for i in 0..unsafe (*s).nw {
        stats_add(&mut t, &unsafe (*((*s).deques + i)).st);
    }
    return t;
}

const STAT_WORDS: usize = sizeof(SchedStats) / sizeof(u64);

fn stats_add(t: &mut SchedStats, w: &SchedStats) {
    let tp = (t as *mut SchedStats) as *mut u64;
    let wp = (w as *const SchedStats) as *const u64;
    for i in 0..STAT_WORDS {
        unsafe tp[i] = unsafe tp[i] + unsafe atomic::load_u64(wp + i, 0);
    }
}

fn stat_bump(p: *mut u64, n: u64) {
    unsafe atomic::store_u64(p, *p + n, 0);
}

fn stats_fold(w: &mut SchedStats) {
    let ext = ((&mut unsafe G_STATS_EXT) as *mut SchedStats) as *mut u64;
    let wp = (w as *mut SchedStats) as *mut u64;
    for i in 0..STAT_WORDS {
        let _ = unsafe atomic::add_u64(ext + i, wp[i], 0);
    }
}

/// Returns a conservative upper bound on currently live tasks (exact when quiescent).
pub fn live_tasks() usize {
    let done = completed_tasks();
    return spawned_tasks() - done;
}

/// Returns total virtual bytes of cached coroutine stacks retained in the pool.
pub fn pool_retained_bytes() usize {
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 1) != 2 {
        return 0;
    }
    let s = unsafe G_SCHED;
    let mut n: i32 = 0;
    let base = unsafe (*s).shards;
    for k in 0..POOL_SHARDS {
        let sl = unsafe atomic::load_i32(&mut (*(base + k)).len, 1);
        if sl > 0 {
            n = n + sl;
        }
    }
    for i in 0..unsafe (*s).nw {
        let k = unsafe atomic::load_i32(&mut (*((*s).deques + i)).blen, 0);
        if k > 0 {
            n = n + k;
        }
    }
    return n as usize * block_bytes();
}

/// Sets the cached task-block byte budget before pool startup (`0` restores the 256 MiB default).
pub fn set_pool_budget(bytes: usize) {
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 1) == 2 {
        return;
    }
    unsafe G_POOL_BUDGET = if bytes == 0 {
        POOL_BUDGET_DEFAULT
    } else {
        bytes
    };
}

/// Returns the active task-block cache byte budget.
pub fn pool_budget() usize {
    return unsafe G_POOL_BUDGET;
}

/// Sets the per-task guard-paged stack size before pool startup (rounded to 64 KiB; `0` = default).
pub fn set_stack_size(bytes: usize) {
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 1) == 2 {
        return;
    }
    if bytes == 0 {
        unsafe G_STACK_SIZE = 0;
        return;
    }
    let unit: usize = 65536;
    unsafe G_STACK_SIZE = (bytes + unit - 1) / unit * unit;
}

/// Returns the active per-task stack size in bytes.
pub fn stack_size() usize {
    if unsafe G_STACK_SIZE != 0 {
        return unsafe G_STACK_SIZE;
    }
    return STACK_SIZE_DEFAULT;
}

/// Sets the worker thread count before pool startup (`0` restores one worker per CPU).
pub fn set_worker_count(n: usize) {
    unsafe G_NWORKERS = n;
}

/// Enables single-threaded deterministic scheduling replay using `seed` (`0` disables replay).
pub fn set_deterministic(seed: u64) {
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 1) == 2 {
        return;
    }
    unsafe G_SEED = seed;
}

/// Returns the active deterministic replay seed, or `0` when normal scheduling is active.
pub fn deterministic_seed() u64 {
    return unsafe G_SEED;
}

fn resolve_seed() u64 {
    unsafe G_SHUFFLE_READY = false;
    if unsafe G_SEED != 0 {
        return unsafe G_SEED;
    }
    let pt = stdlib::get_env("SC_TASK_SEED");
    if pt.is_some() {
        let v = switch pt.unwrap().as_str().parse_u64() {
            Some(x) => x,
            None => 0u64,
        };
        if v != 0 {
            unsafe G_SHUFFLE_READY = true;
        }
        return v;
    }
    let p = stdlib::get_env("SC_SCHED_SEED");
    if p.is_none() {
        return 0;
    }
    return switch p.unwrap().as_str().parse_u64() {
        Some(v) => v,
        None => 0u64,
    };
}

/// Returns the active (or configured) worker thread count.
pub fn worker_count() usize {
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 1) == 2 {
        return unsafe (*G_SCHED).workers.len();
    }
    if unsafe G_NWORKERS > 0 {
        return unsafe G_NWORKERS;
    }
    return platform::ncpu();
}

fn preempt_yield() {
    let co = current();
    if co == null {
        return;
    }
    if unsafe (*co).pmask != 0 {
        return;
    }
    let s = unsafe G_SCHED;
    if s == null {
        return;
    }
    let wi = sc_runtime::sc_rt_widx_get();
    if wi < 0 || wi as usize >= unsafe (*s).nw {
        return;
    }
    let wp = unsafe ((*s).deques + wi as usize);
    if unsafe atomic::load_usize(&mut (*wp).runnext, 0) == 0 && unsafe atomic::load_usize(dq_head(wp), 0) == unsafe atomic::load_usize(
        dq_tail(wp),
        0,
    ) && unsafe (*wp).ylen == 0 && unsafe atomic::load_i32(&mut (*s).inj_len, 0) == 0 {
        return;
    }
    if unsafe G_SEED != 0 {
        let x = det_next();
        if (x >> 33 & 3) == 0 {
            return;
        }
    }
    yield_now();
}

/// Cooperatively yields the current coroutine to the scheduler (or OS thread on threaded Wasm).
pub fn yield_now() {
    let co = current();
    if co == null {
        if direct_wasm_launch() {
            sc_runtime::sc_rt_thread_yield();
        }
        return;
    }
    let t = unsafe park_begin(co);
    unsafe (*co).commit_requeue = 1;
    unsafe sc_runtime::sc_rt_ctx_switch((*co).ctx, (*co).sched_ctx);
    unsafe atomic::store_u32(&mut (*co).park_phase, t | PH_NOT_PARKING, 0);
}

/// Default grace period in nanoseconds (1 s) for cancelled tasks during shutdown.
pub const SHUTDOWN_GRACE_NS: u64 = 1000000000;

/// Policy configuring bounded teardown in [`try_shutdown`].
pub struct ShutdownOptions {
    /// Maximum nanoseconds to wait for cancelled tasks to finish cleanup.
    pub grace_ns: u64,
    /// Whether to print a per-task report for tasks that fail to finish within `grace_ns`.
    pub report_unresponsive: bool,
    /// Whether to abort the process instead of returning when unresponsive tasks remain.
    pub abort_on_unresponsive: bool,
}

/// Outcome of a [`try_shutdown`] attempt.
///
/// When `unresponsive > 0`, the scheduler is not destroyed so unresponsive stacks remain mapped.
pub struct ShutdownResult {
    /// Tasks that completed normally before shutdown finished.
    pub completed: usize,
    /// Tasks that completed via accepted cancellation.
    pub cancelled: usize,
    /// Tasks still alive after the grace period expired.
    pub unresponsive: usize,
}

extend ShutdownOptions {
    /// Returns the default bounded-shutdown options (1 s grace, report enabled, no abort).
    pub const fn defaults() ShutdownOptions {
        return ShutdownOptions { grace_ns: SHUTDOWN_GRACE_NS, report_unresponsive: true, abort_on_unresponsive: false };
    }
}

const fn wk_name(kind: i32) str<'static> {
    if kind == WK_MUTEX {
        return "mutex";
    }
    if kind == WK_CONDVAR {
        return "condvar";
    }
    if kind == WK_CHANNEL_SEND {
        return "channel send";
    }
    if kind == WK_CHANNEL_RECV {
        return "channel recv";
    }
    if kind == WK_SELECT {
        return "select";
    }
    if kind == WK_SLEEP {
        return "sleep";
    }
    if kind == WK_IO {
        return "io";
    }
    if kind == WK_BLOCKING {
        return "blocking call";
    }
    if kind == WK_WAIT_GROUP {
        return "wait group";
    }
    if kind == WK_SEMAPHORE {
        return "semaphore";
    }
    if kind == WK_BARRIER {
        return "barrier";
    }
    if kind == WK_RWLOCK {
        return "rwlock";
    }
    if kind == WK_TASK_JOIN {
        return "task join";
    }
    return "none";
}

fn all_other_idle(s: *mut Scheduler, me: usize) bool {
    let nw = unsafe (*s).nw;
    for i in 0..nw {
        if i == me {
            continue;
        }
        let word = unsafe atomic::load_u64((*s).idle.as_ptr() + i / 64, 4);
        if (word & 1u64 << (i % 64) as u64) == 0 {
            return false;
        }
    }
    return true;
}

// Analyze a snapshot of live `TaskInfo`s for a wait-for cycle (via 3-color DFS over `wait_holder`
// and held-lock ownership) or, when `allow_quiescent` is true, a global quiescent stall where every
// live task is parked on an internal synchronization primitive with no runnable or I/O/timer tasks.
fn find_deadlock_in(tasks: &mut Vector<TaskInfo>, allow_quiescent: bool) Option<String> {
    // 1. Build wait-for graph edges: direct `wait_holder` first, then lock-owner lookup for Mutex/RwLock.
    let n = tasks.len();
    if n == 0 {
        return None;
    }
    tasks.sort_by_key(|t: &TaskInfo| t.id);
    let mut edge = Vector::<i64>::with_capacity(n);
    for _ in 0..n {
        edge.push(-1);
    }
    for i in 0..n {
        let ti = tasks.at(i);
        if ti.phase != PH_PARKED || ti.done {
            continue;
        }
        if ti.wait_holder != 0 {
            for j in 0..n {
                if j != i && tasks.at(j).id == ti.wait_holder {
                    edge.set(i, j as i64);
                    break;
                }
            }
        }
        if edge[i] < 0 && (ti.wait_kind == WK_MUTEX || ti.wait_kind == WK_RWLOCK) && ti.wait_obj != 0 {
            for j in 0..n {
                if j == i {
                    continue;
                }
                let tj = tasks.at(j);
                let hlen = tj.held_len as usize;
                let mut holds = false;
                for k in 0..hlen {
                    if tj.held_locks[k] == ti.wait_obj {
                        holds = true;
                        break;
                    }
                }
                if holds {
                    edge.set(i, j as i64);
                    break;
                }
            }
        }
    }
    // 2. Run 3-color DFS (0=unvisited, 1=on stack, 2=done) to locate and format any wait cycle.
    let mut color = Vector::<u8>::new();
    color.resize_default(n);
    let mut path = Vector::<usize>::new();
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        path.clear();
        let mut cur: i64 = start as i64;
        while cur >= 0 {
            let u = cur as usize;
            if color[u] == 1 {
                let mut cstart: usize = 0;
                while cstart < path.len() && path[cstart] != u {
                    cstart += 1;
                }
                let clen = path.len() - cstart;
                let mut out = format("super-c: deadlock detected (cycle of {} task(s)):\n", clen);
                for k in cstart..path.len() {
                    let a = tasks.at(path[k]);
                    let b = tasks.at(
                        path[if k + 1 < path.len() {
                            k + 1
                        } else {
                            cstart
                        }],
                    );
                    out.format_into(
                        "  task {} waiting on {} (0x{:x}) held by task {}\n",
                        a.id,
                        wk_name(a.wait_kind),
                        a.wait_obj,
                        b.id,
                    );
                }
                return Some(out);
            }
            if color[u] == 2 {
                break;
            }
            color.set(u, 1);
            path.push(u);
            cur = edge[u];
        }
        for k in 0..path.len() {
            color.set(path[k], 2);
        }
    }
    // 3. When no timers are armed (`allow_quiescent`), report a global stall if every task is parked on sync primitives.
    if !allow_quiescent {
        return None;
    }
    for i in 0..n {
        let t = tasks.at(i);
        if t.phase != PH_PARKED || t.done || t.handoff != 0 {
            return None;
        }
        if t.wait_kind == WK_NONE || t.wait_kind == WK_IO || t.wait_kind == WK_BLOCKING || t.wait_kind == WK_SLEEP {
            return None;
        }
    }
    let mut out = format("super-c: deadlock detected ({} task(s) parked, none runnable):\n", n);
    for i in 0..n {
        let t = tasks.at(i);
        if t.wait_kind == WK_CHANNEL_RECV || t.wait_kind == WK_CHANNEL_SEND {
            out.format_into(
                "  task {} waiting on {} (0x{:x}, senders={}, receivers={})\n",
                t.id,
                wk_name(t.wait_kind),
                t.wait_obj,
                t.wait_aux_a,
                t.wait_aux_b,
            );
        } else {
            out.format_into("  task {} waiting on {} (0x{:x})\n", t.id, wk_name(t.wait_kind), t.wait_obj);
        }
    }
    return Some(out);
}

/// Inspects live tasks and returns a formatted deadlock report if a wait cycle or global stall exists.
pub fn deadlock_report() Option<String> {
    let s = running();
    let mut tasks = Vector::<TaskInfo>::new();
    task_snapshot(&mut tasks);
    let no_timers = s == null || unsafe atomic::load_i32(&mut (*s).timer_len, 1) == 0;
    return find_deadlock_in(&mut tasks, no_timers);
}

@noinline
@cold
fn deadlock_check_and_abort(s: *mut Scheduler) {
    if unsafe atomic::load_i32(&mut (*s).timer_len, 1) != 0 {
        return;
    }
    let mut tasks = Vector::<TaskInfo>::new();
    task_snapshot(&mut tasks);
    let ext = unsafe atomic::load_i32(&mut G_EXT_WAITERS, 1) > 0;
    if let Some(msg) = find_deadlock_in(&mut tasks, ext) {
        eprint("{}", &msg);
        stdlib::abort();
    }
}

@noinline
@cold
fn report_unresponsive(tasks: &mut Vector<TaskInfo>) {
    if let Some(msg) = find_deadlock_in(tasks, false) {
        eprint("{}", &msg);
    }
    tasks.sort_by_key(|t: &TaskInfo| t.id);
    eprintln("super-c: {} unresponsive task(s) at shutdown (stacks kept allocated):", tasks.len());
    for i in 0..tasks.len() {
        let t = tasks.at(i);
        let why = if t.cancel == CS_ACCEPTED {
            "cleaning"
        } else if t.masked {
            "wait is not cancellable"
        } else if t.cancel == CS_REQUESTED {
            "cancellation not yet accepted"
        } else {
            "running"
        };
        eprintln(
            "  task {} (slot {} gen {}): waiting on {} ({}); {}; state {} phase {} done {} handoff {}",
            t.id,
            t.key.slot,
            t.key.gen,
            wk_name(t.wait_kind),
            t.wait_obj,
            why,
            t.state,
            t.phase,
            t.done,
            t.handoff,
        );
    }
}

fn destroy_pool(sp: *mut i32)
    panics if true
{
    let s = unsafe G_SCHED;
    unsafe G_SCHED = null;
    timer_lock_acquire(s);
    unsafe atomic::store_i32(&mut (*s).shutting_down, 1, 2);
    timer_lock_release(s);
    for i in 0..unsafe (*s).nw
        invariant s == null || Global::owns(s, sched_bytes(), CO_ALIGN)
    {
        wake_parked(s, i);
    }
    let nw = unsafe (*s).workers.len();
    for i in 0..nw
        invariant s == null || Global::owns(s, sched_bytes(), CO_ALIGN)
    {
        let h = unsafe (*s).workers[i];
        if unsafe sc_runtime::sc_rt_thread_join(h) != 0 {
            panic("scheduler: cannot join a worker thread at shutdown");
        }
    }
    unsafe (*s).workers.free();
    for i in 0..unsafe (*s).nw
        invariant s == null || Global::owns(s, sched_bytes(), CO_ALIGN)
    {
        let w = unsafe ((*s).deques + i);
        let _ = unsafe atomic::add_u64(&mut G_SPAWNED_BASE, atomic::load_u64(&mut (*w).spawned, 1), 0);
        let _ = unsafe atomic::add_u64(&mut G_DONE_BASE, atomic::load_u64(&mut (*w).done, 1), 0);
        let _ = unsafe atomic::add_u64(&mut G_CANCELLED_BASE, atomic::load_u64(&mut (*w).cancelled, 1), 0);
        if sched_stats_on() {
            stats_fold(&mut unsafe (*w).st);
        }
    }
    pool_drain(s);
    reg_free();
    for i in 0..unsafe (*s).nw
        invariant s == null || Global::owns(s, sched_bytes(), CO_ALIGN)
    {
        unsafe (*((*s).deques + i)).buf.free();
    }
    release_arrays(s);
    sched_free(s);
    unsafe atomic::store_i32(sp, 0, 2);
    unsafe atomic::store_i32(&mut G_CLOSED, 0, 2);
    unsafe atomic::store_i32(&mut G_SHUTDOWN_TRIED, 0, 2);
}

/// Returns whether a shutdown attempt is already recorded for the current runtime generation.
pub fn shutdown_attempted() bool {
    return unsafe atomic::load_i32(&mut G_SHUTDOWN_TRIED, 1) != 0;
}

/// Cancels remaining tasks, waits up to `opts.grace_ns`, and tears down the scheduler if quiescent.
pub fn try_shutdown(opts: ShutdownOptions) ShutdownResult {
    let mut res = ShutdownResult { completed: 0, cancelled: 0, unresponsive: 0 };
    let sp = (&mut unsafe G_STATE) as *mut i32;
    if unsafe atomic::load_i32(sp, 1) != 2 {
        return res;
    }
    if current() != null {
        panic("try_shutdown must be called from outside the pool");
    }
    unsafe atomic::store_i32(&mut G_CLOSED, 1, 4);
    unsafe atomic::store_i32(&mut G_SHUTDOWN_TRIED, 1, 4);
    let base_cancelled = cancelled_tasks();
    let mut snap = Vector::<TaskInfo>::new();
    task_snapshot(&mut snap);
    for i in 0..snap.len() {
        let key = snap.at(i).key;
        let _ = request_cancel_wake(key, CR_SHUTDOWN, WR_SHUTDOWN);
    }
    let deadline = deadline_after(opts.grace_ns);
    while live_tasks() > 0 && platform::now_ns() < deadline {
        sleep_ns(200000);
    }
    res.cancelled = cancelled_tasks() - base_cancelled;
    let left = live_tasks();
    if snap.len() >= left + res.cancelled {
        res.completed = snap.len() - left - res.cancelled;
    }
    if left == 0 {
        destroy_pool(sp);
        return res;
    }
    res.unresponsive = left;
    if opts.report_unresponsive {
        let mut stuck = Vector::<TaskInfo>::new();
        task_snapshot(&mut stuck);
        report_unresponsive(&mut stuck);
    }
    if opts.abort_on_unresponsive {
        stdlib::abort();
    }
    return res;
}

/// Tears down the coroutine scheduler with default grace period, aborting if tasks stay unresponsive.
pub fn shutdown() {
    let mut opts = ShutdownOptions::defaults();
    opts.abort_on_unresponsive = true;
    let _ = try_shutdown(opts);
}

/// Tears down the coroutine scheduler at process exit unless shutdown was already attempted.
@export("__sc_parallel_runtime_auto_shutdown")
pub fn auto_shutdown() {
    if shutdown_attempted() {
        return;
    }
    shutdown();
}
