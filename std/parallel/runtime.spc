// The M:N coroutine scheduler: a lazily-started, fixed pool of OS worker threads that run detached tasks
// submitted with `launch`. Import with `import std::parallel::runtime;`.
//
// Each `launch(f)` is a stackful coroutine: an owning `Send` closure on its own guard-paged stack. A worker
// switches into it; a coroutine that blocks on a task-aware primitive parks (saves its context and hands the
// worker back) instead of blocking the OS thread. `park_current`, `wake` and `current` are the primitives
// task-aware waits build on. A coroutine and its worker are the same OS thread, so a coroutine's own fields
// need no atomics; only the run queue and the primitives' wait queues are locked. The pool starts on the
// first `launch`; `shutdown()` tears it down. Call it once, from the main thread, after all work is awaited.

import atomic;
import stdlib;
import string as cstring;
import sc_runtime;
import std::parallel::platform as platform;
import std::mem::cache as mem_cache;
import std::mem::ptr;
import std::platform::numa as pnuma;
import std::platform::vm as vm;

// Leak-tracker backtrace suppression (std/rt/base.spc): a coroutine stack has no clean base frame, so the tracker
// must not unwind it. Brackets each coroutine run slice; a no-op when leak checking is off.
extern "C" {
    fn sc_lk_bt_pause() void;
    fn sc_lk_bt_resume() void;
    // Preemption safepoint hook (std/rt/base.spc): codegen emits a `__sc_spc` countdown at every loop backedge of a
    // program that uses `launch`, and each 2048th backedge of a function calls this hook.
    fn __sc_set_preempt_hook(f: fn() void) void;
    // Combined-safepoint cancellation hook (std/rt/base.spc): the cold half of a compiled combined
    // safepoint calls it; 1 means an unmasked request was accepted and the ladder must run.
    fn __sc_set_cancel_hook(f: fn() i32) void;
    // Task attribution (std/rt/base.spc): a panic inside a coroutine names the task it happened in.
    fn __sc_set_task_id(id: u64) void;
}

// Per-coroutine stack. RESERVED, not consumed: the pages behind it are faulted in as the task uses them, so
// a shallow task costs a handful of pages however large this is (measured: ~16 KiB per parked task at the
// 256 KiB default). Raising it buys depth, not memory; see `set_stack_size`. 0 until the pool starts means
// the default.
const STACK_SIZE_DEFAULT: usize = 262144;
static mut G_STACK_SIZE: usize = 0;
// The idle task-block cache, as a BYTE budget over every retained stack mapping (guard page included), the
// shared pool and the per-worker stashes together: see the task-block pool and `set_pool_budget`.
const POOL_BUDGET_DEFAULT: usize = 268435456;
static mut G_POOL_BUDGET: usize = 268435456;
/// Bytes of closure a task record carries inline (`spawn_coroutine_env`); a larger or over-aligned closure
/// is boxed. Measured on the benchmark corpus: a `launch` body captures two or three handles, 16 to 40
/// bytes. `pub` for the task group's children, which move in the same way.
pub const ENV_INLINE: usize = 48;

// --- cancellation semantics ----------------------------------------------------------------------------
// Cancellation is COOPERATIVE: it takes effect only at a cancellation point (a cancellable task-aware
// wait, a task-aware sleep, an explicit `cancel_point()`, or a compiler safepoint with a valid cleanup
// edge). It is not failure recovery: a request is idempotent, the first reason is retained, cleanup runs
// once, and the cancelled computation never resumes past its cleanup. Normal completion wins if it
// publishes completion before the cancellation is accepted; an accepted cancellation wins once the task
// reaches its root cancellation exit. After acceptance, further cancellation is MASKED: cleanup may use
// any runtime wait, and those waits park non-cancellably.
//
// A coroutine is NEVER freed while it is running user code, inside the park hand-off window, linked to a
// wait queue, timer, reactor or blocking result, inside an unreturned foreign call, or inside cleanup.
// A task that cannot accept cancellation is reported as unresponsive and its block stays allocated.

/// Wake reasons: the low `WR_BITS` bits of `park_state`. Exactly one waker moves them from `WR_NONE` with
/// one compare-and-swap per park generation: notify, timeout, I/O readiness, blocking completion and
/// cancellation all race through the same single-winner claim.
pub const WR_NONE: u32 = 0;
pub const WR_NOTIFY: u32 = 1;
pub const WR_TIMEOUT: u32 = 2;
pub const WR_CANCEL: u32 = 3;
pub const WR_SHUTDOWN: u32 = 4;
pub const WR_IO: u32 = 5;
pub const WR_BLOCKING: u32 = 6;
const WR_BITS: u32 = 3;
const WR_MASK: u32 = 7;
static_assert(WR_BLOCKING <= WR_MASK, "every wake reason must fit the park_state claim bits");
static_assert(WR_NONE == 0, "an open park must read as unclaimed");

// Park phases: the low `WR_BITS` bits of `park_phase`; the high bits carry the park token, so a late
// phase write for an already-finished park cannot corrupt the next one (every worker-side transition is a
// token-tagged compare-and-swap).
pub const PH_NOT_PARKING: u32 = 0;
pub const PH_PREPARING: u32 = 1;
pub const PH_SWITCHING: u32 = 2;
pub const PH_PARKED: u32 = 3;
pub const PH_RESUMING: u32 = 4;
static_assert(PH_RESUMING <= WR_MASK, "every park phase must fit the park_phase tag bits");

/// Task lifecycle states, for the registry and diagnostics. Parking detail lives in `park_phase`; a task
/// whose state is `TS_RUNNING` with a parked phase is parked, and one that parks while `TS_CLEANING` is
/// the `CleaningBlocked` diagnostic case.
pub const TS_RUNNABLE: i32 = 0;
pub const TS_RUNNING: i32 = 1;
pub const TS_CLEANING: i32 = 2;
pub const TS_COMPLETED: i32 = 3;

/// Cancellation request states.
pub const CS_NONE: i32 = 0;
pub const CS_REQUESTED: i32 = 1;
pub const CS_ACCEPTED: i32 = 2;
pub const CS_FINISHED: i32 = 3;

/// Cancellation reasons; the first request's reason is retained.
pub const CR_NONE: u32 = 0;
pub const CR_USER: u32 = 1;
pub const CR_SHUTDOWN: u32 = 2;
pub const CR_POLICY: u32 = 3;

/// Wait kinds, for diagnostics: what a parked task is waiting on.
pub const WK_NONE: i32 = 0;
pub const WK_MUTEX: i32 = 1;
pub const WK_CONDVAR: i32 = 2;
pub const WK_CHANNEL_SEND: i32 = 3;
pub const WK_CHANNEL_RECV: i32 = 4;
pub const WK_SELECT: i32 = 5;
pub const WK_SLEEP: i32 = 6;
pub const WK_IO: i32 = 7;
pub const WK_BLOCKING: i32 = 8;
pub const WK_WAIT_GROUP: i32 = 9;
pub const WK_SEMAPHORE: i32 = 10;
pub const WK_BARRIER: i32 = 11;
pub const WK_RWLOCK: i32 = 12;
pub const WK_TASK_JOIN: i32 = 13;

/// Maximum simultaneously held locks tracked per task for deadlock cycle detection.
pub const HELD_LOCKS_MAX: usize = 16;

// A job or a plain thread holds no registry slot.
const SLOT_NONE: u32 = 4294967295;

/// What a run queue holds. Every schedulable thing begins with one: a run-to-completion JOB (`kind` is
/// `RK_JOB`) is nothing but this header, called by a worker on its own stack with no
/// stack allocation, no context switch and no ability to park; a stackful coroutine is a `Coroutine`,
/// whose first field this is, so one pointer names both. Jobs are what the data-parallel API chunks work
/// into: a million-iteration loop costs a handful of these rather than a million stacks.
///
/// `next` is the intrusive run-queue link; a primitive's wait queue holds a separate per-wait node instead
/// (see `park_begin`). `pub` for linkage: the data-parallel module lays its chunk jobs out around it.
@no_const
pub struct Runnable {
    pub next: *mut Runnable,
    pub entry: fn(*mut void) void, // per-F closure trampoline (job_entry::<F>), or a chunk trampoline
    pub env: *mut void, // the closure: boxed, inline in the record, or a caller-owned chunk descriptor
    pub id: u64, // 1-based, unique for the process: what a panic and any diagnostic name it by
    pub kind: u32, // RK_*
    pub pad: u32,
}

/// `Runnable.kind`: a coroutine (the header opens a `Coroutine`).
pub const RK_COROUTINE: u32 = 0;
/// A job: a caller-owned record the worker touches nothing of once `entry` has returned, because the
/// caller may release it the moment the job reports completion from inside `entry`.
pub const RK_JOB: u32 = 1;

/// A stackful coroutine: the runnable header, then the stack, context, timer and cancellation state only
/// a coroutine has. `theap` is its place in the timer heap. `pub` only so task-aware primitives can hold
/// `*mut Coroutine` and wake one: not a user-facing type.
///
/// The context and a small closure live INSIDE the record (`ctx_mem`, `env_mem`): a spawn that reuses a
/// pooled block then allocates nothing at all, and a cold one allocates the record and maps the stack.
/// Where the platform's context does not fit (ucontext, fibers) `ctx` points at a heap block instead.
@no_const
pub struct Coroutine {
    @ordered
    pub run: Runnable, // first, so a `*mut Coroutine` is a `*mut Runnable`
    pub ctx: *mut void, // sc_rt saved context: `&ctx_mem`, or a heap block on the fallback platforms
    pub stack: *mut void, // guard-paged stack, usable low end
    pub stack_size: usize, // its usable size: every reuse and release goes by this, never by the default
    pub done: i32, // atomic: set by the coroutine when its body returns, read by the shutdown report
    pub trimmed: i32, // idle in the pool with its pages given back: the next run faults them in again
    pub sched_ctx: *mut void, // the running worker's scheduler context (set on switch-in)
    pub commit_fn: fn(*mut void) void, // park hand-off: called once the context is saved
    pub commit_arg: *mut void, // its argument (the lock to release, if any)
    pub commit_requeue: i32, // yield hand-off: re-enqueue this coroutine as runnable
    pub inited: i32, // context set up (lazily, on the first worker to run it)
    pub park_state: u32, // (park generation << 1) | claimed: see park_begin
    pub theap: i32, // index of this task's entry in the scheduler's timer heap, or TH_NONE when unarmed
    pub deadline: u64, // monotonic wake time (ns) while armed
    pub tm_token: u32, // the token of the CURRENT park (every park stores it, timed or not)
    pub slot: u32, // registry slot, fixed for the block's life (SLOT_NONE for a job)
    pub tstate: i32, // atomic TS_* lifecycle state
    pub cancel: i32, // atomic CS_* cancellation state
    pub cancel_reason: u32, // atomic CR_*: the first request's reason, set once
    pub cancel_wake: u32, // atomic: the WakeReason the first request claims with (WR_CANCEL or WR_SHUTDOWN)
    pub park_phase: u32, // atomic: park token | PH_*; see park_begin and worker_main
    pub park_cancellable: i32, // atomic: may the CURRENT park be claimed with a cancel wake?
    pub cmask: i32, // cancellation-mask depth; only the task's own thread touches it
    pub pmask: i32, // preemption-mask depth (`preempt_mask_enter`); only the task's own thread touches it
    pub wait_kind: i32, // atomic WK_* while parked, for diagnostics
    pub wait_obj: usize, // atomic: address identifying the wait object, for diagnostics
    pub scope_deadline: u64, // task-scoped `within` monotonic deadline in ns (0 = none); inherited by children
    pub handoff: i32, // atomic COUNT of park hand-off tails still running on this block; see worker_main
    pub unwound: i32, // the last checked call edge-returned: its value is poison; see cancel_probe
    pub ctx_mem: Array<u64, 2>, // the inline context (`sc_rt_ctx_inline_size` bytes, zeroed before use)
    pub env_mem: Array<u64, 6>, // the inline closure (`ENV_INLINE` bytes, 8-aligned)
    pub memb: Membership, // cancellation-source memberships, unlinked at completion: see `Membership`
    pub stk: *mut void, // the task's std::alloc::stack region, or null: current while it runs, released at completion
    // Cold deadlock-diagnostic tail: placed after all hot fields so normal spawns/switches/parks never dirty
    // these cache lines when `SC_DEADLOCK_DETECT` is off.
    pub wait_holder: u64, // atomic: task ID known to own/unblock the wait target (0 if unknown)
    pub wait_aux_a: u64, // atomic: diagnostic count (e.g. active channel senders)
    pub wait_aux_b: u64, // atomic: diagnostic count (e.g. active channel receivers)
    pub held_len: u32, // atomic: number of valid entries in `held_locks`
    pub held_locks: Array<usize, 16>, // lock addresses currently held by this task (written only by owner)
}

/// The task's cancellation-source memberships. The runtime knows nothing of sources: it keeps the list
/// head and one inline record's storage, and at completion, before the block can be recycled, hands the
/// list to the hook the first registration installed. Only the task itself touches `head`, `hook` and the
/// inline storage (registration runs on the task; the hook runs on its worker after the body returned).
pub struct Membership {
    pub head: *mut void, // the owner's first record, or null: nothing to unlink
    pub hook: fn(*mut Membership) void, // installed by the owner with its first record
    pub inline_mem: Array<u64, 6>, // the first record's storage: a membership costs no allocation
}

// The inline closure storage is what `submit` sizes against, and the inline context must fit its slot.
static_assert(sizeof(Array<u64, 6>) == ENV_INLINE, "env_mem must hold ENV_INLINE bytes");

/// A generation-checked handle to one task registry slot. A stale key (its task finished and the slot was
/// reused) can neither cancel nor observe the new occupant.
pub struct TaskKey {
    pub slot: u32,
    pub gen: u32,
}

/// One diagnostic snapshot row: the stable identity and current lifecycle of a live task.
pub struct TaskInfo {
    pub key: TaskKey,
    pub id: u64,
    pub state: i32, // TS_*
    pub phase: u32, // PH_*
    pub cancel: i32, // CS_*
    pub cancel_reason: u32, // CR_*
    pub wait_kind: i32, // WK_*
    pub wait_obj: usize,
    pub wait_holder: u64,
    pub wait_aux_a: u64,
    pub wait_aux_b: u64,
    pub held_locks: Array<usize, 16>,
    pub held_len: u32,
    pub masked: bool, // parked non-cancellably, or running with the cancel mask held
    pub done: bool, // the body has returned: the task is in, or waiting for, its completion
    pub handoff: i32, // park hand-off tails still running on the block: what a completion waits for
}

// One registry slot. `state` packs a 48-bit generation (bits 16..63), a writer-in-progress bit (bit 15),
// and an active reader count (bits 0..14). Recycled spawns advance the generation and fence against stale
// `request_cancel`/diagnostic readers with a single atomic fetch-add + release store (no spinlock).
const SLOT_READER_MASK: u64 = 0x7FFFu64;
const SLOT_WRITING: u64 = 0x8000u64;
const SLOT_GEN_STEP: u64 = 0x10000u64;

@no_const
struct TaskSlot
    invariant self.co == null || Global::owns(self.co, co_bytes(), CO_ALIGN)
{
    co: *mut Coroutine,
    pub state: u64, // atomic: (gen << 16) | WRITING | readers
    pub next_free: i64, // retired-slot freelist link; -1 = none
}

// The task registry: segment-allocated slots, so growth never moves a slot and a scan never chases a
// resize. The segment directory is allocated once; segments appear as concurrent task capacity grows.
const REG_SEG_SIZE: usize = 256;
const REG_MAX_SEGS: usize = 4096;
static_assert(REG_SEG_SIZE * REG_MAX_SEGS >= 1000000, "the registry must hold a large fan-out");

@no_const
struct Registry {
    pub segs: Vector<Vector<TaskSlot>>, // REG_MAX_SEGS segments reserved with the registry: neither moves
    pub len: usize, // slots handed out so far (monotonic bump; retired slots recycle via free_head)
    pub max: usize, // slots handed out at most (`reg_limit`)
    pub free_head: i64,
    pub spin: i32, // guards slot allocation, retirement, and scans
}

// The registry's holder: written by `reg_init` before the pool is published and by `reg_free` after the
// workers stopped; every spawn and task reads it after acquiring the started state.
static mut G_REG: *mut Registry = null
    invariant G_REG == null || Global::owns(G_REG, sizeof(Registry), alignof(Registry));
// Its address for a reader not ordered after the pool's start (`reg_load`): atomic.
static mut G_REG_PUB: usize = 0;

const DEQUE_CAP: usize = 256; // power of two; an overflowing push spills to the injection queue
const INJ_CAP: usize = 16384; // power of two: lock-free Vyukov MPMC injection ring (256 KiB)
const INJ_MASK: usize = INJ_CAP - 1;

// Bijective 14-bit cache-line-strided index permutation: consecutive sequence numbers jump by
// 8 `InjSlot`s (128 bytes), eliminating Vyukov MPMC false sharing with zero extra memory.
@inline
const fn inj_slot_idx(pos: usize) usize {
    let raw = pos & INJ_MASK;
    return raw << 3 & INJ_MASK | raw >> 11;
}
const POOL_SHARDS: usize = 8; // power of two: cache-line-padded free-pool shards
const POOL_SHARD_MASK: usize = POOL_SHARDS - 1;
const BATCH_MAX: usize = 16; // injected tasks moved to a deque per lock: see `take_injection`
const STEAL_MAX: usize = 32; // most tasks taken in one steal: see `dq_steal`
const CLAIM_RETRY: i32 = 4; // head-claim attempts per take before the caller looks elsewhere: see `dq_pop`
const Y_MAX: i32 = 32; // yields a worker keeps to itself before spilling: see `yq_push`
// The recycled task blocks the pool keeps are bounded by `G_POOL_BUDGET` (bytes of mappings, stashes
// included): it has to cover the number of tasks a program runs concurrently, or every spawn past it pays a
// fresh stack mmap plus a guard mprotect and a munmap on the way out; at 256 blocks a 1000-task fan-out
// re-allocated three quarters of its stacks on every iteration and the profile went allocation-bound. The
// default budget holds about a thousand 256 KiB blocks, whose pages an idle pool gives back.
const STASH_MAX: i32 = 16; // most blocks a worker keeps to itself and moves per lock: see `stash_cap`
const SPIN_MAX: i32 = 2048; // the spinner's look-again budget before it parks: see `dequeue_runnable`
// A non-spinner's budget. Spinning costs a core and saves a wake-up syscall, so this is a real trade: at 64
// a cheap-task fan-out spent most of its time waking threads, and at 4096 the spinners stole cores from
// tasks that had actual work to do. 512 measured best across both shapes.
const SPIN_IDLE: i32 = 512;
// A worker that just woke from kernel park and found no work while another worker is already spinning
// only waits briefly (still long enough for RN_STEAL_SPINS to steal a stranded `runnext` task).
const SPIN_WOKE_IDLE: i32 = 32;
// Consecutive spin probes a victim's `runnext` must remain unpopped (same `tick`) before a thief steals it:
// keeps hot ping-pong/mutex handoffs in L1 on the waking core while stealing stranded tasks within ~500 ns.
const RN_STEAL_SPINS: i32 = 16;
// The spinner's budget adapts between these: it doubles while spinning keeps finding work and halves
// every time a spin ends in a park, so an empty pool burns little and a bursty one keeps a spinner awake.
const SPIN_MIN: i32 = 64;
const YQ_EVERY: u32 = 16; // dequeues between forced looks at the yield queue: see `find_work`
const INJ_EVERY: u32 = 61; // dequeues between forced looks at the injection queue
const ID_BLOCK: u64 = 64; // task ids a worker takes from the global counter at a time
// A spinning worker sweeps every other worker's ring on one spin iteration in this many; the others look
// at the shared queue's count alone. Profiled on an external burst, the sweep on every iteration was 279
// ring probes per task for 0.2% successful steals, but throttling it to one in four was measured to cost
// 45% on that same lane and to cut parallel pickup of dispatched chunks by four: the probes are cheap
// shared-line reads while nothing changes, and the delay they save is what a fan-out needs. Kept at 1.
const PROBE_EVERY: i32 = 1;
// Scheduler statistics are compiled in only when this is true: every counter sits behind
// `sched_stats_on()`, a constant the emitter folds, so an ordinary build carries no counter code at all.
// Flip it, rebuild, and read `sched_stats()`.
const RT_STATS: bool = false;
// Scheduling hooks for race hunts: compiled in only when true. An armed hook delays the worker at one
// named point (see `sched_hook_arm`), which turns a nanosecond race window into a reproducible one.
const RT_HOOKS: bool = false;
const LINE: usize = mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE; // cache line, and so the stride between two workers: see `Worker`

// Gated on the instruction set, not asserted everywhere: `pad` is sized for 8-byte pointers, and on wasm32
// the fields add up to less than a line. Nothing is lost there: wasm runs one thread, so no second worker
// exists to share the line with, and the padding it does carry is only wasted bytes rather than a bug.
@arch(x86_64 | aarch64)
static_assert(sizeof(Worker) % LINE == 0, "Worker must be whole cache lines: adjust its padding");

/// Whether scheduler statistics are compiled in. A constant: the emitter folds every `if sched_stats_on()`
/// away when it is false, so the counters cost nothing then.
pub const fn sched_stats_on() bool {
    return RT_STATS;
}

/// Scheduler counters, summed over the workers by `sched_stats`. All zero unless `sched_stats_on()`.
pub struct SchedStats {
    pub pushes: u64, // tasks appended to a worker's own ring
    pub spills: u64, // pushes that found the ring full and went to the injection queue
    pub pops: u64, // tasks taken from a worker's own ring
    pub occupancy: u64, // sum of the ring's occupancy at each pop: divide by `pops` for the mean
    pub steal_searches: u64, // `steal_any` calls
    pub steal_probes: u64, // victims looked at
    pub steals: u64, // probes that took something
    pub inj_locks: u64, // injection-queue lock acquisitions by takers
    pub inj_takes: u64, // tasks taken from the injection queue (the first of each batch)
    pub yields: u64, // tasks put on a private yield queue
    pub yield_spills: u64, // yields that overflowed it into the injection queue
    pub wakes: u64, // parked workers woken (signals sent)
    pub parks: u64, // times a worker went to sleep
    pub spin_iters: u64, // spin iterations while searching for work
    pub search_cycles: u64, // cycles spent between finishing one task and finding the next
    pub stash_hits: u64, // task blocks taken from the worker's own stash (no lock)
    pub pool_locks: u64, // task-block pool lock acquisitions (refills, overflows, trims)
    pub block_allocs: u64, // fresh task blocks mapped (stash and pool both empty)
}

extend SchedStats {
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

/// Whether the race-hunt scheduling hooks are compiled in. A constant the emitter folds.
pub const fn sched_hooks_on() bool {
    return RT_HOOKS;
}

/// Hook point: a thief has read its batch of ring slots and is about to claim them with the head CAS.
/// The lock's points (`sync::HOOK_*`) share this space and follow it.
pub const HOOK_STEAL_READ: i32 = 1;
static mut G_HOOK_POINT: i32 = 0; // atomic: the armed point, or 0
static mut G_HOOK_NS: u64 = 0; // atomic: how long to delay there

/// Arm a scheduling hook: whoever reaches `point` first spins for `ns`. Only with `sched_hooks_on()`; a
/// no-op otherwise.
pub fn sched_hook_arm(point: i32, ns: u64) {
    unsafe atomic::store_u64(&mut unsafe G_HOOK_NS, ns, 0);
    unsafe atomic::store_i32(&mut unsafe G_HOOK_POINT, point, 2);
}

/// Delay here if `point` is the armed hook. Callers gate it behind `sched_hooks_on()` so an ordinary build
/// carries no call.
pub fn hook_delay(point: i32) {
    if unsafe atomic::load_i32(&mut unsafe G_HOOK_POINT, 1) != point {
        return;
    }
    let until = platform::now_ns() + unsafe atomic::load_u64(&mut unsafe G_HOOK_NS, 0);
    while platform::now_ns() < until {
        sc_runtime::sc_rt_cpu_relax();
    }
}

// Events raised off the pool (a submitter's inject or wake from a plain thread): counted here.
static mut G_STATS_EXT: SchedStats = SchedStats::zero();

/// One worker's run queue: a fixed ring the owner appends to at `tail`, and that the owner and thieves alike
/// take from at `head` with a CAS (FIFO for everyone: see the run-queue section for why that beats the
/// Chase-Lev owner-side pop here). Fixed capacity, which is what keeps it simple: a push that would
/// overflow spills into the shared injection queue instead of growing the buffer under the thieves' feet.
/// `@ordered`: the fields sit on the cache lines the comments below give.
@no_const
@ordered
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
pub struct Worker {
    // The first line holds the ring and the owner's queue state together. Splitting `head` and `tail` onto
    // a line of their own was measured and was 12% WORSE on spawn_to_completion: a push then touches two
    // lines, and the thieves' reads of `tail` cost the owner nothing extra while it stays clean of the
    // per-task counters, which is why those sit on the lines after.
    pub buf: Vector<*mut Runnable>, // storage of DEQUE_CAP slots, indexed modulo the capacity
    pub head: usize, // atomic: next slot to run; CAS'd by the owner and by thieves alike
    pub tail: usize, // atomic: one past the last slot pushed (only the owner writes it)
    pub rng: u64, // xorshift state for victim selection
    pub tick: u32, // dequeue counter: every so often the injection queue is polled first (fairness)
    pub idx: usize, // this worker's index, so a thread can be started from its slot alone
    pub sched: *mut Scheduler,
    pub bhead: *mut Coroutine, // this worker's private stash of recycled task blocks
    pub blen: i32, // how many (atomic stores, so an accounting read from off the worker is defined);
    // beyond the scheduler's `stash_max` the stash is handed to the shared pool in one go
    // Padded to whole cache lines. Workers live in one array, so without it two of them share a line:
    // every push moves `tail` and every steal moves `head`, and a store to either invalidates the
    // neighbour's copy of both. Worth ~25% on a yield-heavy fan-out across fourteen workers, which is the
    // shape that moves these two fields hardest. 128 bytes because that is the line on Apple silicon; on a
    // 64-byte machine it is two lines per worker.
    pub yhead: *mut Runnable, // yielded here, oldest first: taken only once the ring is empty
    pub ytail: *mut Runnable,
    pub ylen: i32, // beyond Y_MAX a yield spills to the injection queue: see `yq_push`
    pub runnext: usize, // atomic: LIFO next-to-run *mut Runnable addr (owner hot path; stealable when ring empty)
    pub pad: u64, // the end of the first line
    // Completion and spawn accounting, per worker so a task's end never touches a shared line, and on
    // the second line so it never dirties the ring's line either: the owner adds (atomic stores, so the
    // sums are defined), readers sum. The sums are exact once the pool is quiescent, which is when
    // shutdown and the leak gate read them.
    pub done: u64, // atomic: tasks completed on this worker
    pub cancelled: u64, // atomic: completions that were accepted cancellations
    pub spawned: u64, // atomic: tasks created on this worker
    pub id_next: u64, // the next task id from this worker's block, valid below `id_end`
    pub id_end: u64,
    pub st: SchedStats, // compiled-in statistics, or an unused zero block
}

/// Where one worker sleeps: a single 5-state futex word padded to a full 128-byte cache line:
///   0 = ARMED (in idle_mask, about to enter kernel wait)
///   1 = NOTIFIED (plain wake)
///   2 = PARKED (sleeping in kernel futex wait)
///   3 = WAKING (woken by `signal_work` with `s.spinning == SPIN_WAKING`)
///   4 = AWAKE (running outside the park sequence)
const PK_ARMED: i32 = 0;
const PK_NOTIFIED: i32 = 1;
const PK_PARKED: i32 = 2;
const PK_WAKING: i32 = 3;
const PK_AWAKE: i32 = 4;

// `Scheduler.spinning` states:
//   0 = no spinner and no wake in flight
//   1 = an awake worker is actively spinning and polling the injection queue
//   2 = `signal_work` has a wake in flight (prevents thundering-herd wakes on bursts, while any awake
//       worker entering `dequeue_runnable` may immediately upgrade 2 -> 1 without waiting for the kernel)
const SPIN_NONE: i32 = 0;
const SPIN_ACTIVE: i32 = 1;
const SPIN_WAKING: i32 = 2;

@no_const
@ordered
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
pub struct Parker {
    pub state: i32, // atomic: PK_*
}

/// One armed timed park. The deadline, the task and the park token it was armed for travel together: an
/// entry can only ever wake the park it was made for (`claim` with this token), never a newer park of the
/// same task or a recycled block. `seq` orders equal deadlines by arm order, so replay is deterministic
/// and independent of addresses or OS timing.
@no_const
pub struct TimerEntry {
    pub deadline: u64,
    pub seq: u64,
    pub co: *mut Coroutine,
    pub token: u32,
    pub pad: u32,
}

const TH_NONE: i32 = -1; // `Coroutine.theap`: not armed
const TIMER_INIT_CAP: usize = 64; // first heap storage: two pages of entries
const TIMER_MAX: usize = REG_SEG_SIZE * REG_MAX_SEGS; // one armed timer per registrable task at most
const PROMOTE_BATCH: i32 = 1024; // due timers made runnable per lock hold (about 50 us): see `promote_expired`
// A task record sits on its own cache lines: the fields a waker writes (park state, cancel state,
// hand-off) and the fields the owner rewrites on every switch (context, closure) must never share a line
// with a NEIGHBOURING record, which back-to-back allocations of a record-sized block would give them
// (measured: +5% to +40% on spawn_to_completion depending on where the boundary fell). The block is
// line-aligned and a whole number of lines.
const CO_ALIGN: usize = 128; // the largest line any supported core has (Apple M-series L2)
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

// The scheduler record too: its hot atomics (injection lock and count, spinning flag, pool count, timer
// count) fall on fixed lines only when the record's own address is line-aligned; a malloc-placed record
// moved them across line boundaries from build to build, with a 40% swing on the spawn lane.
const fn sched_bytes() usize {
    return (sizeof(Scheduler) + CO_ALIGN - 1) / CO_ALIGN * CO_ALIGN;
}

fn sched_alloc() *mut Scheduler
    ensures |r| Global::owns(r, sched_bytes(), CO_ALIGN)
{
    let mut g = Global {};
    return (unsafe g.alloc(sched_bytes(), CO_ALIGN)) as *mut Scheduler;
}

// Free the record; nothing for null.
fn sched_free(s: *mut Scheduler)
    requires s == null || Global::owns(s, sched_bytes(), CO_ALIGN)
{
    if s != null {
        let mut g = Global {};
        unsafe g.dealloc(s, sched_bytes(), CO_ALIGN);
    }
}

// An array of `n` values of `T` from `Global`, its storage only: null and 0 when empty. Pointer and count,
// as a raw array's fields are, so a record keeps its layout; freed by `free`.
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

    // Storage for `n` values, uninitialized.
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

/// One slot in the lock-free Vyukov MPMC injection ring.
@no_const
@ordered
pub struct InjSlot {
    pub seq: usize, // atomic: turn counter (even: writable at pos, odd/pos+1: readable at pos)
    pub val: *mut Runnable,
}

/// One shard of the shared task-block recycling pool, cache-line-aligned so workers
/// flushing/refilling different shards never false-share or serialize on one global spinlock.
@no_const
@ordered
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
pub struct PoolShard {
    pub free_head: *mut Coroutine,
    pub cold_head: *mut Coroutine,
    pub len: i32, // atomic: warm + cold blocks held in this shard
    pub cap: i32, // max blocks this shard holds (sum across shards == Scheduler.free_cap)
    pub spin: i32, // shard spinlock
}

/// The shared pool. `@ordered` separates hot mutable groups onto distinct 128-byte cache lines so writes to
/// the injection producer tail, injection consumer head, spinning state, block pool shards, and timers
/// never false-share with read-only pointers or with each other.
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
    // Line 0: read-only hot pointers and capacities (written once at init, never dirtied).
    deques: *mut Worker, // one per worker thread, line-aligned
    nw: usize,
    parkers: *mut Parker, // one per worker: futex sleep word, line-aligned
    inj_ring: *mut InjSlot, // lock-free Vyukov MPMC ring of INJ_CAP slots
    shards: *mut PoolShard, // POOL_SHARDS cache-line-padded free-pool shards
    pub idle_ptr: *mut u64, // cached `idle.as_mut_ptr()` so `claim_idle` avoids Vector indirection
    pub idle_words: usize, // (nw + 63) / 64
    pub free_cap: i32, // most blocks the shared pool shards hold in total
    pub stash_max: i32, // most blocks one worker's stash holds (0: no stash)
    pub idle: Vector<u64>, // atomic bitmask backing storage, one bit per worker
    pub workers: Vector<*mut void>,
    pub pad_ro: Array<u64, 2>, // pad to 128 bytes
    // Line 1: lock-free injection ring producer tail (written by submitters only).
    pub inj_tail: usize, // atomic: next enqueue position in inj_ring
    pub pad_injt: Array<u64, 15>, // pad to 128 bytes
    // Line 2: lock-free injection ring consumer head and total length.
    pub inj_head: usize, // atomic: next dequeue position in inj_ring
    pub inj_len: i32, // atomic: total queued across inj_ring + overflow list (always >= 0)
    pub ovf_len: i32, // atomic: tasks currently on the overflow list (0 unless ring filled)
    pub pad_injh: Array<u64, 14>, // pad to 128 bytes
    // Line 3: overflow list (cold fallback when > INJ_CAP tasks are simultaneously queued in injection).
    pub ovf_head: *mut Runnable,
    pub ovf_tail: *mut Runnable,
    pub ovf_lock: i32,
    pub pad_ovf0: i32,
    pub pad_ovf: Array<u64, 13>, // pad to 128 bytes
    // Line 4: spinning and shutdown coordination.
    pub spinning: i32, // atomic: a worker is looking for work right now
    pub spin_budget: i32, // atomic: the spinner's current look-again budget, SPIN_MIN..SPIN_MAX
    pub shutting_down: i32, // set once under `lock`; a parking worker reads it atomically without the lock
    pub pad_spin0: i32,
    pub pad_spin: Array<u64, 14>, // pad to 128 bytes
    // Line 5: pool idle-trim timestamp and timer heap (cold except during idle trim / armed timers).
    pub last_trim: u64, // atomic: when the last trim batch ran
    pub timer_lock: i32, // 3-state inline futex lock guarding the timer heap and shutting_down
    pub timer_len: i32, // atomic, so a worker with no timers armed never takes `timer_lock`
    pub timer_waiter: i32, // atomic: the ONE idle worker whose park is timed to the earliest deadline, or -1
    pub pad_tm0: i32,
    pub timer_seq: u64, // arm sequence: the tie-breaker among equal deadlines
    timers: RawBuf<TimerEntry>,
}

// The single global pool, guarded by a 0=uninit / 1=building / 2=ready init state machine.
static mut G_STATE: i32 = 0;
static mut G_SCHED: *mut Scheduler = null
    invariant G_SCHED == null || Global::owns(G_SCHED, sched_bytes(), CO_ALIGN);
static mut G_NWORKERS: usize = 0; // 0 = one worker per CPU
static mut G_NEXT_ID: u64 = 0; // atomic: task-id source; ids are handed out in per-worker blocks
static mut G_SPAWNED_EXT: u64 = 0; // atomic: tasks created off the pool (a plain thread's launch)
// The counters are process-lifetime values by contract (a test reads them across a shutdown), while the
// workers that hold them die with the pool: `destroy_pool` folds every worker's counters into these.
static mut G_SPAWNED_BASE: u64 = 0; // atomic: spawns counted by workers of pools since destroyed
static mut G_DONE_BASE: u64 = 0; // atomic: completions, likewise
static mut G_CANCELLED_BASE: u64 = 0; // atomic: accepted cancellations, likewise
static mut G_CLOSED: i32 = 0; // atomic: shutdown has stopped accepting new tasks

static mut G_TRACE: i32 = 0; // 0 unknown / 1 off / 2 on
static mut G_DEADLOCK_DETECT: i32 = 0; // 0 unknown / 1 off / 2 on
static mut G_EXT_WAITERS: i32 = 0; // atomic: plain (non-coroutine) threads blocked in sync primitives
static mut G_DROP_WAIT_MS: i64 = -1; // atomic: -1 unknown, 0 disabled, >0 max ms for masked destructor waits

@thread_local
static mut TL_SCOPE_DEADLINE: u64 = 0;

// Per-thread off-pool task-ID block and shard hint: eliminates global G_NEXT_ID RMWs on off-pool bursts
// (just integers, so no resources can ever leak when an external OS thread exits).
@thread_local
static mut TL_ID_NEXT: u64 = 0;
@thread_local
static mut TL_ID_END: u64 = 0;
@thread_local
static mut TL_SHARD_RR: usize = 0;

// Deterministic-replay mode: 0 = off, anything else is the seed. Resolved once, before the first worker
// exists, and never written again, so no reader needs to synchronize with it. `G_DET` is the generator the
// safepoint draws from; only the single deterministic worker ever touches it (see `preempt_yield`).
static mut G_SEED: u64 = 0;
static mut G_SHUFFLE_READY: bool = false;
static mut G_DET: u64 = 0;
// Replay mode only. `G_GATE` is a GENERATION, not a flag: a plain thread bumps it when it blocks, and the
// worker runs exactly until it has consumed that release. A flag loses a release that arrives while the
// worker is still draining the previous one; a generation cannot. `G_SEEN` belongs to the single worker.
static mut G_GATE: i32 = 0; // atomic
static mut G_SEEN: i32 = 0;
static mut G_ACTIVE: i32 = 0; // is the worker inside a release right now?

// Per-worker I/O hooks installed by `std::parallel::io` when per-worker completion rings (`io_uring`)
// are active. Guarded by `unlikely(G_IO_HOOKS_ON != 0)` so compute workloads pay one relaxed load.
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

/// Install per-worker completion I/O hooks for the scheduler loop. Called by `std::parallel::io`.
pub unsafe fn set_io_hooks(
    poll: fn(usize) bool,
    pending: fn(usize) bool,
    park: fn(usize, i64) bool,
    wake: fn(usize) void,
    on_exit: fn(usize) void,
) {
    unsafe {
        G_IO_POLL = poll;
        G_IO_PENDING = pending;
        G_IO_PARK = park;
        G_IO_WAKE = wake;
        G_IO_EXIT = on_exit;
        atomic::store_i32(&mut G_IO_HOOKS_ON, 1, 2);
    }
}

/// Remove per-worker I/O hooks. Called by `std::parallel::io` when tearing down.
pub unsafe fn clear_io_hooks() {
    unsafe {
        atomic::store_i32(&mut G_IO_HOOKS_ON, 0, 2);
        G_IO_POLL = io_noop_poll;
        G_IO_PENDING = io_noop_pending;
        G_IO_PARK = io_noop_park;
        G_IO_WAKE = io_noop_wake;
        G_IO_EXIT = io_noop_exit;
    }
}

/// Wake every worker thread (both futex-parked and ring-parked) so an I/O shutdown or global drain
/// reaches every per-worker ring promptly.
pub unsafe fn wake_all_workers() {
    let s = running();
    if s == null {
        return;
    }
    let nw = unsafe (*s).nw;
    for i in 0..nw {
        wake_parked(s, i);
        if unlikely(unsafe atomic::load_i32(&mut unsafe G_IO_HOOKS_ON, 1) != 0) {
            let wake_fn = unsafe G_IO_WAKE;
            wake_fn(i);
        }
    }
}

/// Is task tracing on? `SC_TASK_TRACE` set to a value other than empty or `0` turns it on for the life of the
/// process, as `SC_LEAK_CHECK` reads its value; the answer is read from
/// the environment once and then costs a load and a compare, so a traced build and an untraced one are the
/// same binary. `pub` because the channel traces through it too.
pub fn tracing() bool {
    // Relaxed atomics, which cost what plain accesses do: every writer computes the SAME value from the
    // same environment, so a racing pair of first calls can only write 1 over 1 or 2 over 2, and no other
    // data is published through the flag.
    let p = &mut unsafe G_TRACE;
    let mut t = unsafe atomic::load_i32(p, 0);
    if t == 0 {
        let e = stdlib::getenv("SC_TASK_TRACE");
        t = if e != null && unsafe *e != 0 as char && unsafe *e != '0' {
            2
        } else {
            1
        };
        unsafe atomic::store_i32(p, t, 0);
    }
    return t == 2;
}

/// Enable or disable runtime deadlock cycle abort detection (`SC_DEADLOCK_DETECT=1`).
pub fn set_deadlock_detect(on: bool) {
    unsafe atomic::store_i32(
        &mut unsafe G_DEADLOCK_DETECT,
        if on {
            2
        } else {
            1
        },
        0,
    );
}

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

/// Whether automatic runtime deadlock detection is active (`SC_DEADLOCK_DETECT=1` or `set_deadlock_detect(true)`).
pub fn deadlock_detect_on() bool {
    let t = unsafe atomic::load_i32(&mut unsafe G_DEADLOCK_DETECT, 0);
    if likely(t != 0) {
        return t == 2;
    }
    return deadlock_detect_init();
}

/// Mark that a plain (non-coroutine) thread is entering/leaving a blocking sync wait.
/// Only read by the deadlock detector, so skipped when `SC_DEADLOCK_DETECT` is off.
pub fn ext_wait_enter() {
    if unlikely(deadlock_detect_on()) {
        let _ = unsafe atomic::add_i32(&mut unsafe G_EXT_WAITERS, 1, 4);
    }
}

pub fn ext_wait_leave() {
    if unlikely(deadlock_detect_on()) {
        let _ = unsafe atomic::add_i32(&mut unsafe G_EXT_WAITERS, -1, 4);
    }
}

/// Configured destructor wait limit in milliseconds (`SC_DROP_WAIT_MS`), or 0 when unbounded.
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

/// Active task-scoped `within(...)` deadline in monotonic nanoseconds, or 0 when none is set.
pub fn current_deadline() u64 {
    let co = current();
    if co != null {
        return unsafe (*co).scope_deadline;
    }
    return unsafe TL_SCOPE_DEADLINE;
}

/// True if an active `within(...)` scoped deadline has elapsed.
pub fn deadline_expired() bool {
    let d = current_deadline();
    return d != 0 && platform::now_ns() >= d;
}

/// Enter a task-scoped deadline; nested scopes keep the earlier deadline. Returns the previous deadline
/// to pass to `scope_deadline_exit`.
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

/// Restore the scoped deadline saved by `scope_deadline_enter`.
pub fn scope_deadline_exit(prev: u64) {
    let co = current();
    if co != null {
        unsafe (*co).scope_deadline = prev;
        return;
    }
    unsafe TL_SCOPE_DEADLINE = prev;
}

// Deterministic xorshift64* step. Only called on the single worker when G_SEED != 0.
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

/// One trace line: what happened, and to which task. Check `tracing()` first on a hot path.
pub fn trace(event: str, id: u64) {
    eprintln("[task {}] {}", id, event);
}

// The commit hand-off for a park with nothing to release (e.g. `sleep`).
const fn commit_nop(_p: *mut void) {}

// A fresh task id, and the spawn counted. On a worker both come from its own block and counter, so a
// fan-out spawning from every worker never contends on one line; off the pool, ids also batch via TLS.
fn next_task_id_w(w: *mut Worker) u64 {
    if w == null {
        let _ = unsafe atomic::add_u64(&mut unsafe G_SPAWNED_EXT, 1, 0);
        if unlikely(unsafe TL_ID_NEXT == unsafe TL_ID_END) {
            let base = unsafe atomic::add_u64(&mut unsafe G_NEXT_ID, ID_BLOCK, 0) + 1;
            unsafe TL_ID_NEXT = base;
            unsafe TL_ID_END = base + ID_BLOCK;
        }
        let id = unsafe TL_ID_NEXT;
        unsafe TL_ID_NEXT = id + 1;
        return id;
    }
    unsafe atomic::store_u64(&mut unsafe (*w).spawned, unsafe (*w).spawned + 1, 0);
    if unlikely(unsafe (*w).id_next == unsafe (*w).id_end) {
        let base = unsafe atomic::add_u64(&mut unsafe G_NEXT_ID, ID_BLOCK, 0) + 1;
        unsafe (*w).id_next = base;
        unsafe (*w).id_end = base + ID_BLOCK;
    }
    let id = unsafe (*w).id_next;
    unsafe (*w).id_next = id + 1;
    return id;
}

// Claim the right to resume the park identified by `token`, recording `reason` as the winning wake:
// succeeds once, for one waker, and only while that exact park is still current. A registration left
// behind by an expired timed wait therefore cannot resume a LATER park, which would run a coroutine
// that never acquired what it waited for.
fn claim(co: *mut Coroutine, token: u32, reason: u32) bool {
    let p = &mut unsafe (*co).park_state;
    // SeqCst on success, Relaxed on failure.
    return unsafe atomic::cas_u32(p, token, token | reason, false, 4, 0);
}

// --- the task registry ---------------------------------------------------------------------------------
// Every coroutine block owns one generation-checked slot for its whole life: assigned on the block's first
// spawn, generation-bumped per reuse, retired only when the block itself is released. Spawn and completion
// therefore never touch the registry lock on the recycled path; only cold block allocation, block release,
// and diagnostic scans take it.

// The registry is built with the pool, by the one thread that wins the start (`ensure_started`), and
// published before the pool is: every spawn and every task reads it after acquiring the started state, so
// those reads are plain. A diagnostic or a cancel from a thread that never started the pool reads it
// through `reg_load`, which may see null.
// The slots the registry hands out at most: REG_SEG_SIZE * REG_MAX_SEGS, or fewer by `SC_TASK_LIMIT`, which
// lets a test reach a full registry with a few live tasks.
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
    unsafe atomic::store_ptr(&mut unsafe G_REG_PUB, r as usize, 2);
}

// The registry, or null while no pool exists, for a reader not ordered after the pool's start.
fn reg_load() *mut Registry {
    return ptr::from_addr_mut::<Registry>(unsafe atomic::load_ptr(&unsafe G_REG_PUB, 1));
}

fn reg_slot(r: *mut Registry, idx: usize) *mut TaskSlot
    panics if false
{
    let seg = unsafe (*((*r).segs.as_mut_ptr() + idx / REG_SEG_SIZE)).as_mut_ptr();
    return unsafe (seg + idx % REG_SEG_SIZE);
}

// One more segment of empty slots.
fn reg_grow(r: *mut Registry) {
    let mut seg = Vector::<TaskSlot>::with_capacity(REG_SEG_SIZE);
    for _i in 0..REG_SEG_SIZE {
        seg.push(TaskSlot { co: null, state: 0, next_free: -1 });
    }
    unsafe (*r).segs.push(seg);
}

// Begin exclusive write on a slot: atomically bumps the generation and sets WRITING, then waits for any
// in-flight reader (rare cancel/diagnostic) to drain. Returns the clear state (new_gen << 16) to publish
// when the write finishes. Writers to a given slot are already mutually exclusive (one owner per block).
fn slot_write_begin(sl: *mut TaskSlot) u64 {
    let prev = unsafe atomic::add_u64(&mut unsafe (*sl).state, SLOT_GEN_STEP | SLOT_WRITING, 3);
    if unlikely((prev & SLOT_READER_MASK) != 0) {
        while (unsafe atomic::load_u64(&mut unsafe (*sl).state, 1) & SLOT_READER_MASK) != 0 {
            sc_runtime::sc_rt_cpu_relax();
        }
    }
    return (prev & ~(SLOT_READER_MASK | SLOT_WRITING)).wrapping_add(SLOT_GEN_STEP);
}

// Publish the completed slot write: since WRITING was held and readers drained to 0, no reader can modify
// `state` until this Release store clears WRITING.
fn slot_write_end(sl: *mut TaskSlot, done_state: u64) {
    unsafe atomic::store_u64(&mut unsafe (*sl).state, done_state, 2);
}

// Acquire a shared read hold on a slot; returns the observed generation.
fn slot_read_lock(sl: *mut TaskSlot) u32 {
    loop {
        let cur = unsafe atomic::load_u64(&mut unsafe (*sl).state, 1);
        if (cur & SLOT_WRITING) != 0 || (cur & SLOT_READER_MASK) == SLOT_READER_MASK {
            sc_runtime::sc_rt_cpu_relax();
            continue;
        }
        if unsafe atomic::cas_u64(&mut unsafe (*sl).state, cur, cur + 1, false, 1, 0) {
            return (cur >> 16) as u32;
        }
    }
}

// Acquire a shared read hold on a slot ONLY if its generation still matches `want_gen`; returns false
// immediately without any atomic write when the key is stale.
fn slot_read_lock_gen(sl: *mut TaskSlot, want_gen: u32) bool {
    loop {
        let cur = unsafe atomic::load_u64(&mut unsafe (*sl).state, 1);
        if (cur >> 16) as u32 != want_gen {
            return false;
        }
        if (cur & SLOT_WRITING) != 0 || (cur & SLOT_READER_MASK) == SLOT_READER_MASK {
            sc_runtime::sc_rt_cpu_relax();
            continue;
        }
        if unsafe atomic::cas_u64(&mut unsafe (*sl).state, cur, cur + 1, false, 1, 0) {
            return true;
        }
    }
}

fn slot_read_unlock(sl: *mut TaskSlot) {
    let _ = unsafe atomic::sub_u64(&mut unsafe (*sl).state, 1, 2);
}

// Give a freshly-built block its slot, which holds the block from here on; false when the registry is
// full, and the caller keeps the block. Called once per block, before the task is published to any queue.
fn reg_assign(co: *mut Coroutine) bool
    requires Global::owns(co, co_bytes(), CO_ALIGN)
    ensures |ok| ok || Global::owns(co, co_bytes(), CO_ALIGN)
    // A new segment (`reg_grow`) grows `segs`, a vector in memory whose length nothing here bounds.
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
            // Registry exhausted: one slot per live block, a million of them (`reg_limit`).
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*r).spin);
            return false;
        }
        // Slots are handed out in order, so a new segment is the next one.
        if idx / REG_SEG_SIZE >= unsafe (*r).segs.len() {
            reg_grow(r);
        }
        unsafe atomic::store_usize(&mut unsafe (*r).len, idx + 1, 2); // atomic: key validation reads it unlocked
    }
    let sl = reg_slot(r, idx);
    let done_st = slot_write_begin(sl);
    unsafe (*sl).co = co;
    unsafe (*co).slot = idx as u32;
    slot_write_end(sl, done_st);
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*r).spin);
    return true;
}

// Retire a released block's slot and take the block back from it: after this no key can reach the block,
// so its memory may be freed. Null for a block without a slot.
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

// Free the registry itself. Only shutdown calls it, after every block is released.
fn reg_free() {
    let r = unsafe G_REG;
    if r == null {
        return;
    }
    // Unpublished before it is freed.
    unsafe G_REG = null;
    unsafe atomic::store_ptr(&mut unsafe G_REG_PUB, 0, 2);
    let mut g = Global {};
    unsafe (*r).segs.free();
    unsafe g.dealloc(r, sizeof(Registry), alignof(Registry));
}

// Read one live slot into a TaskInfo row. Caller holds the registry spinlock. The slot read hold pins the
// generation to the coroutine fields while a recycled block is initialized for its next task.
fn reg_read(sl: *mut TaskSlot, idx: usize, out: &mut TaskInfo) bool {
    let gen = slot_read_lock(sl);
    let co = unsafe (*sl).co;
    if co == null {
        slot_read_unlock(sl);
        return false;
    }
    let mut st = unsafe atomic::load_i32(&mut unsafe (*co).tstate, 1);
    if st == TS_COMPLETED {
        slot_read_unlock(sl);
        return false;
    }
    if unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_ACCEPTED {
        // Cleanup owns the task from acceptance to completion.
        st = TS_CLEANING;
    }
    let ph = unsafe atomic::load_u32(&mut unsafe (*co).park_phase, 1);
    let parked_masked = (ph & WR_MASK) == PH_PARKED && unsafe atomic::load_i32(&mut unsafe (*co).park_cancellable, 1) == 0;
    let mut hl = Array::<usize, 16> {};
    let mut hlen = unsafe atomic::load_u32(&mut unsafe (*co).held_len, 1);
    if hlen as usize > HELD_LOCKS_MAX {
        hlen = HELD_LOCKS_MAX as u32;
    }
    for k in 0..hlen as usize {
        hl[k] = unsafe atomic::load_usize(&mut unsafe (*co).held_locks[k], 0);
    }
    *out = TaskInfo {
        key: TaskKey { slot: idx as u32, gen: gen },
        id: unsafe atomic::load_u64(&mut unsafe (*co).run.id, 1),
        state: st,
        phase: ph & WR_MASK,
        cancel: unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1),
        cancel_reason: unsafe atomic::load_u32(&mut unsafe (*co).cancel_reason, 1),
        wait_kind: unsafe atomic::load_i32(&mut unsafe (*co).wait_kind, 1),
        wait_obj: unsafe atomic::load_usize(&mut unsafe (*co).wait_obj, 1),
        wait_holder: unsafe atomic::load_u64(&mut unsafe (*co).wait_holder, 1),
        wait_aux_a: unsafe atomic::load_u64(&mut unsafe (*co).wait_aux_a, 1),
        wait_aux_b: unsafe atomic::load_u64(&mut unsafe (*co).wait_aux_b, 1),
        held_locks: hl,
        held_len: hlen,
        masked: parked_masked,
        done: unsafe atomic::load_i32(&mut unsafe (*co).done, 1) != 0,
        handoff: unsafe atomic::load_i32(&mut unsafe (*co).handoff, 1),
    };
    slot_read_unlock(sl);
    return true;
}

/// Snapshot every live registered task into `out`, in stable slot order. A diagnostic scan: the rows are
/// a consistent identity (key, id) with a racy-but-monotone view of state. `pub` for shutdown reports and
/// the tests' task-leak checks.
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

/// Registered live tasks whose recorded wait is of kind `kind` (`WK_*`), read under the registry locks
/// with sequentially consistent loads: what a pool being stopped counts to learn that no task can still
/// reach it (a task records its wait before it asks the pool for admission).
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
        if co != null && unsafe atomic::load_i32(&mut unsafe (*co).tstate, 4) != TS_COMPLETED && unsafe atomic::load_i32(
            &mut unsafe (*co).wait_kind,
            4,
        ) == kind {
            n = n + 1;
        }
        slot_read_unlock(sl);
    }
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*r).spin);
    return n;
}

/// The registry key of the task running on this thread. `slot` is `SLOT_NONE`-valued (`is_task` false) on
/// a plain thread or inside a data-parallel job.
pub fn current_key() TaskKey {
    let co = current();
    if co == null || unsafe (*co).slot == SLOT_NONE {
        return TaskKey { slot: SLOT_NONE, gen: 0 };
    }
    let r = unsafe G_REG;
    let sl = reg_slot(r, (unsafe (*co).slot) as usize);
    return TaskKey { slot: unsafe (*co).slot, gen: (unsafe atomic::load_u64(&mut unsafe (*sl).state, 1) >> 16) as u32 };
}

extend TaskKey {
    /// Does this key name a real registered task (as opposed to a plain thread or job)?
    pub const fn is_task(self: &TaskKey) bool {
        return self.slot != SLOT_NONE;
    }
}

// Memory-order codes for the atomic builtins: 0 Relaxed, 1 Acquire, 2 Release, 3 AcqRel, 4 SeqCst.

// --- the run queue --------------------------------------------------------------------------------------
// A fixed ring per worker. The owner appends at `tail`; EVERY take: a thief's and the owner's own;
// claims its slot with a CAS on `head`.
//
// That CAS on the owner's own path is a real cost, and it buys BATCH STEALING. Chase-Lev's cheaper trick,
// where the owner pops the far end with no synchronisation at all, cannot support it: a thief claiming two
// slots races an owner draining down into them, and the owner only CASes on the very last element, so with
// two tasks queued both would run the same one. Go's run queue makes exactly this trade for exactly this
// reason. Taking half a victim's queue per steal, rather than one task per CAS, is what stops a fan-out from
// serialising on the victim's head line.
//
// The cost is that the owner now takes in FIFO order, so the freshest task does not run first. The yield
// queue below is unaffected: it is still drained after this one.
//
// Memory-order argument. `head` and `tail` are monotone counters, indexed modulo DEQUE_CAP; they wrap at
// the width, and every distance is computed as `tail - head`, which is exact under wraparound. A slot
// `i` holds a task for the counter values `i`, `i + CAP`, ...; its contents are (re)written by the owner
// exactly when `tail == i (mod CAP)`, and the owner only writes when `tail - head < CAP`, so every reuse
// of a slot happens-after some take advanced `head` past its previous value. A taker reads `head` (h),
// then `tail` (acquire: this pairs with the owner's release store that published the slots below it), then
// the slots `[h, h + n)` with RELAXED ATOMIC loads, then CASes `head` from h. If the CAS succeeds, no take
// moved `head` past h in between, so the owner cannot have refilled those slots, and the values read are
// the published ones. If the CAS fails, another take advanced `head`, the owner MAY have refilled a slot
// the reader had already read, and the failed CAS does not order that write against the read: the value
// is discarded, but the read itself must be a defined access, which is why every slot access is atomic
// rather than plain (a plain read there was a data race in the emitted C, and a torn read is undefined
// even when its value is thrown away). A thief's writes into its OWN ring past its tail are atomic for
// the same reason: a taker of the thief's ring holding a stale `head` can still be reading the slot just
// behind the current head, which is the last slot a full batch may land on. A relaxed atomic load or
// store compiles to a plain load or store on every supported target, so this costs nothing at run time.

fn dq_head(w: *mut Worker) *mut usize {
    return &mut unsafe (*w).head;
}

fn dq_tail(w: *mut Worker) *mut usize {
    return &mut unsafe (*w).tail;
}

// Slot access. Atomic (relaxed) so a delayed reader and the owner's refill of a reused slot are never an
// undefined pair: see the memory-order argument above.
fn slot_load(w: *mut Worker, i: usize) *mut Runnable {
    return ptr::from_addr_mut::<Runnable>(
        unsafe atomic::load_ptr((unsafe ((*w).buf.as_ptr() + i % DEQUE_CAP)) as *const usize, 0),
    );
}

fn slot_store(w: *mut Worker, i: usize, co: *mut Runnable) {
    unsafe atomic::store_ptr((unsafe ((*w).buf.as_mut_ptr() + i % DEQUE_CAP)) as *mut usize, co as usize, 0);
}

// Owner: append. False when the ring is full (the caller spills to the injection queue).
fn dq_push(w: *mut Worker, co: *mut Runnable) bool {
    let t = unsafe atomic::load_usize(dq_tail(w), 0); // only this worker writes it
    let h = unsafe atomic::load_usize(dq_head(w), 1);
    if t - h >= DEQUE_CAP {
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.spills, 1);
        }
        return false;
    }
    slot_store(w, t, co);
    unsafe atomic::store_usize(dq_tail(w), t + 1, 2); // Release: publishes the slot
    if sched_stats_on() {
        stat_bump(&mut unsafe (*w).st.pushes, 1);
    }
    return true;
}

// Owner: take the oldest. Null when empty, or when thieves kept winning the slot: the claim is retried a
// bounded number of times and then the caller moves on to its other sources rather than spin here.
fn dq_pop(w: *mut Worker) *mut Runnable {
    let t = unsafe atomic::load_usize(dq_tail(w), 0); // only this worker writes tail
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

// Any worker: take HALF of `victim`'s FIFO queue, keeping one to run and putting the rest on the thief's
// own ring. Never steals `victim.runnext` directly here (`steal_any` falls back to `runnext` only when all
// FIFO rings are empty, avoiding stealing hot woken peers away from their waking worker).
fn dq_steal(victim: *mut Worker, thief: *mut Worker) *mut Runnable {
    // Quick relaxed empty check before acquire loads on the victim deque.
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
        let mut n = avail - avail / 2; // half, rounded up, so a single task is still worth taking
        if n > STEAL_MAX {
            n = STEAL_MAX;
        }
        // Never take more than we can carry: the surplus would have to go back, and putting it back is a
        // second race we do not need.
        let th = unsafe atomic::load_usize(dq_head(thief), 1);
        let tt = unsafe atomic::load_usize(dq_tail(thief), 0);
        let room = DEQUE_CAP - (tt - th) + 1; // +1: the one we return to the caller is not stored
        if n > room {
            n = room;
        }
        if n == 0 {
            return null;
        }
        // Copy straight into our own ring, at slots past our tail: nobody can take them until we publish
        // that tail, so a failed CAS below leaves scribbles on memory we own and we try again.
        let first = slot_load(victim, h);
        for i in 1..n {
            slot_store(thief, tt + i - 1, slot_load(victim, h + i));
        }
        if sched_hooks_on() {
            hook_delay(HOOK_STEAL_READ); // a race hunt widens the window between the reads and the claim
        }
        if !unsafe atomic::cas_usize(dq_head(victim), h, h + n, false, 3, 0) {
            // Somebody else moved the head; re-read and try again.
            continue;
        }
        if n > 1 {
            unsafe atomic::store_usize(dq_tail(thief), tt + n - 1, 2); // Release: publishes the writes above
        }
        return first;
    }
    return null;
}

fn dq_empty(w: *mut Worker) bool {
    return unsafe atomic::load_usize(dq_tail(w), 1) == unsafe atomic::load_usize(dq_head(w), 1) && unsafe atomic::load_usize(
        &mut unsafe (*w).runnext,
        1,
    ) == 0;
}

// --- the owner's yield queue ---------------------------------------------------------------------------
// A yield means "let somebody else go first". The ring above is FIFO for its owner, so appending a yielded
// task would put it behind everything already queued (the right ORDER) and deleting this queue in favour
// of that was measured and was 34% WORSE on a fourteen-worker fan-out. A yielded task goes back on the same
// worker almost immediately, and routing it through the shared ring means a CAS on the head to take it back
// plus the chance a thief drags it to a cold core in between. Keeping it private costs no synchronisation at
// all, and `find_work` drains it once the ring is empty.
//
// The one thing a private queue cannot do is let an idle worker steal from it, so it is bounded: past
// `Y_MAX` a yield goes to the injection queue, where anyone can take it.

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

// --- lock-free MPMC injection queue + overflow fallback ------------------------------------------------
// Submissions from off-pool threads, deque spills, and batch wakes go through a lock-free Vyukov bounded
// MPMC ring of `INJ_CAP` (16384) slots with `inj_tail` and `inj_head` on separate 128-byte cache lines.
// Only if > 16384 tasks are simultaneously sitting unpopped in the injection queue does a push spill onto
// the overflow linked list under `ovf_lock`, keeping capacity unbounded.
//
// `inj_len` is incremented AFTER publishing slot `seq = pos + 1` (Release) and decremented AFTER winning
// `inj_head` CAS. That ensures any consumer observing `inj_len > 0` sees published slots ready to pop.

fn ovf_lock(s: *mut Scheduler) {
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*s).ovf_lock);
}

fn ovf_unlock(s: *mut Scheduler) {
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*s).ovf_lock);
}

// Lock-free push of one task into `inj_ring`. Returns false only when the ring is full.
fn ring_push(s: *mut Scheduler, co: *mut Runnable) bool {
    let ring = unsafe (*s).inj_ring;
    let mut pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_tail, 0);
    loop {
        let sl = unsafe (ring + inj_slot_idx(pos));
        let seq = unsafe atomic::load_usize(&mut unsafe (*sl).seq, 1);
        let dif = seq as isize - pos as isize;
        if dif == 0 {
            if unsafe atomic::cas_usize(&mut unsafe (*s).inj_tail, pos, pos + 1, false, 0, 0) {
                unsafe (*sl).val = co;
                unsafe atomic::store_usize(&mut unsafe (*sl).seq, pos + 1, 2);
                let _ = unsafe atomic::add_i32(&mut unsafe (*s).inj_len, 1, 2);
                return true;
            }
            pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_tail, 0);
        } else if dif < 0 {
            return false;
        } else {
            pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_tail, 0);
        }
    }
}

// Lock-free batch push of up to `n` linked tasks from `head` into `inj_ring` using ONE `inj_tail` CAS per
// chunk of up to 64 tasks. Returns the remaining unpushed head (null when all fit) and writes `rem_n`.
fn ring_push_chain(s: *mut Scheduler, head: *mut Runnable, n: i32, rem_n: &mut i32) *mut Runnable {
    let ring = unsafe (*s).inj_ring;
    let mut cur = head;
    let mut left = n;
    while left > 0 && cur != null {
        let mut want = left as usize;
        if want > 64 {
            want = 64;
        }
        let mut pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_tail, 0);
        let mut fit: usize = 0;
        loop {
            let sl0 = unsafe (ring + inj_slot_idx(pos));
            let seq0 = unsafe atomic::load_usize(&mut unsafe (*sl0).seq, 1);
            let dif0 = seq0 as isize - pos as isize;
            if dif0 < 0 {
                // Ring full: spill remainder to overflow list.
                *rem_n = left;
                return cur;
            }
            if dif0 > 0 {
                pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_tail, 0);
                continue;
            }
            fit = 1;
            while fit < want {
                let slk = unsafe (ring + inj_slot_idx(pos + fit));
                if unsafe atomic::load_usize(&mut unsafe (*slk).seq, 1) != pos + fit {
                    break;
                }
                fit = fit + 1;
            }
            if unsafe atomic::cas_usize(&mut unsafe (*s).inj_tail, pos, pos + fit, false, 0, 0) {
                break;
            }
            pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_tail, 0);
        }
        for i in 0..fit {
            let nxt = unsafe (*cur).next;
            unsafe (*cur).next = null;
            let sli = unsafe (ring + inj_slot_idx(pos + i));
            unsafe (*sli).val = cur;
            unsafe atomic::store_usize(&mut unsafe (*sli).seq, pos + i + 1, 2);
            cur = nxt;
        }
        let _ = unsafe atomic::add_i32(&mut unsafe (*s).inj_len, fit as i32, 2);
        left = left - fit as i32;
    }
    *rem_n = 0;
    return null;
}

// Append a linked chain to the overflow list under `ovf_lock`.
fn ovf_push_chain(s: *mut Scheduler, head: *mut Runnable, tail: *mut Runnable, n: i32) {
    unsafe (*tail).next = null;
    ovf_lock(s);
    if unsafe (*s).ovf_tail == null {
        unsafe (*s).ovf_head = head;
    } else {
        unsafe (*(*s).ovf_tail).next = head;
    }
    unsafe (*s).ovf_tail = tail;
    unsafe atomic::store_i32(&mut unsafe (*s).ovf_len, unsafe (*s).ovf_len + n, 2);
    let _ = unsafe atomic::add_i32(&mut unsafe (*s).inj_len, n, 2);
    ovf_unlock(s);
}

// Push a whole chain into the injection queue (lock-free ring first, overflow list only if ring is full).
fn push_chain(s: *mut Scheduler, head: *mut Runnable, tail: *mut Runnable, n: i32) {
    let mut rem_n: i32 = 0;
    let rem = ring_push_chain(s, head, n, &mut rem_n);
    if unlikely(rem != null) {
        ovf_push_chain(s, rem, tail, rem_n);
    }
}

// Lock-free batch pop from `inj_ring`: claims 1 + a fair share of ready slots in ONE `inj_head` CAS,
// publishes the batch onto `w`'s deque, and returns the first task (or null if ring has no ready slot).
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
    let mut pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_head, 0);
    loop {
        let sl0 = unsafe (ring + inj_slot_idx(pos));
        let seq0 = unsafe atomic::load_usize(&mut unsafe (*sl0).seq, 1);
        let dif0 = seq0 as isize - (pos + 1) as isize;
        if dif0 < 0 {
            return null;
        }
        if dif0 > 0 {
            pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_head, 0);
            continue;
        }
        let mut n: usize = 1;
        while n < want {
            let slk = unsafe (ring + inj_slot_idx(pos + n));
            if unsafe atomic::load_usize(&mut unsafe (*slk).seq, 1) != pos + n + 1 {
                break;
            }
            n = n + 1;
        }
        if unsafe atomic::cas_usize(&mut unsafe (*s).inj_head, pos, pos + n, false, 1, 0) {
            let first = unsafe (*sl0).val;
            unsafe atomic::store_usize(&mut unsafe (*sl0).seq, pos + INJ_CAP, 2);
            let taken = n - 1;
            if taken > 0 {
                for k in 0..taken {
                    let slk = unsafe (ring + inj_slot_idx(pos + 1 + k));
                    let v = unsafe (*slk).val;
                    unsafe atomic::store_usize(&mut unsafe (*slk).seq, pos + 1 + k + INJ_CAP, 2);
                    slot_store(w, t0 + k, v);
                }
                unsafe atomic::store_usize(dq_tail(w), t0 + taken, 2);
                if sched_stats_on() {
                    stat_bump(&mut unsafe (*w).st.pushes, taken as u64);
                }
            }
            let prev_len = unsafe atomic::sub_i32(&mut unsafe (*s).inj_len, n as i32, 2);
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
        pos = unsafe atomic::load_usize(&mut unsafe (*s).inj_head, 0);
    }
}

fn inj_empty(s: *mut Scheduler) bool {
    return unsafe atomic::load_usize(&mut unsafe (*s).inj_head, 1) == unsafe atomic::load_usize(
        &mut unsafe (*s).inj_tail,
        1,
    ) && unsafe atomic::load_i32(&mut unsafe (*s).ovf_len, 1) == 0;
}

// Take one injected task to run now, and move a share of what is left onto this worker's own deque.
// Lock-free on the common ring path; falls back to the overflow list only when > INJ_CAP tasks spilled.
fn take_injection(s: *mut Scheduler, w: *mut Worker) *mut Runnable {
    let approx = unsafe atomic::load_i32(&mut unsafe (*s).inj_len, 1);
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
    if likely(unsafe atomic::load_i32(&mut unsafe (*s).ovf_len, 1) <= 0) {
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
    unsafe atomic::store_i32(&mut unsafe (*s).ovf_len, unsafe (*s).ovf_len - popped, 2);
    let prev_len = unsafe atomic::sub_i32(&mut unsafe (*s).inj_len, popped, 2);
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

// Push `co` onto the shared queue and wake somebody if anybody is asleep. Lock-free unless ring is full.
fn inject(s: *mut Scheduler, co: *mut Runnable) {
    unsafe (*co).next = null;
    if unlikely(!ring_push(s, co)) {
        ovf_push_chain(s, co, co, 1);
    }
    signal_work(s);
}

// Push a whole chain (linked through `next`, `n` long, `tail` last) onto the shared queue, then wake up to
// `min(n, nw)` parked workers so batch fan-outs (`parallel::range`, timer waves) run across all cores at once.
fn inject_chain(s: *mut Scheduler, head: *mut Runnable, tail: *mut Runnable, n: i32) {
    push_chain(s, head, tail, n);
    if n <= 1 {
        signal_work(s);
    } else {
        signal_work_n(s, n as usize);
    }
}

// Take one specific worker's idle bit: true if it was parked (and is now ours to wake).
fn claim_worker(s: *mut Scheduler, idx: usize) bool {
    let word = unsafe ((*s).idle_ptr + idx / 64);
    let bit = 1u64 << (idx % 64) as u64;
    return (unsafe atomic::and_u64(word, ~bit, 4) & bit) != 0;
}

// Claim one parked worker out of the idle mask, or -1 if none is parked. Claiming is what stops a burst of
// submissions from spending a signal each on the same worker: the bit is cleared before the wake is sent, so
// the next submitter looks past it to a worker that is still asleep.
fn claim_idle(s: *mut Scheduler) i64 {
    let base = unsafe (*s).idle_ptr;
    for wi in 0..unsafe (*s).idle_words {
        let word = unsafe (base + wi);
        loop {
            let cur = unsafe atomic::load_u64(word, 0);
            if cur == 0 {
                // Nobody parked in this word; try the next.
                break;
            }
            let bit = cur & cur.wrapping_neg(); // lowest set bit
            if unsafe atomic::cas_u64(word, cur, cur ^ bit, false, 4, 0) {
                let idx = bit.trailing_zeros();
                return (wi * 64 + idx) as i64;
            }
        }
    }
    return -1;
}

// Wake one specific parked worker via its lock-free futex word (`PK_NOTIFIED`). Only invokes the kernel
// wake syscall if the worker has actually entered `PK_PARKED`.
fn wake_parked(s: *mut Scheduler, idx: usize) {
    if sched_stats_on() {
        stat_wake(s);
    }
    let pk = unsafe ((*s).parkers + idx);
    let mut cur = unsafe atomic::load_i32(&mut unsafe (*pk).state, 1);
    loop {
        if cur != PK_ARMED && cur != PK_PARKED {
            return;
        }
        if unsafe atomic::cas_i32(&mut unsafe (*pk).state, cur, PK_NOTIFIED, false, 3, 1) {
            if cur == PK_PARKED {
                unsafe sc_runtime::sc_rt_unpark_one(&mut unsafe (*pk).state);
                if unlikely(unsafe atomic::load_i32(&mut unsafe G_IO_HOOKS_ON, 1) != 0) {
                    let wake_fn = unsafe G_IO_WAKE;
                    wake_fn(idx);
                }
            }
            return;
        }
        cur = unsafe atomic::load_i32(&mut unsafe (*pk).state, 1);
    }
}

// Wake one specific parked worker with `PK_WAKING` after `signal_work` set `s.spinning = SPIN_WAKING`.
// If the worker already exited park, roll back `SPIN_WAKING -> SPIN_NONE` (leaving `SPIN_ACTIVE` intact).
fn wake_parked_waking(s: *mut Scheduler, idx: usize) {
    if sched_stats_on() {
        stat_wake(s);
    }
    let pk = unsafe ((*s).parkers + idx);
    let mut cur = unsafe atomic::load_i32(&mut unsafe (*pk).state, 1);
    loop {
        if cur != PK_ARMED && cur != PK_PARKED {
            let _ = unsafe atomic::cas_i32(&mut unsafe (*s).spinning, SPIN_WAKING, SPIN_NONE, false, 2, 0);
            return;
        }
        if unsafe atomic::cas_i32(&mut unsafe (*pk).state, cur, PK_WAKING, false, 3, 1) {
            if cur == PK_PARKED {
                unsafe sc_runtime::sc_rt_unpark_one(&mut unsafe (*pk).state);
                if unlikely(unsafe atomic::load_i32(&mut unsafe G_IO_HOOKS_ON, 1) != 0) {
                    let wake_fn = unsafe G_IO_WAKE;
                    wake_fn(idx);
                }
            }
            return;
        }
        cur = unsafe atomic::load_i32(&mut unsafe (*pk).state, 1);
    }
}

// Count a wake on the calling worker, or off the pool.
fn stat_wake(s: *mut Scheduler) {
    let w = my_worker(s);
    if w != null {
        stat_bump(&mut unsafe (*w).st.wakes, 1);
    } else {
        let _ = unsafe atomic::add_u64(&mut unsafe G_STATS_EXT.wakes, 1, 0);
    }
}

// True if at least one worker currently has its idle bit set. Pure read so `signal_work` does zero writes
// when all workers are active.
fn has_idle(s: *mut Scheduler) bool {
    let base = unsafe (*s).idle_ptr;
    for wi in 0..unsafe (*s).idle_words {
        if unsafe atomic::load_u64(unsafe (base + wi), 4) != 0 {
            return true;
        }
    }
    return false;
}

// Wake one idle worker, if one is parked at all. Sets `SPIN_WAKING` so a burst of submissions does not
// thundering-herd wake every idle worker during kernel wake latency, while any already-awake worker
// entering `dequeue_runnable` can immediately upgrade `SPIN_WAKING -> SPIN_ACTIVE` with zero stall.
fn signal_work(s: *mut Scheduler) {
    atomic::fence(4);
    if unsafe atomic::load_i32(&mut unsafe (*s).spinning, 4) != SPIN_NONE {
        return;
    }
    if !has_idle(s) {
        return;
    }
    if !unsafe atomic::cas_i32(&mut unsafe (*s).spinning, SPIN_NONE, SPIN_WAKING, false, 4, 0) {
        return;
    }
    let idx = claim_idle(s);
    if idx < 0 {
        let _ = unsafe atomic::cas_i32(&mut unsafe (*s).spinning, SPIN_WAKING, SPIN_NONE, false, 2, 0);
        return;
    }
    wake_parked_waking(s, idx as usize);
}

// Wake up to `min(n, nw)` idle workers after pushing a batch of `n` tasks.
fn signal_work_n(s: *mut Scheduler, n: usize) {
    atomic::fence(4);
    let mut wakes = n;
    let nw = unsafe (*s).nw;
    if wakes > nw {
        wakes = nw;
    }
    if unsafe atomic::load_i32(&mut unsafe (*s).spinning, 4) != 0 {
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

// Make `co` runnable. From a worker thread it goes on that worker's own deque: no lock, and the task stays
// where its data is warm; from anywhere else (or a full deque) it goes to the injection queue.
fn enqueue_runnable(s: *mut Scheduler, co: *mut Coroutine) {
    unsafe atomic::store_i32(&mut unsafe (*co).tstate, TS_RUNNABLE, 0);
    enqueue_run(s, co as *mut Runnable);
}

// The header form of `enqueue_runnable`: a job has no lifecycle state to publish.
// Places `co` into the worker's LIFO `runnext` slot so hot wake/spawn chains run immediately in L1 cache;
// any displaced task moves to the FIFO ring (stealable in bulk by idle workers).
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

// --- the timer heap -------------------------------------------------------------------------------------
// A binary min-heap of `TimerEntry` in one contiguous array, ordered by (deadline, seq). Every armed
// coroutine records its index in `theap`, so an arbitrary removal (a wait woken before its deadline) is a
// logarithmic sift from that index, never a scan. The caller of every function here holds `(*s).lock`.

// (deadline, seq) order: strictly earlier, or the same deadline armed earlier.
fn timer_less(a: *const TimerEntry, b: *const TimerEntry) bool {
    return unsafe (*a).deadline < unsafe (*b).deadline || unsafe (*a).deadline == unsafe (*b).deadline && unsafe (*a).seq < unsafe (*b).seq;
}

// Store `e` at `i` and tell its task where it went.
fn timer_place(s: *mut Scheduler, i: usize, e: TimerEntry) {
    unsafe (*s).timers.p[i] = e;
    unsafe atomic::store_i32(&mut unsafe (*e.co).theap, i as i32, 2);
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

// Storage for one more entry. Doubling, so a burst of N sleeps costs O(N) copying in total; capped at one
// entry per registrable task, which is the most that can ever be armed at once. Both failures are fatal:
// a timed wait with nowhere to record its deadline would hang.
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

// Storage cut back once the live count falls below a quarter of it, so what a burst grew is given back
// as it drains; the floor keeps a steady trickle of timers from bouncing between sizes.
fn timer_shrink(s: *mut Scheduler, len: usize) {
    let cap = unsafe (*s).timers.n;
    if cap > TIMER_INIT_CAP && len < cap / 4 {
        timer_resize(s, cap / 2, len);
    }
}

fn timer_resize(s: *mut Scheduler, ncap: usize, len: usize) {
    // `Global` aborts with a message when the allocation fails: nothing to test here.
    let nt = RawBuf::<TimerEntry>::uninit(ncap);
    let to = nt.p;
    let from = unsafe (*s).timers.p;
    for i in 0..len {
        unsafe to[i] = unsafe from[i];
    }
    // The old storage is freed here.
    let _old = replace(&mut unsafe (*s).timers, nt);
}

// The earliest armed deadline, or 0 when nothing is armed.
fn timer_top(s: *mut Scheduler) u64 {
    if unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 1) == 0 {
        return 0;
    }
    return unsafe (*s).timers.p[0].deadline;
}

// Windows `WaitOnAddress` / `WakeByAddressSingle` pays heavier kernel transition overhead than POSIX futex;
// a wider spin window absorbs short `arm_timer` bursts in user space while long holds still park.
@platform(windows)
const TIMER_LOCK_SPINS: i32 = 256;

@platform(macos | ios | linux | android | wasm)
const TIMER_LOCK_SPINS: i32 = 32;

// 3-state inline futex lock on `s.timer_lock`: 0 = unlocked, 1 = locked uncontended, 2 = locked contended.
// Uncontended acquire/release is a single CAS; short contention spins briefly; long holds (`timer_resize`,
// `promote_expired` batches up to PROMOTE_BATCH) park in the kernel instead of burning vCPUs on a spinlock.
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

// Arm `co` for the deadline it read before this coroutine became visible to any waker (`co.deadline` is
// the coroutine's to overwrite), for the park `co.tm_token` names. Logarithmic. Returns the idle worker
// index to wake AFTER releasing `timer_lock`, or -1 when no wake is needed.
fn arm_timer(s: *mut Scheduler, co: *mut Coroutine, dl: u64) i64 {
    let len = (unsafe (*s).timer_len) as usize;
    timer_reserve(s, len);
    let seq = unsafe (*s).timer_seq;
    unsafe (*s).timer_seq = seq + 1;
    timer_place(s, len, TimerEntry { deadline: dl, seq: seq, co: co, token: unsafe (*co).tm_token, pad: 0 });
    timer_sift_up(s, len);
    unsafe atomic::store_i32(&mut unsafe (*s).timer_len, (len + 1) as i32, 2);
    // One idle worker waits for the deadline that was earliest when it parked; the rest sleep untimed.
    // Only a NEW earliest deadline can be sooner than that wait, so only then is a wake-up worth its
    // syscall, and it goes to that worker (or, with none timed, to any idle one, which then takes the
    // role): any other entry comes due after the one already watched.
    if unsafe (*co).theap == 0 {
        let tw = unsafe atomic::load_i32(&mut unsafe (*s).timer_waiter, 1);
        if tw >= 0 && claim_worker(s, tw as usize) {
            return tw;
        }
        return claim_idle(s);
    }
    return -1;
}

// Remove entry `i`: the last entry takes its place and sifts whichever way it must.
fn timer_remove_at(s: *mut Scheduler, i: usize) {
    let len = (unsafe (*s).timer_len) as usize - 1;
    unsafe atomic::store_i32(&mut unsafe (*s).timer_len, len as i32, 2);
    unsafe atomic::store_i32(&mut unsafe (*(*s).timers.p[i].co).theap, TH_NONE, 2);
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

// Disarm `co` if it is armed. Logarithmic, from the index the coroutine remembers.
fn disarm_timer(s: *mut Scheduler, co: *mut Coroutine) {
    let i = unsafe (*co).theap;
    if i == TH_NONE {
        return;
    }
    timer_remove_at(s, i as usize);
}

// Make due coroutines runnable, at most PROMOTE_BATCH per call so the lock is never held for an unbounded
// sweep, and report whether any was due. Collects winners into `out_head..out_tail` (`woken` count) so the
// caller publishes them to the injection queue and issues wakes AFTER releasing `timer_lock`. A coroutine
// already claimed (notified just before its deadline) is only removed: its waker is resuming it, so it
// counts as promoted by somebody.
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
    if unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 1) == 0 {
        // The usual case: a program with no `sleep` in it never pays for the timer heap.
        return false;
    }
    let mut any = false;
    let mut n: i32 = 0;
    let mut head: *mut Runnable = null;
    let mut tail: *mut Runnable = null;
    let now = platform::now_ns();
    while unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 0) != 0 && unsafe (*s).timers.p[0].deadline <= now {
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

// Pick a victim at random and try every deque once. Random start, not round-robin: with several idle
// workers a fixed order makes them all converge on the same victim.
// Steals from FIFO rings immediately; falls back to a victim's LIFO `runnext` slot ONLY once that victim's
// `tick` has stayed unchanged for `RN_STEAL_SPINS` probes so active ping-pong/mutex handoffs stay in L1
// while a lone task behind long CPU work is still stolen within ~500 ns.
fn steal_any(s: *mut Scheduler, me: usize, rn_victim: &mut i32, rn_tick: &mut u32, rn_seen: &mut i32) *mut Runnable {
    let nw = unsafe (*s).nw;
    if nw < 2 {
        return null;
    }
    let w = unsafe ((*s).deques + me);
    let mut r = unsafe (*w).rng; // xorshift64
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
            if tracing() {
                trace("stolen", unsafe (*co).id);
            }
            return co;
        }
        if unsafe atomic::load_usize(&mut unsafe (*vp).runnext, 0) != 0 {
            if cur as i32 == *rn_victim || cand_vp == null {
                cand_idx = cur as i32;
                cand_vp = vp;
            }
        }
    }
    if cand_vp != null {
        let vtick = unsafe atomic::load_u32(&mut unsafe (*cand_vp).tick, 0);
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
                    if tracing() {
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

// Every source of work, in order of what it costs to look: this worker's own ring (no lock; FIFO, the
// oldest queued task first), then what it yielded, then the injection queue, then a steal.
//
// `shared` is false for a worker that is only filling in time before it parks. The injection queue is the
// one source behind a lock, and every idle worker racing for it the instant a task lands there turns a
// single submitter into a fourteen-way collision, so only the spinner (and a worker on its first look
// after running something) goes near it. Everyone else finds work by stealing, which needs no lock.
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
    // Seeded ready-queue exploration (`SC_TASK_SEED`): single worker, gather all ready tasks into
    // the deque and pick uniformly via the seeded PRNG so every seed explores a reproducible interleaving.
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
    // Every so often, look at the other queues FIRST: a worker whose ring never runs dry (a recursive
    // producer keeps it full from one level to the next) would otherwise never come back to a task that
    // yielded, nor to anything submitted from off the pool. Bounded service, not priority: one look in
    // YQ_EVERY dequeues for the yield queue, one in INJ_EVERY for the shared queue.
    let t = unsafe (*w).tick + 1;
    unsafe atomic::store_u32(&mut unsafe (*w).tick, t, 0);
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
        // The hot path takes no lock at all.
        return local;
    }
    if unsafe atomic::load_usize(rn_p, 0) != 0 {
        let rn = ptr::from_addr_mut::<Runnable>(unsafe atomic::swap_usize(rn_p, 0, 1));
        if rn != null {
            return rn;
        }
    }
    let yielded = yq_pop(w); // after the ring: a task that yielded asked to go behind fresh work
    if yielded != null {
        return yielded;
    }
    if shared {
        let injected = take_injection(s, w); // a spinlock at worst, one load when the queue is empty
        if injected != null {
            return injected;
        }
    }
    if !sweep {
        return null; // a spin iteration between sweeps: the shared count above was the whole look
    }
    return steal_any(s, me, rn_victim, rn_tick, rn_seen);
}

// The next task for worker `me`, or null once shut down and every source is drained.
//
// A worker that finds nothing does not park straight away: it SPINS, and the pool keeps at most one spinner.
// That single flag is what makes a burst of submissions cost one wake-up instead of one per task: a
// submitter that sees a spinner issues no signal at all, because the spinner will pick the task up without
// ever entering the kernel, and a condvar signal here is two syscalls and several microseconds. More than
// one spinner would only burn cores, so the spinner hands the duty on (by waking a replacement) exactly when
// it finds work AND there is more left to take: with the queue drained, another worker would wake to nothing.
fn dequeue_runnable(s: *mut Scheduler, me: usize) *mut Runnable {
    let w = unsafe ((*s).deques + me);
    let mut spins: i32 = 0; // a fresh budget per call: a worker that ran something expects more
    let mut spinning = false; // do we hold `s.spinning`?
    let mut woke_idle = false; // true after waking from kernel park until we pop a task
    let mut rn_victim: i32 = -1;
    let mut rn_tick: u32 = 0;
    let mut rn_seen: i32 = 0;
    let mut t0: u64 = 0;
    if sched_stats_on() {
        t0 = sc_runtime::sc_rt_cycles();
    }
    // Replay mode: the nearest armed timer deadline as of this worker's last look, so the gate wait can end on
    // it and not only on a release. Zero means nothing is armed: always true on the first pass, because
    // nothing has run yet to arm one.
    let mut replay_deadline: u64 = 0;
    loop {
        // Replay mode: a release admits the worker for a whole DRAIN, not for one task. The admission is
        // taken here, before the spin: a worker that spins while the launcher is still submitting picks
        // tasks up one at a time, and then the interleaving is a race with thread start-up rather than a
        // function of the seed. It is given back below, where the drain runs dry.
        if unsafe G_SEED != 0 && unsafe G_ACTIVE == 0 {
            replay_gate_wait(s, me, replay_deadline);
            unsafe G_ACTIVE = 1;
        }
        if unlikely(unsafe atomic::load_i32(&mut unsafe G_IO_HOOKS_ON, 1) != 0) && spins == 0 && (unsafe (*w).tick & 7) == 0 {
            let poll_fn = unsafe G_IO_POLL;
            let _ = poll_fn(me);
        }
        // On the first iteration (`spins == 0`), check local ring, yield queue, injection queue, then steal.
        // On subsequent spin iterations (`spins > 0`), our own ring and yield queue are known empty (only
        // this worker pushes to them), and only the single spinner polls the injection ring so spinning
        // workers do not contend on `inj_head` CAS while idle.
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
        if co == null && spins == 0 && unlikely(unsafe atomic::load_i32(&mut unsafe G_IO_HOOKS_ON, 1) != 0) {
            let poll_fn = unsafe G_IO_POLL;
            if poll_fn(me) {
                continue;
            }
        }
        if co != null {
            if spinning {
                unsafe atomic::store_i32(&mut unsafe (*s).spinning, 0, 2);
                if spins > 0 {
                    // Spinning paid: allow a longer spin next time, up to the ceiling.
                    let b = unsafe atomic::load_i32(&mut unsafe (*s).spin_budget, 0);
                    if b < SPIN_MAX {
                        unsafe atomic::store_i32(&mut unsafe (*s).spin_budget, b * 2, 0);
                    }
                }
                if unsafe atomic::load_i32(&mut unsafe (*s).inj_len, 1) > 0 {
                    // Work left over: somebody else should be awake for it.
                    signal_work(s);
                }
            }
            if sched_stats_on() {
                stat_bump(&mut unsafe (*w).st.search_cycles, sc_runtime::sc_rt_cycles() - t0);
            }
            return co;
        }
        if !spinning && spins == 0 {
            let cur_sp = unsafe atomic::load_i32(&mut unsafe (*s).spinning, 1);
            if cur_sp != SPIN_ACTIVE {
                spinning = unsafe atomic::cas_i32(&mut unsafe (*s).spinning, cur_sp, SPIN_ACTIVE, false, 4, 0);
            }
        }
        // The spinner waits long enough to cover a wake-up it is there to avoid; a non-spinner that just
        // ran a task spins `SPIN_IDLE`; one that just woke from park with another spinner already covering
        // gives up quickly (`SPIN_WOKE_IDLE`).
        let budget = if spinning {
            unsafe atomic::load_i32(&mut unsafe (*s).spin_budget, 0)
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
        // Give the spin flag up BEFORE registering as sleeping: a submitter that sees it set issues no
        // signal, so leaving it set across the park would lose the wakeup outright.
        if spinning {
            unsafe atomic::store_i32(&mut unsafe (*s).spinning, 0, 2);
            spinning = false;
            // The spin found nothing: spin less next time, down to the floor. An empty pool then costs
            // a short spin per wake instead of the full ceiling.
            let b = unsafe atomic::load_i32(&mut unsafe (*s).spin_budget, 0);
            if b > SPIN_MIN {
                unsafe atomic::store_i32(&mut unsafe (*s).spin_budget, b / 2, 0);
            }
        }
        let mut dl: u64 = 0;
        if unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 1) != 0 || unsafe atomic::load_i32(
            &mut unsafe (*s).shutting_down,
            1,
        ) != 0 || unsafe G_SEED != 0 {
            timer_lock_acquire(s);
            // A due timer is the only source of work left that needs this lock, and we are holding it anyway.
            // Doing it here rather than round the loop is what keeps an armed-but-distant deadline from putting
            // every idle worker through the lock on every spin iteration.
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
            // Shutting down drains: workers keep going until every deque, the injection queue AND every pending
            // timer is empty, so no submitted or sleeping task is silently dropped (one still parked on a wait
            // queue is, since nothing will ever wake it).
            if unsafe (*s).shutting_down != 0 {
                let drained = unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 0) == 0 && inj_empty(s) && all_deques_empty(
                    s,
                );
                if drained {
                    timer_lock_release(s);
                    return null;
                }
            }
            if unsafe G_SEED != 0 {
                // The drain ran dry: give the admission back and go round, which waits for the next release; or
                // for the nearest armed deadline, read here because this is the one place holding the lock that
                // guards the timer heap.
                replay_deadline = timer_top(s);
                timer_lock_release(s);
                if replay_deadline == 0 && deadlock_detect_on() {
                    deadlock_check_and_abort(s);
                }
                unsafe G_ACTIVE = 0;
                spins = 0;
                continue;
            }
            // The nearest deadline, read while we still hold the timer lock, decides whether this is a timed
            // park; then the timer lock is dropped before sleeping on this worker's futex parker.
            dl = timer_top(s);
            timer_lock_release(s);
        }
        // Idle: give the OS the pages of a few cached stacks before sleeping. Bounded per park, and only
        // here, so a busy pool never pays for it and an idle one trims a little on every park.
        pool_trim(s);

        let pk = unsafe ((*s).parkers + me);
        // Transition AWAKE -> ARMED before joining the idle mask so any wake arriving after our bit is
        // published transitions state -> NOTIFIED and prevents us from sleeping.
        unsafe atomic::store_i32(&mut unsafe (*pk).state, PK_ARMED, 2);
        let word = unsafe ((*s).idle_ptr + me / 64);
        let bit = 1u64 << (me % 64) as u64;
        let _ = unsafe atomic::or_u64(word, bit, 4);
        atomic::fence(4);
        let due = dl != 0 && dl <= platform::now_ns();
        let stopping = unsafe atomic::load_i32(&mut unsafe (*s).shutting_down, 1) != 0;
        let armed = dl == 0 && unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 1) != 0;
        let mut io_ready = false;
        if unlikely(unsafe atomic::load_i32(&mut unsafe G_IO_HOOKS_ON, 1) != 0) {
            let poll_fn = unsafe G_IO_POLL;
            io_ready = poll_fn(me);
        }
        if unsafe atomic::load_i32(&mut unsafe (*s).inj_len, 1) > 0 || due || stopping || armed || io_ready {
            let _ = unsafe atomic::and_u64(word, ~bit, 4); // leave the mask; a claimed bit is already gone
            if unsafe atomic::swap_i32(&mut unsafe (*pk).state, PK_AWAKE, 1) == PK_WAKING {
                spinning = unsafe atomic::cas_i32(&mut unsafe (*s).spinning, SPIN_WAKING, SPIN_ACTIVE, false, 4, 0);
            }
            spins = 0;
            continue;
        }
        // Check for deadlock AFTER publishing this worker's idle bit + SeqCst fence (Dekker order),
        // so when the last two workers park simultaneously at least one observes every peer idle.
        if dl == 0 && unlikely(deadlock_detect_on()) && all_other_idle(s, me) && inj_empty(s) && all_deques_empty(s) {
            deadlock_check_and_abort(s);
        }
        // The timed wait belongs to ONE idle worker: with every idle worker timing its park to the
        // earliest deadline, a run of closely spaced deadlines woke all of them per deadline. The
        // others sleep untimed; work wakes them through the idle mask as always.
        let timed = dl != 0 && unsafe atomic::cas_i32(&mut unsafe (*s).timer_waiter, -1, me as i32, false, 4, 0);
        let mut park_t0: u64 = 0;
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.parks, 1);
            park_t0 = sc_runtime::sc_rt_cycles();
        }
        if unsafe atomic::cas_i32(&mut unsafe (*pk).state, PK_ARMED, PK_PARKED, false, 4, 1) {
            let use_io_park = unlikely(unsafe atomic::load_i32(&mut unsafe G_IO_HOOKS_ON, 1) != 0) && {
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
                    while unsafe atomic::load_i32(&mut unsafe (*pk).state, 1) == PK_PARKED && pend_fn(me) {
                        if park_fn(me, -1) {
                            break;
                        }
                    }
                }
            } else if timed {
                let now = platform::now_ns();
                if dl > now {
                    unsafe sc_runtime::sc_rt_park(&mut unsafe (*pk).state, PK_PARKED, (dl - now) as i64);
                }
            } else {
                while unsafe atomic::load_i32(&mut unsafe (*pk).state, 1) == PK_PARKED {
                    unsafe sc_runtime::sc_rt_park(&mut unsafe (*pk).state, PK_PARKED, -1);
                }
            }
        }
        // Whoever woke us already cleared our bit; a timeout did not, so clear it either way.
        let _ = unsafe atomic::and_u64(word, ~bit, 4);
        let prev_pk = unsafe atomic::swap_i32(&mut unsafe (*pk).state, PK_AWAKE, 1);
        if prev_pk == PK_WAKING {
            spinning = unsafe atomic::cas_i32(&mut unsafe (*s).spinning, SPIN_WAKING, SPIN_ACTIVE, false, 4, 0);
        }
        let worked = prev_pk == PK_NOTIFIED || prev_pk == PK_WAKING;
        if sched_stats_on() {
            // Asleep is not searching: move the search clock past the park.
            t0 = t0 + (sc_runtime::sc_rt_cycles() - park_t0);
        }
        if timed {
            unsafe atomic::store_i32(&mut unsafe (*s).timer_waiter, -1, 2);
            if worked && unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 1) != 0 {
                // Woken for work while holding the timed wait: hand the deadline to another idle
                // worker, which takes the role when it parks. A timeout needs no hand-off: this
                // worker promotes and parks again itself.
                let idx = claim_idle(s);
                if idx >= 0 {
                    wake_parked(s, idx as usize);
                }
            }
        }
        // Woken means work: earn the spin budget back, but stay brief if another spinner already covers.
        woke_idle = true;
        rn_victim = -1;
        rn_seen = 0;
        spins = 0;
    }
}

// Replay mode: block the worker until a plain thread hands it the CPU. Without this the pool starts running
// tasks while the launcher is still submitting them, and how many are queued by then is a race with thread
// start-up, so the first run of a binary interleaves differently from the second, seed or no seed.
//
// Two conditions besides the gate end the wait, and both are there to make a missed hand-off cost latency
// rather than a hang: work that arrived after the gate shut, and shutdown. The timed park is the third.
fn replay_gate_wait(s: *mut Scheduler, _me: usize, nearest_deadline: u64) {
    let start = platform::now_ns();
    loop {
        let g = unsafe atomic::load_i32(&mut unsafe G_GATE, 1);
        if g != unsafe G_SEEN || unsafe atomic::load_i32(&mut unsafe (*s).shutting_down, 1) != 0 {
            unsafe G_SEEN = g;
            break;
        }
        if nearest_deadline != 0 && nearest_deadline <= platform::now_ns() {
            break;
        }
        if unsafe atomic::load_i32(&mut unsafe (*s).inj_len, 1) > 0 && platform::now_ns() - start > 20000000 {
            break;
        }
        unsafe sc_runtime::sc_rt_park(&mut unsafe G_GATE, g, 5000000i64);
    }
}

/// Replay mode only, and a no-op otherwise: give the pool the CPU because this thread is about to block.
/// `pub` because the two places a non-coroutine thread blocks are in `std::parallel::sync`, not here.
pub fn replay_release() {
    if unsafe G_SEED == 0 {
        return;
    }
    let s = running();
    if s == null {
        return;
    }
    let _ = unsafe atomic::add_i32(&mut unsafe G_GATE, 1, 2);
    unsafe sc_runtime::sc_rt_unpark_one(&mut unsafe G_GATE);
}

// The coroutine body trampoline: run the closure (which frees its own box), mark done, return to scheduler.
fn coroutine_start(arg: *mut void) {
    let co = arg as *mut Coroutine;
    let e = unsafe (*co).run.entry;
    e(unsafe (*co).run.env);
    // Atomic: the shutdown report reads it from the main thread.
    unsafe atomic::store_i32(&mut unsafe (*co).done, 1, 0);
    unsafe sc_runtime::sc_rt_ctx_switch((*co).ctx, (*co).sched_ctx);
}

// --- the task-block pool -------------------------------------------------------------------------------
// A task block is a `Coroutine` together with the stack and context handle it owns, and building one is by
// far the most expensive thing about spawning: the stack is a fresh mmap plus an mprotect for its guard
// page, and releasing it is a munmap: which, with several worker threads live, also costs every core a
// TLB shootdown. Recycling the whole block makes a spawn a pop and a few stores, and reuses pages that are
// already faulted in. The block is inert once its coroutine is done, so nothing about it needs resetting
// beyond the fields `spawn_coroutine` writes (`inited: 0` re-forges the entry frame on the next run).
//
// Bounded by BYTES, because these are the runtime's largest allocations: the budget (`set_pool_budget`,
// counted over every retained mapping, stashes included) fixes how many blocks the shared lists may hold,
// and past that a block is really freed. `shutdown` drains what is left, so an unused pool costs nothing
// once the program stops launching tasks. Blocks the pool holds while the workers are IDLE have their
// stack pages given back to the OS a few at a time (`pool_trim`: the `cold_head` list), so what an idle
// program retains is the mappings, not the pages.
//
// The pool is TWO tiers, and the split is the whole point. One shared free list behind one lock made
// spawning serialise on it: a spawn takes a block and a completion gives one back, so at fourteen workers
// that single lock's cache line was the most contended thing in the runtime: far more than the lock's own
// instructions (an atomic on a line thirteen threads are hammering measures ~127ns against ~2.5ns
// uncontended). So each worker keeps a private STASH it alone touches, and trades with the shared pool
// `stash_max` blocks at a time, amortising the lock over up to sixteen tasks. Measured: spawning from inside
// coroutines went from 3041ns to 372ns per task at fourteen workers.

// The bytes one block retains: its stack mapping with the guard page, and the record.
fn block_bytes() usize {
    return unsafe G_STACK_SIZE + platform::page_size() + co_bytes();
}

// Caller holds `(*sh).spin`: the next warm block, else the next cold one.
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
        if unsafe atomic::load_i32(&mut unsafe (*sh).len, 1) <= 0 {
            continue;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*sh).spin);
        let co = shard_pop_locked(sh);
        if co != null {
            unsafe atomic::store_i32(&mut unsafe (*sh).len, unsafe (*sh).len - 1, 2);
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
        if unsafe atomic::load_i32(&mut unsafe (*sh).len, 1) >= unsafe (*sh).cap {
            continue;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*sh).spin);
        if unsafe (*sh).len < unsafe (*sh).cap {
            unsafe (*co).run.next = (unsafe (*sh).free_head) as *mut Runnable;
            unsafe (*sh).free_head = co;
            unsafe atomic::store_i32(&mut unsafe (*sh).len, unsafe (*sh).len + 1, 2);
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
            return true;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
    }
    return false;
}

// Idle trimming: move up to TRIM_BATCH warm blocks to the cold list, giving their stack pages back to the
// OS. Called by a worker about to park, and at most once per TRIM_INTERVAL_NS across the pool.
const TRIM_BATCH: i32 = 32;
const TRIM_INTERVAL_NS: u64 = 10000000;

fn pool_trim(s: *mut Scheduler) {
    let base = unsafe (*s).shards;
    let mut any = false;
    for k in 0..POOL_SHARDS {
        if unsafe atomic::load_i32(&mut unsafe (*(base + k)).len, 1) > 0 {
            any = true;
            break;
        }
    }
    if !any {
        return;
    }
    let now = platform::now_ns();
    let last = unsafe atomic::load_u64(&mut unsafe (*s).last_trim, 1);
    if now < last + TRIM_INTERVAL_NS || !unsafe atomic::cas_u64(&mut unsafe (*s).last_trim, last, now, false, 4, 0) {
        return;
    }
    let mut rem = TRIM_BATCH;
    for k in 0..POOL_SHARDS {
        if rem <= 0 {
            break;
        }
        let sh = unsafe (base + k);
        if unsafe atomic::load_i32(&mut unsafe (*sh).len, 1) <= 0 {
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
    // After this no key or scan can reach the block; the slot gives it back.
    let b = reg_take(co);
    release_parts(co);
    if b != null {
        co_free(b);
    }
}

// A block's stack and context.
fn release_parts(co: *mut Coroutine) {
    unsafe sc_runtime::sc_rt_stack_free((*co).stack, (*co).stack_size);
    if unsafe (*co).ctx == ((&mut unsafe (*co).ctx_mem[0]) as *mut u64) as *mut void {
        unsafe sc_runtime::sc_rt_ctx_drop((*co).ctx);
    } else {
        unsafe sc_runtime::sc_rt_ctx_free((*co).ctx);
    }
}

// Everything the pool is holding. Called from `shutdown`, after the workers have been joined.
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

// Take up to `n` blocks off the worker's preferred shard (falling back to other shards) as one chain.
fn pool_take_chain(s: *mut Scheduler, w: *mut Worker, n: i32, got: &mut i32) *mut Coroutine {
    *got = 0;
    let base = unsafe (*s).shards;
    let start = shard_hint(w);
    for idx in 0..POOL_SHARDS {
        let sh = unsafe (base + (start + idx & POOL_SHARD_MASK));
        if unsafe atomic::load_i32(&mut unsafe (*sh).len, 1) <= 0 {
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
            unsafe atomic::store_i32(&mut unsafe (*sh).len, unsafe (*sh).len - k, 2);
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
            *got = k;
            return head;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
    }
    return null;
}

// Hand a whole chain back into the worker's preferred shard (spilling to other shards before releasing).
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
        if unsafe atomic::load_i32(&mut unsafe (*sh).len, 1) >= unsafe (*sh).cap {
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
            unsafe atomic::store_i32(&mut unsafe (*sh).len, unsafe (*sh).len + k, 2);
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*sh).spin);
    }
    while co != null {
        let nxt = (unsafe (*co).run.next) as *mut Coroutine;
        release_block(co);
        co = nxt;
    }
}

// This thread's worker, or null off the pool. The stash is owner-only, so everything below needs this first.
fn my_worker(s: *mut Scheduler) *mut Worker {
    let wi = sc_runtime::sc_rt_widx_get();
    if wi < 0 || wi as usize >= unsafe (*s).nw {
        return null;
    }
    return unsafe ((*s).deques + wi as usize);
}

// A recycled block, from this worker's stash if it has one. Null when nothing is cached anywhere and the
// caller has to build one.
fn take_block_w(s: *mut Scheduler, w: *mut Worker) *mut Coroutine {
    if w == null || unsafe (*s).stash_max == 0 {
        // An off-pool submitter has no stash of its own, and a budget too small for stashes keeps none.
        return pool_take(s);
    }
    let co = unsafe (*w).bhead;
    if co != null {
        unsafe (*w).bhead = (unsafe (*co).run.next) as *mut Coroutine;
        unsafe atomic::store_i32(&mut unsafe (*w).blen, unsafe (*w).blen - 1, 0);
        unsafe (*co).run.next = null;
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.stash_hits, 1);
        }
        return co;
    }
    // Empty: refill the stash and keep the head, so the next `stash_max` spawns take no lock at all.
    if sched_stats_on() {
        stat_bump(&mut unsafe (*w).st.pool_locks, 1);
    }
    let mut got: i32 = 0;
    let chain = pool_take_chain(s, w, unsafe (*s).stash_max, &mut got);
    if chain == null {
        return null;
    }
    unsafe (*w).bhead = (unsafe (*chain).run.next) as *mut Coroutine;
    unsafe atomic::store_i32(&mut unsafe (*w).blen, got - 1, 0);
    unsafe (*chain).run.next = null;
    return chain;
}

// Give a finished block back: to this worker's stash if there is room, else hand the whole stash on at once.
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
        unsafe atomic::store_i32(&mut unsafe (*w).blen, 0, 0);
        if sched_stats_on() {
            stat_bump(&mut unsafe (*w).st.pool_locks, 1);
        }
        pool_put_chain(s, w, full);
    }
    unsafe (*co).run.next = (unsafe (*w).bhead) as *mut Runnable;
    unsafe (*w).bhead = co;
    unsafe atomic::store_i32(&mut unsafe (*w).blen, unsafe (*w).blen + 1, 0);
}

// A worker's stash dies with it: hand it back before the thread leaves, or `shutdown` would never see it.
fn stash_flush(s: *mut Scheduler, w: *mut Worker) {
    let head = unsafe (*w).bhead;
    unsafe (*w).bhead = null;
    unsafe atomic::store_i32(&mut unsafe (*w).blen, 0, 0);
    pool_put_chain(s, w, head);
}

// The C-ABI worker: run/resume coroutines, honouring each one's park (unlock) or yield (requeue) hand-off
// AFTER its context has been fully saved, so a woken coroutine can never be resumed while still switching.
fn worker_main(arg: *mut void) *mut void {
    let w = arg as *mut Worker;
    let s = unsafe (*w).sched;
    let me = unsafe (*w).idx;
    // On multi-socket NUMA hosts, pin each worker round-robin to a NUMA node so its stack and
    // per-worker queues stay local to one memory controller.
    let numa_nodes = pnuma::node_count();
    if numa_nodes > 1 {
        let _ = pnuma::pin_thread_to_node(me % numa_nodes);
    }
    // A push from this thread lands on this deque.
    unsafe sc_runtime::sc_rt_widx_set(me as i32);
    // Report an overflow rather than dying on a bare fault.
    unsafe sc_runtime::sc_rt_stack_guard_install();
    unsafe sc_runtime::sc_rt_stack_note_size(G_STACK_SIZE);
    // The worker's own context: inline in this frame where the platform's context fits, a heap block
    // where it does not (the fallback switches).
    let mut sched_mem = Array::<u64, 2>::new();
    let ctx_inline = sc_runtime::sc_rt_ctx_inline_size() != 0;
    let sched_ctx = if ctx_inline {
        ((&mut sched_mem[0]) as *mut u64) as *mut void
    } else {
        unsafe sc_runtime::sc_rt_ctx_alloc()
    };
    if sched_ctx == null {
        // A worker without a context cannot resume anything: nothing it owns is reachable yet, so stop.
        panic("scheduler: cannot allocate a worker context");
    }
    loop {
        let r = dequeue_runnable(s, me);
        if r == null {
            break;
        }
        let kind = unsafe (*r).kind;
        if kind != RK_COROUTINE {
            // A job runs to completion right here, on the worker's own stack: no context, no switch, and
            // `current()` reports null so anything it waits on blocks this thread instead of parking.
            // Everything the record holds is read BEFORE the entry runs: the record belongs to a caller
            // that may release it the instant the job reports completion from inside `entry`.
            let je = unsafe (*r).entry;
            let env = unsafe (*r).env;
            let id = unsafe (*r).id;
            unsafe sc_runtime::sc_rt_tls_set(r);
            unsafe __sc_set_task_id(id);
            je(env);
            unsafe __sc_set_task_id(0);
            unsafe sc_runtime::sc_rt_tls_set(null);
            unsafe atomic::store_u64(&mut unsafe (*w).done, unsafe (*w).done + 1, 2); // Release: see `live_tasks`
            continue;
        }
        let co = r as *mut Coroutine;
        unsafe (*co).sched_ctx = sched_ctx;
        unsafe atomic::store_i32(&mut unsafe (*co).tstate, TS_RUNNING, 0);
        if unsafe (*co).inited == 0 {
            // Arm the context on the worker that first runs it, not at spawn: arming writes the initial
            // frame to the coroutine's own stack, so a task that is queued but never reached never faults
            // a page of it in.
            unsafe sc_runtime::sc_rt_ctx_init((*co).ctx, (*co).stack, (*co).stack_size, coroutine_start, co);
            unsafe (*co).inited = 1;
        }
        unsafe sc_runtime::sc_rt_tls_set(co);
        unsafe __sc_set_task_id((*co).run.id);
        // The leak tracker must not unwind the coroutine's stack.
        unsafe sc_lk_bt_pause();
        unsafe sc_runtime::sc_rt_stk_enter((*co).stk);
        unsafe sc_runtime::sc_rt_ctx_switch(sched_ctx, (*co).ctx);
        unsafe (*co).stk = unsafe sc_runtime::sc_rt_stk_leave();
        unsafe sc_lk_bt_resume();
        unsafe __sc_set_task_id(0);
        unsafe sc_runtime::sc_rt_tls_set(null);
        if unsafe (*co).done != 0 {
            if tracing() {
                trace("complete", unsafe (*co).run.id);
            }
            // A parking worker may still own a hand-off tail on this block (its Parked publication and
            // cancel check): the last park's, or an EARLIER park's if the task was resumed and parked
            // again before that tail ended (a wait, then a contended re-lock on the way out, is the common
            // shape). The block must not be recycled under any of them, so `handoff` counts tails in
            // flight and this waits for every one; a flag was measured to lose the second tail to the
            // first tail's clear. Bounded by those workers' dozen remaining instructions each.
            while unsafe atomic::load_i32(&mut unsafe (*co).handoff, 1) != 0 {
                sc_runtime::sc_rt_cpu_relax();
            }
            // Memberships go before the identity does: a source must not reach a recycled block.
            if unsafe (*co).memb.head != null {
                let hook = unsafe (*co).memb.hook;
                hook(&mut unsafe (*co).memb);
            }
            // The body has returned: no container of the task's `Stack` region is left.
            if unsafe (*co).stk != null {
                unsafe sc_runtime::sc_rt_stk_release((*co).stk);
                unsafe (*co).stk = null;
            }
            // Completion accounting BEFORE the block is recycled: an accepted cancellation that reaches
            // this point was reclaimed; publish Completed last so a registry scan never reads a half-done
            // retirement.
            if unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_ACCEPTED {
                unsafe atomic::store_i32(&mut unsafe (*co).cancel, CS_FINISHED, 2);
                unsafe atomic::store_u64(&mut unsafe (*w).cancelled, unsafe (*w).cancelled + 1, 0);
                if tracing() {
                    trace("task reclaimed", unsafe (*co).run.id);
                }
            }
            unsafe atomic::store_i32(&mut unsafe (*co).tstate, TS_COMPLETED, 2);
            free_coroutine(s, co);
            unsafe atomic::store_u64(&mut unsafe (*w).done, unsafe (*w).done + 1, 2); // Release: see `live_tasks`
        } else if unsafe (*co).commit_requeue != 0 {
            unsafe (*co).commit_requeue = 0;
            if !yq_push(w, r) {
                // This worker is hoarding yields: share them out again.
                inject(s, r);
            }
        } else {
            // Parked. Take the hand-off FIRST: arming the timer already publishes this coroutine, and a
            // deadline that has already passed lets another worker resume it, and park it again, rewriting
            // these very fields: before we get to them.
            let commit = unsafe (*co).commit_fn;
            let arg = unsafe (*co).commit_arg;
            let dl = unsafe (*co).deadline;
            let token = unsafe (*co).tm_token;
            // Own a hand-off tail before the task becomes visible to any waker: a worker that resumes
            // and completes this task waits for the count to reach zero before recycling the block, so the
            // tail below can never touch freed memory. A count, not a flag: another park's tail may still
            // be running (see the completion path).
            let _ = unsafe atomic::add_i32(&mut unsafe (*co).handoff, 1, 2);
            // Then arm its timer (if the wait was timed) and only last release the lock that kept its waker
            // out: by now its context is fully saved, so any waker may resume it.
            if dl != 0 {
                timer_lock_acquire(s);
                let wake_idx = arm_timer(s, co, dl);
                timer_lock_release(s);
                if wake_idx >= 0 {
                    wake_parked(s, wake_idx as usize);
                }
            }
            commit(arg);
            // Publish Parked for THIS park generation. The tag makes a late publication harmless: if a
            // waker already resumed the task (and it moved to another park), the compare fails and the
            // hand-off is over. On success, look at the cancellation flag AFTER the publication: paired
            // with request_cancel's Requested-store-then-phase-read, one side always sees the other, so a
            // request that lands during the hand-off window is never lost.
            if unsafe atomic::cas_u32(
                &mut unsafe (*co).park_phase,
                token | PH_SWITCHING,
                token | PH_PARKED,
                false,
                4,
                0,
            ) {
                if unsafe atomic::load_i32(&mut unsafe (*co).cancel, 4) == CS_REQUESTED {
                    if unsafe atomic::load_i32(&mut unsafe (*co).park_cancellable, 1) != 0 {
                        let wr = unsafe atomic::load_u32(&mut unsafe (*co).cancel_wake, 1);
                        if claim(co, token, wr) {
                            if tracing() {
                                trace("cancel wake won", unsafe (*co).run.id);
                            }
                            enqueue_runnable(s, co);
                        }
                    }
                }
            }
            // This tail is over. AcqRel, so the completer's acquire of the final zero synchronises with
            // every tail's decrement through the release sequence, not only the last one's.
            let _ = unsafe atomic::sub_i32(&mut unsafe (*co).handoff, 1, 3);
        }
    }
    // Tear down any per-worker I/O ring on this worker thread before widx goes.
    if unlikely(unsafe atomic::load_i32(&mut unsafe G_IO_HOOKS_ON, 1) != 0) {
        let exit_fn = unsafe G_IO_EXIT;
        exit_fn(me);
    }
    // Before widx goes: `free_coroutine` keys off it.
    stash_flush(s, w);
    if ctx_inline {
        unsafe sc_runtime::sc_rt_ctx_drop(sched_ctx);
    } else {
        unsafe sc_runtime::sc_rt_ctx_free(sched_ctx);
    }
    unsafe sc_runtime::sc_rt_widx_set(-1);
    return null;
}

// Release a scheduler whose workers have NOT started (construction failed): every lock, deque
// buffer and array in reverse order of construction.
fn release_unstarted(s: *mut Scheduler)
    requires Global::owns(s, sched_bytes(), CO_ALIGN)
    // `release_arrays` computes the arrays' sizes again, which only the record's invariant bounds.
    panics if true
{
    for i in 0..unsafe (*s).nw {
        unsafe (*((*s).deques + i)).buf.free();
    }
    release_arrays(s);
    unsafe (*s).workers.free();
    sched_free(s);
}

// The record's arrays: the timer storage, the idle mask, the parkers, the injection ring, the pool shards,
// and the workers.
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

// The most blocks one worker's stash holds: STASH_MAX, or an equal share of the budget with the shared
// lists when the budget is smaller, so every stash full and the shared lists full still fit it. 0 when
// the budget holds fewer blocks than there are workers plus one: every block then goes through the
// shared lists.
fn stash_cap(nw: usize) i32 {
    let per = unsafe G_POOL_BUDGET / block_bytes() / (nw + 1);
    return if per < STASH_MAX as usize {
        per as i32
    } else {
        STASH_MAX
    };
}

// How many blocks the shared lists may hold under the byte budget, once every worker's stash of at most
// `stash` blocks (which the budget also covers) is accounted for.
fn pool_cap(nw: usize, stash: i32) i32 {
    let n = unsafe G_POOL_BUDGET / block_bytes() - nw * stash as usize;
    if n > 2147483647 {
        return 2147483647;
    }
    return n as i32;
}

fn build_scheduler() *mut Scheduler
    panics if true
    ensures |r| Global::owns(r, sched_bytes(), CO_ALIGN)
{
    let mut g = Global {};
    let s = sched_alloc();
    // Resolved here, before any worker exists, so every later read of `G_SEED` happens-after this write.
    // Replay needs ONE worker: with a second one, stealing decides who runs next and the seed cannot.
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
    // Line-aligned: see Worker.pad for why the alignment matters.
    let deques = (unsafe g.alloc(array_bytes::<Worker>(nw), LINE)) as *mut Worker;
    let parkers = (unsafe g.alloc(array_bytes::<Parker>(nw), LINE)) as *mut Parker;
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
    // Every deque buffer is empty until built, so a failure below releases only what exists.
    for i in 0..nw {
        unsafe (*(deques + i)).buf = Vector::<*mut Runnable>::new();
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
        // Seed each victim-choice generator differently and never with zero, or xorshift stays at zero.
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
            pad: 0,
            done: 0,
            cancelled: 0,
            spawned: 0,
            id_next: 0,
            id_end: 0,
            st: SchedStats::zero(),
        };
    }
    // Before any worker exists, so every safepoint's read of the hook happens-after this write.
    unsafe __sc_set_preempt_hook(preempt_yield);
    unsafe __sc_set_cancel_hook(cancel_safepoint_tick);
    // Workers start last, so a failure before this point can release everything. A thread the OS refuses
    // after others started leaves those running: the pool keeps the workers it has (an unstarted worker's
    // deque stays empty and inert, its parker is never waited on) and says so; a pool with no worker at
    // all could never run a task, so that is fatal after releasing the whole construction.
    let mut started: usize = 0;
    let mut rc: i32 = 0;
    for i in 0..nw
        invariant Global::owns(s, sched_bytes(), CO_ALIGN) && started <= i
    {
        let mut h: *mut void = null;
        rc = unsafe sc_runtime::sc_rt_thread_create(&mut h, worker_main, unsafe (deques + i));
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

// The running pool, null when none: `G_SCHED` read after the acquire of `G_STATE`, for a caller that did not
// start the pool and may run while another thread builds it.
fn running() *mut Scheduler {
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 1) != 2 {
        return null;
    }
    return unsafe G_SCHED;
}

/// Start the pool if it is not running yet and return it. Thread-safe; `pub` for linkage.
pub fn ensure_started() *mut Scheduler {
    // `G_SCHED` is ordered by `G_STATE`, which the compiler cannot see: the winner of the CAS publishes the
    // pointer and THEN releases state 2, and every reader acquires state 2 before reading the pointer: so
    // the write happens-before every read of it. That handshake is what the `unsafe` here asserts.
    unsafe {
        let sp = (&mut G_STATE) as *mut i32; // order codes: 0 Relaxed, 1 Acquire, 2 Release, 4 SeqCst
        if unsafe atomic::load_i32(sp, 1) == 2 {
            return G_SCHED;
        }
        if unsafe atomic::cas_i32(sp, 0, 1, false, 4, 0) {
            G_STACK_SIZE = stack_size();
            reg_init();
            let s = build_scheduler();
            G_SCHED = s;
            unsafe atomic::store_i32(sp, 2, 2);
            return s;
        }
        // Being built: give the builder the CPU rather than spin against it. A builder that fails panics,
        // which ends the process, so the state always moves on.
        while unsafe atomic::load_i32(sp, 1) != 2 {
            sc_runtime::sc_rt_thread_yield();
        }
        return G_SCHED;
    }
}

/// The per-`F` trampoline: move the closure out of its heap box, free the box, and run it. `pub` for linkage.
pub unsafe fn job_entry<F: fn move()>(env: *mut void)
    requires Global::owns(env, sizeof(F), alignof(F))
{
    let pp = env as *mut F;
    let f = unsafe {
        pp[0]
    };
    let mut g = Global {};
    unsafe g.dealloc(env, sizeof(F), alignof(F));
    f();
}

/// The trampoline for a closure stored inline in the task record: move it out and run it; the storage is
/// the record's and needs no release. `pub` for linkage.
pub unsafe fn job_entry_inline<F: fn move()>(env: *mut void) {
    let pp = env as *mut F;
    let f = unsafe {
        pp[0]
    };
    f();
}

/// Spawn a coroutine running `entry(env)` on a fresh guard-paged stack. Non-generic so it (and the runtime
/// internals it touches) live in this TU; `pub` for linkage from the caller-monomorphized `submit`.
pub unsafe fn spawn_coroutine(entry: fn(*mut void) void, env: *mut void)
    requires pre_of(entry, env)
    panics if true
{
    spawn_coroutine_env(entry, env, null, 0);
}

// Prefault the top two pages of a freshly mapped or freshly reused stack so initial frames avoid
// minor page faults on first touch. Stacks grow downward from `stk + size`.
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

/// `spawn_coroutine` with the closure moved INTO the record: `inline_len` bytes at `inline_src` (at most
/// `ENV_INLINE`, 8-aligned) are copied into the block's own storage and `entry` receives their address, so
/// a reused block allocates nothing. The caller has given the bytes up (`submit` forgets its closure).
/// `pub` for linkage.
pub unsafe fn spawn_coroutine_env(entry: fn(*mut void) void, env: *mut void, inline_src: *const void, inline_len: usize)
    requires inline_len == 0 && pre_of(entry, env) || inline_len != 0 && pre_any(entry)
    panics if true
{
    let s = ensure_started();
    let w = my_worker(s);
    // A recycled block brings its stack and context with it; only a cold spawn pays for an mmap. Its park
    // generation comes with it too, and deliberately does not restart: a token left over from the block's
    // previous life must stay behind the current one, or it could claim the task now using the block.
    let mut co = take_block_w(s, w);
    let mut pst: u32 = 0;
    let mut reuse_slot: *mut TaskSlot = null;
    let mut reuse_done_state: u64 = 0;
    let fresh = co == null;
    if fresh {
        if sched_stats_on() && w != null {
            stat_bump(&mut unsafe (*w).st.block_allocs, 1);
        }
        co = co_alloc();
        let size = unsafe G_STACK_SIZE;
        let stk = unsafe sc_runtime::sc_rt_stack_alloc(size);
        if stk == null {
            // Nothing is published yet: release the block, then stop. The task has no executor otherwise.
            co_free(co);
            panic("scheduler: cannot map a guarded task stack");
        }
        prefault_stack_top(stk, size);
        // The context lives in the record where it fits: zeroed here, armed by the first worker to run
        // the task (`inited`). The fallback platforms keep a heap block.
        let mut ctx: *mut void = null;
        let cs = sc_runtime::sc_rt_ctx_inline_size();
        if cs != 0 && cs <= sizeof(Array<u64, 2>) {
            unsafe (*co).ctx_mem = Array::<u64, 2>::new();
            ctx = &mut unsafe (*co).ctx_mem[0];
        } else {
            ctx = unsafe sc_runtime::sc_rt_ctx_alloc();
            if ctx == null {
                unsafe sc_runtime::sc_rt_stack_free(stk, size);
                co_free(co);
                panic("scheduler: cannot allocate a task context");
            }
        }
        unsafe (*co).ctx = ctx;
        unsafe (*co).stack = stk;
        unsafe (*co).stack_size = size;
        unsafe (*co).slot = SLOT_NONE;
        unsafe (*co).theap = TH_NONE;
        unsafe (*co).wait_holder = 0;
        unsafe (*co).wait_aux_a = 0;
        unsafe (*co).wait_aux_b = 0;
        unsafe (*co).held_len = 0;
    } else {
        // Atomic: a waker that lost this block's last wake claim may still be finishing its compare
        // (a stale token, so it fails); the generation read here is the one the winner left.
        pst = unsafe atomic::load_u32(&mut unsafe (*co).park_state, 0);
        // The previous task's context state (Windows on arm64: its OS fiber) goes before the block is re-armed.
        unsafe sc_runtime::sc_rt_ctx_drop((*co).ctx);
        if unlikely(unsafe (*co).trimmed != 0) {
            unsafe sc_runtime::sc_rt_stack_reuse((*co).stack, (*co).stack_size);
            prefault_stack_top(unsafe (*co).stack, unsafe (*co).stack_size);
        }
        // Open the slot's next generation BEFORE the task fields are rewritten: lock-free atomic fetch-add
        // bumps gen and sets WRITING so any stale canceller fails immediately or drains before we write.
        if unsafe (*co).slot != SLOT_NONE {
            let sl = reg_slot(unsafe G_REG, (unsafe (*co).slot) as usize);
            reuse_done_state = slot_write_begin(sl);
            reuse_slot = sl;
        }
        if unlikely(deadlock_detect_on()) {
            unsafe (*co).wait_holder = 0;
            unsafe (*co).wait_aux_a = 0;
            unsafe (*co).wait_aux_b = 0;
            unsafe (*co).held_len = 0;
        }
    }
    // Only the fields a task needs are written: the inline storage is left alone (or copied into below)
    // rather than zeroed, so a spawn is a few stores.
    let mut envp = env;
    if inline_len != 0 {
        envp = &mut unsafe (*co).env_mem[0];
        let _ = unsafe cstring::memcpy(envp, inline_src, inline_len);
    }
    let tid = next_task_id_w(w);
    unsafe (*co).run = Runnable { next: null, entry: entry, env: envp, id: tid, kind: RK_COROUTINE, pad: 0 };
    unsafe (*co).done = 0;
    unsafe (*co).trimmed = 0;
    unsafe (*co).sched_ctx = null;
    unsafe (*co).commit_fn = commit_nop;
    unsafe (*co).commit_arg = null;
    unsafe (*co).commit_requeue = 0;
    unsafe (*co).inited = 0;
    unsafe atomic::store_u32(&mut unsafe (*co).park_state, pst, 0); // atomic: see the reuse read above
    unsafe (*co).deadline = 0;
    unsafe (*co).tm_token = 0;
    unsafe (*co).tstate = TS_RUNNABLE;
    unsafe (*co).cancel = CS_NONE;
    unsafe (*co).cancel_reason = CR_NONE;
    unsafe (*co).cancel_wake = 0;
    unsafe (*co).park_phase = pst & ~WR_MASK | PH_NOT_PARKING;
    unsafe (*co).park_cancellable = 0;
    unsafe (*co).cmask = 0;
    unsafe (*co).pmask = 0;
    unsafe (*co).wait_kind = WK_NONE;
    unsafe (*co).wait_obj = 0;
    unsafe (*co).scope_deadline = current_deadline();
    unsafe (*co).handoff = 0;
    unsafe (*co).unwound = 0;
    unsafe (*co).memb.head = null;
    unsafe (*co).stk = null;
    if fresh {
        if !reg_assign(co) {
            // Nothing is published yet: release the block, then stop.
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

/// Fill a caller-owned job header: `entry(env)` will run as a run-to-completion JOB, on a worker's own
/// stack, with no stack allocation and no context switch. A job must never block on a task-aware
/// primitive: it cannot park, so it would hold its worker, which is why `current()` reports null inside
/// one. The record is the caller's, so the runtime touches nothing of it after `entry` returns. `pub` for
/// linkage.
pub unsafe fn job_init(r: *mut Runnable, entry: fn(*mut void) void, env: *mut void) {
    unsafe r[0] = Runnable { next: null, entry: entry, env: env, id: 0, kind: RK_JOB, pad: 0 };
}

/// Submit `n` caller-owned job headers laid `stride` bytes apart from `first` (`job_init` filled them). One
/// id allocation for the batch; from a worker the jobs go onto its own deque (no lock, and the caller's
/// worker is the first to run them), from anywhere else onto the shared queue under one lock. `pub` for
/// linkage.
pub unsafe fn submit_jobs(first: *mut Runnable, stride: usize, n: usize) {
    if n == 0 {
        return;
    }
    let s = ensure_started();
    let base = unsafe atomic::add_u64(&mut unsafe G_NEXT_ID, n as u64, 0) + 1;
    let wi = sc_runtime::sc_rt_widx_get();
    let on_pool = wi >= 0 && wi as usize < unsafe (*s).nw;
    let do_trace = unlikely(tracing());
    if on_pool {
        let w = unsafe ((*s).deques + wi as usize);
        unsafe atomic::store_u64(&mut unsafe (*w).spawned, unsafe (*w).spawned + n as u64, 0);
        let t0 = unsafe atomic::load_usize(dq_tail(w), 0);
        let h = unsafe atomic::load_usize(dq_head(w), 1);
        let avail = DEQUE_CAP - (t0 - h);
        let push_n = if n < avail {
            n
        } else {
            avail
        };
        for i in 0..push_n {
            let r = (unsafe (first as *mut u8 + i * stride)) as *mut Runnable;
            unsafe (*r).id = base + i as u64;
            if do_trace {
                trace("spawn job", unsafe (*r).id);
            }
            slot_store(w, t0 + i, r);
        }
        if push_n > 0 {
            unsafe atomic::store_usize(dq_tail(w), t0 + push_n, 2); // Release: publishes the whole batch
            if sched_stats_on() {
                stat_bump(&mut unsafe (*w).st.pushes, push_n as u64);
            }
        }
        if push_n < n {
            if sched_stats_on() {
                stat_bump(&mut unsafe (*w).st.spills, (n - push_n) as u64);
            }
            let mut head: *mut Runnable = null;
            let mut tail: *mut Runnable = null;
            let mut chained: i32 = 0;
            for i in push_n..n {
                let r = (unsafe (first as *mut u8 + i * stride)) as *mut Runnable;
                unsafe (*r).id = base + i as u64;
                if do_trace {
                    trace("spawn job", unsafe (*r).id);
                }
                if tail == null {
                    head = r;
                } else {
                    unsafe (*tail).next = r;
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
    let _ = unsafe atomic::add_u64(&mut unsafe G_SPAWNED_EXT, n as u64, 0);
    let mut head: *mut Runnable = null;
    let mut tail: *mut Runnable = null;
    for i in 0..n {
        let r = (unsafe (first as *mut u8 + i * stride)) as *mut Runnable;
        unsafe (*r).id = base + i as u64;
        if do_trace {
            trace("spawn job", unsafe (*r).id);
        }
        if tail == null {
            head = r;
        } else {
            unsafe (*tail).next = r;
        }
        tail = r;
    }
    inject_chain(s, head, tail, n as i32);
}

/// Has shutdown stopped the runtime from accepting new tasks?
pub fn closed() bool {
    return unsafe atomic::load_i32(&mut unsafe G_CLOSED, 1) != 0;
}

/// Submit `f` to run on the pool as a detached coroutine. Starts the pool on first use. The `launch`
/// statement lowers to this.
///
/// The bound is the whole safety argument. `fn move` lets `f` own what it uses; `Send` stops anything
/// unsafe to move between threads (a raw pointer, or a struct holding one) from crossing, and `'static`
/// is what makes DETACHING sound: the task may outlive this call, so `f` may not capture a borrow of a
/// caller local (nor mutate a capture, which captures `&mut` into this frame). Move values in, or share
/// them through an `Arc`.
pub fn submit<F: fn move() + Send + 'static>(f: F) {
    if closed() {
        // Shutdown has stopped accepting tasks; `f` and its captures are freed here.
        return;
    }
    if sizeof(F) <= ENV_INLINE && alignof(F) <= 8 {
        // The closure moves into the task record: its bytes are copied there and given up here (the
        // trampoline owns them from now on), so a reused block costs no allocation.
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

/// The coroutine currently running on this worker, or null on a non-worker (e.g. the main) thread: and
/// also null inside a job, which has no context to park. A task-aware primitive checks this to decide
/// between parking a coroutine and blocking an OS thread.
pub fn current() *mut Coroutine {
    let t = (unsafe sc_runtime::sc_rt_tls_get()) as *mut Runnable;
    if t != null && unsafe (*t).kind != RK_COROUTINE {
        return null;
    }
    return t as *mut Coroutine;
}

/// The current task's membership list, or null off the pool (a plain thread or a job): what a
/// cancellation source registers into. Only the running task may use it.
pub fn current_membership() *mut Membership {
    let co = current();
    if co == null || unsafe (*co).slot == SLOT_NONE {
        return null;
    }
    return &mut unsafe (*co).memb;
}

/// Is this thread running a data-parallel job? Such a task cannot park, so a nested parallel call has to run
/// its chunks inline rather than submit and wait for them.
pub fn in_job() bool {
    let t = (unsafe sc_runtime::sc_rt_tls_get()) as *mut Runnable;
    return t != null && unsafe (*t).kind != RK_COROUTINE;
}

/// Open a new park and return its wake token. Call it (from inside the coroutine, under the lock guarding
/// the wait queue) before enqueueing a wait node, and store the token in that node: `wake` needs it, and it
/// is what makes a wakeup specific to one park. A node left behind by an expired timed wait keeps an old
/// token and is therefore inert, which is why a waiter may re-park (to re-take the lock) before it has
/// managed to unlink itself.
pub unsafe fn park_begin(co: *mut Coroutine) u32 {
    let p = &mut unsafe (*co).park_state;
    let t = (unsafe atomic::load_u32(p, 0) >> WR_BITS) + 1 << WR_BITS; // next generation, reason clear; wraps at width
    unsafe atomic::store_u32(p, t, 4); // SeqCst: a cancel claim reads this without holding the wait-queue lock
    unsafe atomic::store_u32(&mut unsafe (*co).park_phase, t | PH_PREPARING, 2);
    return t;
}

/// Suspend the current coroutine until woken, or until `deadline` (a `platform::now_ns()` value; 0 means
/// no timeout), and return the winning `WR_*` wake reason. Only valid from inside a coroutine
/// (`current() != null`).
///
/// The caller MUST, before calling: take a `park_begin` token, place a node carrying it on the primitive's
/// wait queue, and hold the lock guarding that queue: `commit(arg)` releases that lock once the context is
/// saved (`commit_nop`/`null` when there is none), which is what keeps a waker from resuming a coroutine
/// that is still switching out. On return the lock is NOT held; the caller must re-acquire it, call
/// `cancel_timer` if the wait was timed, unlink its node, and re-check its condition (or, on a cancel
/// reason, follow the wait cleanup contract: timer, lock, unlink, metadata, then `cancel_accept`).
///
/// `cancellable` opts the park into the cancellation wake. A cancel claim is possible only when it is set
/// AND the task's cancel mask is clear AND cleanup has not already started; the wait that sets it promises
/// that a `WR_CANCEL`/`WR_SHUTDOWN` return leaves no registration behind.
pub unsafe fn park_timed(token: u32, deadline: u64, commit: fn(*mut void) void, arg: *mut void, cancellable: bool) u32 {
    let co = current();
    if tracing() {
        trace(
            if deadline != 0 {
                "park (timed)"
            } else {
                "park"
            },
            unsafe (*co).run.id,
        );
    }
    let c = cancellable && unsafe (*co).cmask == 0 && unsafe atomic::load_i32(&mut unsafe (*co).cancel, 0) != CS_ACCEPTED;
    unsafe atomic::store_i32(
        &mut unsafe (*co).park_cancellable,
        if c {
            1
        } else {
            0
        },
        2,
    );
    let mut eff_dl = deadline;
    let mut drop_capped = false;
    if cancellable && unsafe (*co).cmask == 0 {
        let sd = unsafe (*co).scope_deadline;
        if sd != 0 && (eff_dl == 0 || sd < eff_dl) {
            eff_dl = sd;
        }
    }
    if unsafe (*co).cmask > 0 {
        let dms = drop_wait_ms();
        if dms > 0 {
            let cap_dl = deadline_after(dms.saturating_mul(1000000u64));
            if eff_dl == 0 || cap_dl < eff_dl {
                eff_dl = cap_dl;
                drop_capped = true;
            }
        }
    }
    unsafe (*co).commit_fn = commit;
    unsafe (*co).commit_arg = arg;
    unsafe (*co).deadline = eff_dl;
    unsafe (*co).tm_token = token;
    unsafe atomic::store_u32(&mut unsafe (*co).park_phase, token | PH_SWITCHING, 2);
    unsafe sc_runtime::sc_rt_ctx_switch((*co).ctx, (*co).sched_ctx);
    // Back: exactly one waker claimed `token`, and wrote its reason before the enqueue that ran us; so
    // the reason is stable until the next park_begin.
    let reason = unsafe atomic::load_u32(&mut unsafe (*co).park_state, 1) & WR_MASK;
    unsafe atomic::store_u32(&mut unsafe (*co).park_phase, token | PH_RESUMING, 0);
    unsafe atomic::store_i32(&mut unsafe (*co).park_cancellable, 0, 0);
    if drop_capped && reason == WR_TIMEOUT {
        eprintln(
            "super-c: task {} destructor wait exceeded SC_DROP_WAIT_MS ({} ms)",
            unsafe (*co).run.id,
            drop_wait_ms(),
        );
        stdlib::abort();
    }
    return reason;
}

/// `park_timed` with no deadline: park until woken, and return the winning wake reason.
pub unsafe fn park_current(token: u32, commit: fn(*mut void) void, arg: *mut void, cancellable: bool) u32 {
    return park_timed(token, 0, commit, arg, cancellable);
}

/// The current park is fully over: registrations removed, wait metadata cleared. Diagnostics only.
pub unsafe fn park_done(co: *mut Coroutine) {
    let t = unsafe atomic::load_u32(&mut unsafe (*co).park_state, 0) & ~WR_MASK;
    unsafe atomic::store_u32(&mut unsafe (*co).park_phase, t | PH_NOT_PARKING, 0);
}

/// Resume the park `token` identifies with a notify wake, and report whether this call is the one that did
/// it. Exactly one waker wins per park, so a notify racing a timeout can never enqueue a coroutine twice;
/// `false` means the wakeup was not consumed (the token is stale, or another waker got there first) and
/// should go to the next waiter. Safe to call while holding the primitive's wait-queue lock (it takes only
/// the scheduler's lock, always in that order).
pub unsafe fn wake(co: *mut Coroutine, token: u32) bool {
    return wake_as(co, token, WR_NOTIFY);
}

/// `wake`, claiming with an explicit `WR_*` reason (the reactor claims `WR_IO`, blocking completion claims
/// `WR_BLOCKING`). The parked task reads the reason back from `park_timed`.
pub unsafe fn wake_as(co: *mut Coroutine, token: u32, reason: u32) bool {
    if !claim(co, token, reason) {
        return false;
    }
    if tracing() {
        trace("wake", unsafe (*co).run.id);
    }
    enqueue_runnable(unsafe G_SCHED, co);
    return true;
}

/// The claim half of `wake_as` alone: take the park `token` with `reason` and report whether this call won
/// it, without making the task runnable. A waker that resumes many tasks at once claims each, links the
/// winners through `run.next`, and hands the chain to `run_claimed` in one scheduler operation. A claimed
/// task cannot run, be woken again or complete until that chain is submitted.
pub unsafe fn claim_wake(co: *mut Coroutine, token: u32, reason: u32) bool {
    return claim(co, token, reason);
}

/// Make a chain of `claim_wake` winners (`head` to `tail` through `run.next`, `n` long) runnable under one
/// injection lock, then wake a worker per task (`inject_chain`). From a worker thread a single task takes
/// that worker's own deque instead.
pub unsafe fn run_claimed(head: *mut Coroutine, tail: *mut Coroutine, n: i32) {
    let s = unsafe G_SCHED;
    let mut co = head;
    let mut left = n;
    while left > 0 {
        unsafe atomic::store_i32(&mut unsafe (*co).tstate, TS_RUNNABLE, 0);
        if tracing() {
            trace("wake", unsafe (*co).run.id);
        }
        co = (unsafe (*co).run.next) as *mut Coroutine;
        left = left - 1;
    }
    if n == 1 {
        enqueue_run(s, head as *mut Runnable);
        return;
    }
    inject_chain(s, head as *mut Runnable, tail as *mut Runnable, n);
}

/// Drop `co`'s pending timer, if its wait was timed and it was woken before the deadline. Call after every
/// `park_until` with a deadline, before the coroutine can park again: a stale timer entry would otherwise
/// resume a running coroutine.
pub unsafe fn cancel_timer(co: *mut Coroutine) {
    if likely(unsafe atomic::load_i32(&mut unsafe (*co).theap, 1) == TH_NONE) {
        return;
    }
    let s = unsafe G_SCHED;
    if s == null {
        return;
    }
    timer_lock_acquire(s);
    disarm_timer(s, co);
    timer_lock_release(s);
}

// --- cancellation --------------------------------------------------------------------------------------.

/// Request cancellation of the task `key` names, with a `CR_*` reason. Idempotent: the first request's
/// reason is retained and later requests change nothing. Reports whether the key still named a live task.
/// Delivery is cooperative: a task parked in a cancellable wait is woken through the single-winner park
/// claim; a running (or non-cancellably parked) task observes the request at its next cancellation point.
pub fn request_cancel(key: TaskKey, reason: u32) bool {
    return request_cancel_wake(key, reason, WR_CANCEL);
}

// `request_cancel` with an explicit claim reason: shutdown claims with `WR_SHUTDOWN`.
fn request_cancel_wake(key: TaskKey, reason: u32, wr: u32) bool {
    let r = reg_load();
    if key.slot == SLOT_NONE || r == null {
        return false;
    }
    if key.slot as usize >= unsafe atomic::load_usize(&mut unsafe (*r).len, 1) {
        return false;
    }
    let sl = reg_slot(r, key.slot as usize);
    // Lock-free generation check + shared reader hold: a stale key returns false with zero atomic writes;
    // a matching key holds the slot against concurrent block reuse until `request_cancel_co` completes.
    if !slot_read_lock_gen(sl, key.gen) {
        return false;
    }
    let co = unsafe (*sl).co;
    let live = co != null && unsafe atomic::load_i32(&mut unsafe (*co).tstate, 1) != TS_COMPLETED;
    if live {
        request_cancel_co(co, reason, wr);
    }
    slot_read_unlock(sl);
    return live;
}

// The request core, given the coroutine itself. `wr` is the wake reason a park claim will carry.
fn request_cancel_co(co: *mut Coroutine, reason: u32, wr: u32) {
    let _ = unsafe atomic::cas_u32(&mut unsafe (*co).cancel_reason, CR_NONE, reason, false, 4, 0);
    let _ = unsafe atomic::cas_u32(&mut unsafe (*co).cancel_wake, 0, wr, false, 4, 0);
    if !unsafe atomic::cas_i32(&mut unsafe (*co).cancel, CS_NONE, CS_REQUESTED, false, 4, 0) {
        // Already requested, accepted or finished.
        return;
    }
    if tracing() {
        trace("cancel requested", unsafe (*co).run.id);
    }
    cancel_nudge(co);
}

// Try to win the task's current park with the cancel wake. Failing is fine: the Requested flag is sticky,
// the park hand-off re-checks it after publishing Parked, and every cancellation point observes it, so a
// request can be delayed but never lost. The retry bound is real: each retry means the task completed a
// park transition under us, and after 64 of them the flag alone is the delivery.
fn cancel_nudge(co: *mut Coroutine) {
    let mut looks: i32 = 0;
    while looks < 64 {
        looks = looks + 1;
        let ps = unsafe atomic::load_u32(&mut unsafe (*co).park_state, 4);
        if (ps & WR_MASK) != 0 {
            if tracing() {
                trace("cancel wake lost to another waker", unsafe (*co).run.id);
            }
            // This park already has a winner; the wait exit observes the flag.
            return;
        }
        let ph = unsafe atomic::load_u32(&mut unsafe (*co).park_phase, 4);
        if ph == (ps | PH_PARKED) {
            if unsafe atomic::load_i32(&mut unsafe (*co).park_cancellable, 1) == 0 {
                // A masked or non-cancellable wait: report it, never force it.
                return;
            }
            let wr = unsafe atomic::load_u32(&mut unsafe (*co).cancel_wake, 1);
            if claim(co, ps, wr) {
                if tracing() {
                    trace("cancel wake won", unsafe (*co).run.id);
                }
                enqueue_runnable(unsafe G_SCHED, co);
                return;
            }
            // Lost the claim race: re-read who won.
            continue;
        }
        if ph >> WR_BITS != ps >> WR_BITS {
            // A park transition is in flight: look again.
            continue;
        }
        // Not parked: the next cancellation point or park commit sees the flag.
        return;
    }
}

/// Is a cancellation request pending (not yet accepted) for the current task?
pub fn cancel_requested() bool {
    let co = current();
    if co == null {
        return false;
    }
    return unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_REQUESTED;
}

/// Has the current task accepted cancellation? From acceptance to completion the task is in cleanup:
/// every wait it enters parks non-cancellably, and its callers must unwind rather than continue.
pub fn cancelling() bool {
    let co = current();
    if co == null {
        return false;
    }
    return unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_ACCEPTED;
}

/// Accept a pending cancellation for the current task. The wait cleanup contract calls this LAST: after
/// the timer is cancelled, registrations are unlinked, guards are settled and wait metadata is cleared.
/// Idempotent. `pub` for the task-aware primitives; user code uses `cancel_point`.
pub fn cancel_accept() {
    let co = current();
    if co == null {
        return;
    }
    if unsafe atomic::cas_i32(&mut unsafe (*co).cancel, CS_REQUESTED, CS_ACCEPTED, false, 4, 0) {
        if tracing() {
            trace("cleanup begin", unsafe (*co).run.id);
        }
    }
}

/// Accept a request after a cancellable wait has removed every external registration. Returns true when
/// cleanup must start. This also covers a request that arrived during `Resuming` after another wake reason
/// won the park token.
pub fn cancel_after_wait(cancellable: bool) bool {
    if !cancellable {
        return false;
    }
    let co = current();
    if co == null || unsafe (*co).cmask != 0 {
        return false;
    }
    if unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_REQUESTED {
        cancel_accept();
    }
    return unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_ACCEPTED;
}

/// The compiled cancellation-edge probe, inserted by the compiler after a call that can reach
/// cancellation acceptance; user code never calls it. Returns:
///   0: continue normally (no accepted cancellation, or off a task, or masked).
///   1: the callee itself returned through its cancellation ladder: its result is POISON (a zero
///        the callee never constructed) and must be abandoned, never freed.
///   2: the callee returned a real value but the task has accepted cancellation: the caller must
///        take ownership of the result (its cleanup frees it) and unwind.
pub fn cancel_probe() i32 {
    // A PURE read: the backend may evaluate a probe more than once per check, so the poison flag is
    // consumed by `cancel_ladder_begin`, never here.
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
    if unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_ACCEPTED {
        return 2;
    }
    return 0;
}

/// Open a compiled cancellation ladder: consume the callee's poison flag and MASK cleanup from here
/// (a wait inside a defer or a destructor parks non-cancellably and no nested edge fires).
/// Compiler-inserted; never call it.
pub fn cancel_ladder_begin() {
    let co = current();
    if co == null {
        return;
    }
    unsafe (*co).unwound = 0;
    // The depth of nested ladders and masks, bounded by the stack: it never wraps.
    unsafe (*co).cmask = unsafe (*co).cmask.wrapping_add(1);
}

/// Close a compiled cancellation ladder: lift the cleanup mask and hand the edge to the caller (its
/// probe reads the returned value as poison). Compiler-inserted; never call it.
pub fn cancel_ladder_end() {
    let co = current();
    if co == null {
        return;
    }
    unsafe (*co).cmask = unsafe (*co).cmask.wrapping_sub(1);
    unsafe (*co).unwound = 1;
}

// The combined safepoint's cancellation tick (rt_c's `__sc_cancel_tick`): `cancel_point` behind
// the C hook ABI. Runs on a safepoint's cold half only.
fn cancel_safepoint_tick() i32 {
    if cancel_point() {
        return 1;
    }
    return 0;
}

/// An explicit cancellation point. Accepts a pending request when the task is unmasked, and reports
/// whether the task is cancelling: a `true` return means the caller must stop its work and return
/// through its cleanup.
pub fn cancel_point() bool {
    let co = current();
    if co == null {
        return false;
    }
    if unsafe (*co).cmask != 0 {
        return false;
    }
    if unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_REQUESTED {
        cancel_accept();
    }
    return unsafe atomic::load_i32(&mut unsafe (*co).cancel, 1) == CS_ACCEPTED;
}

/// Enter a cancellation-masked region: parks inside it are never claimed by a cancel wake and
/// `cancel_point` is inert. Foreign and otherwise non-cancellable calls run under a mask. Re-entrant.
pub fn cancel_mask_enter() {
    let co = current();
    if co == null {
        return;
    }
    unsafe (*co).cmask = unsafe (*co).cmask.wrapping_add(1);
}

/// Leave a cancellation-masked region. A pending request is then observed at the next cancellation point.
pub fn cancel_mask_exit() {
    let co = current();
    if co == null {
        return;
    }
    // A panic, not an assert: demanded std code must not embed source paths (the fixpoint compares
    // emissions whose std roots differ).
    if unsafe (*co).cmask <= 0 {
        panic("cancel_mask_exit without a matching cancel_mask_enter");
    }
    unsafe (*co).cmask = unsafe (*co).cmask.wrapping_sub(1);
}

/// Enter a preemption-masked region: the loop safepoints inside it never yield the worker, while the
/// task's own waits still park it. A task that holds memory it took for this region (a scratch) then
/// keeps the worker until it gives the memory back, so a worker holds one such task's memory at a time,
/// not one per task preempted mid-region. Re-entrant.
pub fn preempt_mask_enter() {
    let co = current();
    if co == null {
        return;
    }
    unsafe (*co).pmask = unsafe (*co).pmask + 1;
}

/// Leave a preemption-masked region.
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

/// Current task's stable ID, or 0 when called off a coroutine (plain thread or job).
pub fn current_task_id() u64 {
    let co = current();
    if co == null {
        return 0;
    }
    return unsafe (*co).run.id;
}

/// Record a lock acquired by the current coroutine for deadlock cycle attribution.
pub fn lock_note_acquire(addr: usize) {
    let co = current();
    if co == null || addr == 0 {
        return;
    }
    let n = (unsafe (*co).held_len) as usize;
    if n < HELD_LOCKS_MAX {
        unsafe atomic::store_usize(&mut unsafe (*co).held_locks[n], addr, 0);
        unsafe atomic::store_u32(&mut unsafe (*co).held_len, (n + 1) as u32, 2);
    }
}

/// Remove a lock released by the current coroutine.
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
            // Shift down (usually k == n - 1 for LIFO unlock).
            let mut j = k;
            while j + 1 < n {
                let nxt = unsafe (*co).held_locks[j + 1];
                unsafe atomic::store_usize(&mut unsafe (*co).held_locks[j], nxt, 0);
                j += 1;
            }
            unsafe atomic::store_u32(&mut unsafe (*co).held_len, (n - 1) as u32, 2);
            return;
        }
    }
}

/// Record what `co` is about to wait on, for diagnostics and deadlock detection.
pub unsafe fn wait_note_co(co: *mut Coroutine, kind: i32, obj: usize) {
    unsafe atomic::store_usize(&mut unsafe (*co).wait_obj, obj, 0);
    unsafe atomic::store_i32(&mut unsafe (*co).wait_kind, kind, 2);
}

/// Record wait metadata plus optional owning task ID and resource counts on a known `co`.
pub unsafe fn wait_note_ex_co(co: *mut Coroutine, kind: i32, obj: usize, holder: u64, aux_a: u64, aux_b: u64) {
    if unlikely(deadlock_detect_on() || holder != 0 || aux_a != 0 || aux_b != 0) {
        unsafe atomic::store_u64(&mut unsafe (*co).wait_holder, holder, 0);
        unsafe atomic::store_u64(&mut unsafe (*co).wait_aux_a, aux_a, 0);
        unsafe atomic::store_u64(&mut unsafe (*co).wait_aux_b, aux_b, 0);
    }
    unsafe atomic::store_usize(&mut unsafe (*co).wait_obj, obj, 0);
    unsafe atomic::store_i32(&mut unsafe (*co).wait_kind, kind, 2);
}

/// Clear `co`'s wait record.
pub unsafe fn wait_clear_co(co: *mut Coroutine) {
    unsafe atomic::store_i32(&mut unsafe (*co).wait_kind, WK_NONE, 0);
    unsafe atomic::store_usize(&mut unsafe (*co).wait_obj, 0, 0);
    if unlikely(deadlock_detect_on()) {
        unsafe atomic::store_u64(&mut unsafe (*co).wait_holder, 0, 0);
        unsafe atomic::store_u64(&mut unsafe (*co).wait_aux_a, 0, 0);
        unsafe atomic::store_u64(&mut unsafe (*co).wait_aux_b, 0, 0);
    }
}

/// Record what the current task is about to wait on, for diagnostics and deadlock detection.
pub fn wait_note(kind: i32, obj: usize) {
    let co = current();
    if co == null {
        return;
    }
    unsafe wait_note_co(co, kind, obj);
}

/// Record wait metadata plus optional owning task ID and resource counts (e.g. channel senders/receivers).
pub fn wait_note_ex(kind: i32, obj: usize, holder: u64, aux_a: u64, aux_b: u64) {
    let co = current();
    if co == null {
        return;
    }
    unsafe wait_note_ex_co(co, kind, obj, holder, aux_a, aux_b);
}

/// Clear the current task's wait record (step 6 of the wait cleanup contract: metadata is cleared before
/// cancellation propagates).
pub fn wait_clear() {
    let co = current();
    if co == null {
        return;
    }
    unsafe wait_clear_co(co);
}

/// Completions that were accepted cancellations (the task was reclaimed rather than finishing normally).
pub fn cancelled_tasks() usize {
    let mut n = unsafe atomic::load_u64(&mut unsafe G_CANCELLED_BASE, 1);
    let s = running();
    if s != null {
        for i in 0..unsafe (*s).nw {
            n = n + unsafe atomic::load_u64(&mut unsafe (*((*s).deques + i)).cancelled, 1);
        }
    }
    return n as usize;
}

/// The deadline `ns` from now, saturated: a duration that would wrap the clock waits for ever (a wrapped
/// value would be a deadline in the past, and the wait would return at once). Every timed wait's deadline
/// comes through here or `time::deadline_in`, which applies the same rule.
pub fn deadline_after(ns: u64) u64 {
    return platform::now_ns().saturating_add(ns);
}

/// Suspend for `ns` nanoseconds. A coroutine parks on the scheduler's timer heap, so its worker keeps
/// running other tasks; any other thread sleeps outright. `std::time::sleep` is the friendly form.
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
        // A plain thread about to stop making progress is exactly when replay mode must hand the pool the
        // CPU: without this the gate stays shut, whatever the sleeper waits for never runs, and a timed
        // wait times out: a program that behaves differently under replay, which defeats the point.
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
    let token = unsafe park_begin(co); // on no wait queue: the timer and a cancel are the only wakers
    let _ = unsafe park_timed(token, dl, commit_nop, null, true);
    unsafe cancel_timer(co);
    wait_clear();
    unsafe park_done(co);
    let _ = cancel_after_wait(true);
}

/// The id of the task running on this thread, or 0 on a plain thread. Ids are unique for the process and
/// are what a panic inside a coroutine reports, so a diagnostic can name the task rather than the process.
pub fn current_id() u64 {
    let t = (unsafe sc_runtime::sc_rt_tls_get()) as *mut Coroutine;
    if t == null {
        return 0;
    }
    return unsafe (*t).run.id;
}

/// Tasks created so far (coroutines and data-parallel jobs alike): the off-pool count plus every
/// worker's own. Exact when the pool is quiescent; while tasks are being created the sum lags by the
/// spawns that land after their worker's counter was read.
pub fn spawned_tasks() usize {
    let mut n = unsafe atomic::load_u64(&mut unsafe G_SPAWNED_EXT, 1) + unsafe atomic::load_u64(
        &mut unsafe G_SPAWNED_BASE,
        1,
    );
    let s = running();
    if s != null {
        for i in 0..unsafe (*s).nw {
            n = n + unsafe atomic::load_u64(&mut unsafe (*((*s).deques + i)).spawned, 1);
        }
    }
    return n as usize;
}

/// Tasks that have run to completion: the sum of the workers' counters (every completion happens on a
/// worker). Exact when quiescent, never ahead of the truth otherwise.
pub fn completed_tasks() usize {
    let mut n = unsafe atomic::load_u64(&mut unsafe G_DONE_BASE, 1);
    let s = running();
    if s != null {
        for i in 0..unsafe (*s).nw {
            n = n + unsafe atomic::load_u64(&mut unsafe (*((*s).deques + i)).done, 1);
        }
    }
    return n as usize;
}

/// The scheduler counters summed over every worker (and the off-pool events). All zero unless the
/// runtime was built with `sched_stats_on()` true.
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

// `t += w`, field by field.
// The counters of `SchedStats`, all `u64`: a record is read and folded as that many words.
const STAT_WORDS: usize = sizeof(SchedStats) / sizeof(u64);

// `t += w`, word by word: `w`'s words read atomically, as their owner (a running worker, an off-pool
// submitter) may add to them meanwhile.
fn stats_add(t: &mut SchedStats, w: &SchedStats) {
    let tp = (t as *mut SchedStats) as *mut u64;
    let wp = (w as *const SchedStats) as *const u64;
    for i in 0..STAT_WORDS {
        unsafe tp[i] = unsafe tp[i] + unsafe atomic::load_u64(wp + i, 0);
    }
}

// Add `n` to counter `p` of the calling worker's own record: the owner alone writes it, a reader of the
// totals (`sched_stats`) reads it at any time.
fn stat_bump(p: *mut u64, n: u64) {
    unsafe atomic::store_u64(p, unsafe *p + n, 0);
}

// A dying worker's counters go into the process-lifetime block (only ever called at pool destruction, with
// no worker running): atomically, as off-pool submitters add to its `wakes` and `sched_stats` reads it.
fn stats_fold(w: &mut SchedStats) {
    let ext = ((&mut unsafe G_STATS_EXT) as *mut SchedStats) as *mut u64;
    let wp = (w as *mut SchedStats) as *mut u64;
    for i in 0..STAT_WORDS {
        let _ = unsafe atomic::add_u64(ext + i, unsafe wp[i], 0);
    }
}

/// Tasks created but not finished: still runnable, running, or parked. Zero after every launched task has
/// been awaited, which is the precondition `shutdown` documents, and what it checks.
///
/// Completions are read FIRST: a task counts its spawn before it can run, and a worker publishes its
/// completion count with Release, so every completion this read sees has its spawn in the later read.
/// While tasks run the result can only be high, which keeps `try_shutdown` from destroying the pool
/// under a live task. The other order could see a completion whose spawn it missed and go below zero.
pub fn live_tasks() usize {
    let done = completed_tasks();
    return spawned_tasks() - done;
}

/// Bytes the task-block cache retains for reuse: every recycled block (a `Coroutine`, its context, its
/// stack mapping and guard page) that no task holds, on the shared lists and in every worker's stash.
/// Mapped bytes, not resident ones: an idle pool gives the pages of its cached stacks back (`pool_trim`),
/// so the resident share is what `platform::stack_bytes` and the process's resident set show. Zero when
/// the pool is not running. Always within `set_pool_budget`.
pub fn pool_retained_bytes() usize {
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 1) != 2 {
        return 0;
    }
    let s = unsafe G_SCHED;
    let mut n: i32 = 0;
    let base = unsafe (*s).shards;
    for k in 0..POOL_SHARDS {
        let sl = unsafe atomic::load_i32(&mut unsafe (*(base + k)).len, 1);
        if sl > 0 {
            n = n + sl;
        }
    }
    for i in 0..unsafe (*s).nw {
        let k = unsafe atomic::load_i32(&mut unsafe (*((*s).deques + i)).blen, 0);
        if k > 0 {
            n = n + k;
        }
    }
    return n as usize * block_bytes();
}

/// The byte budget of the task-block cache (default 256 MiB of mappings): the most the shared lists and
/// the per-worker stashes retain between bursts. Set it before the pool starts (a later call is ignored,
/// like `set_worker_count`); 0 restores the default. Live tasks keep their blocks whatever the budget.
pub fn set_pool_budget(bytes: usize) {
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 1) == 2 {
        return;
    }
    unsafe G_POOL_BUDGET = if bytes == 0 {
        POOL_BUDGET_DEFAULT
    } else {
        bytes
    };
}

/// The byte budget in force.
pub fn pool_budget() usize {
    return unsafe G_POOL_BUDGET;
}

/// Set the per-coroutine stack size, in bytes, before the pool starts (a later call is ignored, like
/// `set_worker_count`). The stack is RESERVED, not consumed (pages arrive as the task uses them) so this
/// buys depth for deeply recursive tasks rather than costing memory for shallow ones. Rounded up to 64 KiB;
/// 0 restores the default.
pub fn set_stack_size(bytes: usize) {
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 1) == 2 {
        // The running pool's stacks are already allocated.
        return;
    }
    if bytes == 0 {
        unsafe G_STACK_SIZE = 0;
        return;
    }
    let unit: usize = 65536;
    unsafe G_STACK_SIZE = (bytes + unit - 1) / unit * unit;
}

/// The per-task stack size in bytes: the one `set_stack_size` set, else the default. The running pool's
/// tasks use it.
pub fn stack_size() usize {
    if unsafe G_STACK_SIZE != 0 {
        return unsafe G_STACK_SIZE;
    }
    return STACK_SIZE_DEFAULT;
}

/// Fix the pool's worker-thread count. Must be called before the first `launch` (the pool is built on
/// demand and never resized); `0` restores the default of one worker per CPU. Setting it to 1 makes
/// scheduling deterministic, which is what concurrency tests want.
pub fn set_worker_count(n: usize) {
    unsafe G_NWORKERS = n;
}

/// Turn on deterministic replay: one worker, and every preemption point decided by `seed` alone. Two runs of
/// the same binary with the same seed take the same interleaving, so a race caught once can be re-run instead
/// of chased; a different seed takes a different one, so seeds are also how the interleaving space is swept.
/// A seed of 0 turns the mode off. Must be called before the pool starts, and it overrides
/// `set_worker_count`.
///
/// What it does NOT make deterministic: the wall clock (`sleep`, timed waits), the reactor's I/O readiness,
/// the `@blocking` pool, and OS threads from `thread::spawn`. Those are concurrent with the worker rather
/// than scheduled by it, so a program that depends on them replays only as far as they agree.
pub fn set_deterministic(seed: u64) {
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 1) == 2 {
        // The pool is already running with whatever it resolved at build time.
        return;
    }
    unsafe G_SEED = seed;
}

/// The replay seed in force, or 0 when the scheduler is running normally.
pub fn deterministic_seed() u64 {
    return unsafe G_SEED;
}

// The seed the pool will run with. `SC_TASK_SEED` (or `SC_SCHED_SEED`) is read only when the program set
// none itself, which is what lets a race found in a shipped binary be replayed without rebuilding it.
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

/// How many worker threads the pool has (or will have): once it runs, the threads that actually started
/// (fewer than asked when the OS refused one); before that the configured count, else one per CPU. What
/// the data-parallel API divides its work by.
pub fn worker_count() usize {
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 1) == 2 {
        return unsafe (*G_SCHED).workers.len();
    }
    if unsafe G_NWORKERS > 0 {
        return unsafe G_NWORKERS;
    }
    return platform::ncpu();
}

// What a compiler-emitted safepoint calls. The scheduler cannot take a worker back from a task that never
// blocks, so a compute-bound coroutine would otherwise starve everything queued behind it. Yielding is only
// worth its context switch when there IS something else to run, and both checks are lock-free: this runs on
// every 2048th loop backedge of a function (the emitted `__sc_spc` countdown).
fn preempt_yield() {
    let co = current();
    if co == null {
        // A plain thread, or a job: neither can park.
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
    // The yield queue counts as runnable work. Leaving it out stops preemption dead once every task on this
    // worker has yielded once: they all sit there, the ring reads empty, and the task holding the CPU is
    // never asked to give it up again.
    let wp = unsafe ((*s).deques + wi as usize);
    if unsafe atomic::load_usize(&mut unsafe (*wp).runnext, 0) == 0 && unsafe atomic::load_usize(dq_head(wp), 0) == unsafe atomic::load_usize(
        dq_tail(wp),
        0,
    ) && unsafe (*wp).ylen == 0 && unsafe atomic::load_i32(&mut unsafe (*s).inj_len, 0) == 0 {
        return;
    }
    // Replay mode: the seed, not the timing, says whether this safepoint switches. The generator is plain
    // (not atomic) because deterministic mode runs exactly one worker and only that worker reaches here:
    // a plain thread and a `@blocking` job both left above, having no coroutine to park.
    if unsafe G_SEED != 0 {
        let x = det_next();
        if (x >> 33 & 3) == 0 {
            // This seed leaves the task running here.
            return;
        }
    }
    yield_now();
}

/// Cooperatively yield: reschedule the current coroutine behind the others. A no-op off a worker thread.
pub fn yield_now() {
    let co = current();
    if co == null {
        return;
    }
    let t = unsafe park_begin(co); // retire the current token: nothing may wake a coroutine the worker requeues
    unsafe (*co).commit_requeue = 1;
    unsafe sc_runtime::sc_rt_ctx_switch((*co).ctx, (*co).sched_ctx);
    unsafe atomic::store_u32(&mut unsafe (*co).park_phase, t | PH_NOT_PARKING, 0); // a yield is not a park
}

/// The default `shutdown` grace period: how long cancelled tasks get to run their cleanup.
pub const SHUTDOWN_GRACE_NS: u64 = 1000000000;

/// Bounded-shutdown policy for `try_shutdown`.
pub struct ShutdownOptions {
    pub grace_ns: u64, // how long to wait for cancelled tasks to finish cleanup
    pub report_unresponsive: bool, // print a stable per-task report for what did not finish
    pub abort_on_unresponsive: bool, // abort the process instead of returning an unresponsive result
}

/// What a shutdown attempt achieved. `unresponsive > 0` means the runtime was NOT destroyed: those tasks
/// keep their stacks, and the caller may wait longer, report, or terminate the process.
pub struct ShutdownResult {
    pub completed: usize,
    pub cancelled: usize,
    pub unresponsive: usize,
}

extend ShutdownOptions {
    /// The `shutdown()` defaults, minus the abort: default grace, report unresponsive tasks, return.
    pub const fn defaults() ShutdownOptions {
        return ShutdownOptions { grace_ns: SHUTDOWN_GRACE_NS, report_unresponsive: true, abort_on_unresponsive: false };
    }
}

// A stable name for a wait kind, for the unresponsive-task report.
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

// True when every worker except `me` has its idle bit set.
fn all_other_idle(s: *mut Scheduler, me: usize) bool {
    let nw = unsafe (*s).nw;
    for i in 0..nw {
        if i == me {
            continue;
        }
        let word = unsafe atomic::load_u64(unsafe ((*s).idle.as_ptr() + i / 64), 4);
        if (word & 1u64 << (i % 64) as u64) == 0 {
            return false;
        }
    }
    return true;
}

// Analyze `tasks` (sorted by ID) for a directed wait-for cycle, or (when `allow_quiescent`) an
// all-parked quiescent deadlock with no external wake source.
fn find_deadlock_in(tasks: &mut Vector<TaskInfo>, allow_quiescent: bool) Option<String> {
    let n = tasks.len();
    if n == 0 {
        return None;
    }
    tasks.sort_by_key(|t: &TaskInfo| t.id);
    // Build wait-for edges: `edge[i]` is the index in `tasks` that task `i` waits on, or -1.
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
    // 3-color DFS (0 = unvisited, 1 = on path, 2 = done) for a directed cycle.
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
                // Found cycle starting at `u` inside `path`.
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
    if !allow_quiescent {
        return None;
    }
    // Honest fallback: every live task is parked on an internal primitive (no I/O, sleep, or blocking pool).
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

/// Inspect live tasks and return a formatted deadlock report if a wait cycle exists or every live task is
/// parked with zero armed timers and no external wake source.
pub fn deadlock_report() Option<String> {
    let s = running();
    let mut tasks = Vector::<TaskInfo>::new();
    task_snapshot(&mut tasks);
    let no_timers = s == null || unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 1) == 0;
    return find_deadlock_in(&mut tasks, no_timers);
}

fn deadlock_check_and_abort(s: *mut Scheduler) {
    if unsafe atomic::load_i32(&mut unsafe (*s).timer_len, 1) != 0 {
        return;
    }
    let mut tasks = Vector::<TaskInfo>::new();
    task_snapshot(&mut tasks);
    let ext = unsafe atomic::load_i32(&mut unsafe G_EXT_WAITERS, 1) > 0;
    if let Some(msg) = find_deadlock_in(&mut tasks, ext) {
        eprint("{}", &msg);
        stdlib::abort();
    }
}

// One stable line per unresponsive task, in ascending task-ID order (never worker completion order).
fn report_unresponsive(tasks: &mut Vector<TaskInfo>) {
    if let Some(msg) = find_deadlock_in(tasks, false) {
        eprint("{}", &msg);
    }
    // By task ID, in O(n log n): the report can hold every registry slot. IDs are unique, so an unstable
    // sort gives the one stable order.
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
        // State and phase say WHERE it is stuck: a body that returned (done) with hand-off tails still
        // counted is a completion waiting on another worker's park tail; a parked phase with no wait kind
        // is a park that lost its record; runnable is a task nobody ran.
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

// Tear the pool down: drain the workers, join them, and free every scheduler structure. Callable only
// once every task has completed: nothing may still refer to a task stack or the scheduler.
fn destroy_pool(sp: *mut i32)
    panics if true
{
    // The pointer is gone before the state says a new pool may be built, and both are before submissions
    // reopen. A submitter that sees the runtime open then either starts a fresh pool or waits for one, and
    // a pool built meanwhile is never overwritten by this null.
    let s = unsafe G_SCHED;
    unsafe G_SCHED = null;
    timer_lock_acquire(s);
    unsafe atomic::store_i32(&mut unsafe (*s).shutting_down, 1, 2); // atomic: a parking worker reads it lock-free
    timer_lock_release(s);
    // Every worker has its own condvar now, so shutting down means waking each in turn rather than one
    // broadcast. Unconditional: a worker not parked will see `shutting_down` on its next look anyway.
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
            // A worker that cannot be joined may still touch the scheduler: it cannot be freed.
            panic("scheduler: cannot join a worker thread at shutdown");
        }
    }
    unsafe (*s).workers.free();
    // The workers are gone: their counters carry over into the process-lifetime totals.
    for i in 0..unsafe (*s).nw
        invariant s == null || Global::owns(s, sched_bytes(), CO_ALIGN)
    {
        let w = unsafe ((*s).deques + i);
        let _ = unsafe atomic::add_u64(
            &mut unsafe G_SPAWNED_BASE,
            unsafe atomic::load_u64(&mut unsafe (*w).spawned, 1),
            0,
        );
        let _ = unsafe atomic::add_u64(&mut unsafe G_DONE_BASE, unsafe atomic::load_u64(&mut unsafe (*w).done, 1), 0);
        let _ = unsafe atomic::add_u64(
            &mut unsafe G_CANCELLED_BASE,
            unsafe atomic::load_u64(&mut unsafe (*w).cancelled, 1),
            0,
        );
        if sched_stats_on() {
            stats_fold(&mut unsafe (*w).st);
        }
    }
    // Every recycled block, now that no worker can ask for one.
    pool_drain(s);
    // After pool_drain: releasing a block retires its registry slot.
    reg_free();
    for i in 0..unsafe (*s).nw
        invariant s == null || Global::owns(s, sched_bytes(), CO_ALIGN)
    {
        unsafe (*((*s).deques + i)).buf.free();
    }
    release_arrays(s);
    sched_free(s);
    unsafe atomic::store_i32(sp, 0, 2);
    unsafe atomic::store_i32(&mut unsafe G_CLOSED, 0, 2);
}

/// Bounded, safe shutdown. In order: stop accepting new tasks, snapshot the registry, request `Shutdown`
/// cancellation for every live task (waking safely parked ones through their current park generation),
/// keep the workers running cleanup, and wait until everything completes or `grace_ns` expires. Only when
/// no task remains is the scheduler destroyed. Otherwise the runtime stays fully alive: an unresponsive
/// task keeps its stack, and the caller may wait longer, report, or exit the process.
///
/// Call from outside the pool (the main thread). Stop the reactor (`io::shutdown()`) and the blocking pool
/// (`blocking::shutdown()`) once the tasks parked on them have finished, in either order relative to
/// this: a reactor stopped earlier settles its pending waits as not ready, and a task cancelled here
/// leaves its I/O wait through the reactor, which must therefore still run or start again for it.
pub fn try_shutdown(opts: ShutdownOptions) ShutdownResult {
    let mut res = ShutdownResult { completed: 0, cancelled: 0, unresponsive: 0 };
    let sp = (&mut unsafe G_STATE) as *mut i32;
    if unsafe atomic::load_i32(sp, 1) != 2 {
        // Never started, or already destroyed.
        return res;
    }
    if current() != null {
        panic("try_shutdown must be called from outside the pool");
    }
    // 1. Stop accepting new tasks before anything is cancelled or counted.
    unsafe atomic::store_i32(&mut unsafe G_CLOSED, 1, 4);
    // 2. A stable snapshot of every live registered task.
    let base_cancelled = cancelled_tasks();
    let mut snap = Vector::<TaskInfo>::new();
    task_snapshot(&mut snap);
    // 3-5. Request Shutdown cancellation. Already completed tasks fail the key check and retire normally.
    for i in 0..snap.len() {
        let key = snap.at(i).key;
        let _ = request_cancel_wake(key, CR_SHUTDOWN, WR_SHUTDOWN);
    }
    // 6-9. Workers keep running cleanup; wait for full completion or the deadline. Timers, reactor
    // interests and blocking-job sides are removed by each cancelled task through its own wait cleanup.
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
        // 10-12. Nothing can refer to a task stack any more: destroy workers, registry and scheduler.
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

/// The simple process-exit shutdown: `try_shutdown` with the default grace period. All launched work
/// should have been awaited first. If an unresponsive task remains, its stack cannot be safely freed and
/// the scheduler cannot be safely destroyed: the report above names it, and the process aborts rather
/// than run on over a runtime it cannot release. Idempotent; a no-op if the pool never started.
pub fn shutdown() {
    let mut opts = ShutdownOptions::defaults();
    opts.abort_on_unresponsive = true;
    let _ = try_shutdown(opts);
}
