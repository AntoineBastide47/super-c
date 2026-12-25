// Structured task ownership (`TaskGroup`), cooperative cancellation (`CancelSource`, `CancelToken`),
// and task-scoped deadlines (`within`).
// Only `CancelSource` can trigger cancellation; `CancelToken` observes and binds tasks via
// generation-checked `TaskKey` records unlinked at task exit before slot reuse. Source spinlocks are
// always leaf locks; cancel sweeps drain members in bounded batches and signal outside the lock.
import atomic;
import sc_runtime;
import std::parallel::arc as arc;
import std::parallel::sync as sync;
import std::parallel::atomics as atomics;
import std::parallel::runtime as runtime;
import std::time;

// Shared `Arc`-owned cancellation state linking a `CancelSource` to all registered task `Member`s.
// `flag` and `reason` are read lock-free; `spin` protects the doubly-linked `head`/`tail` subscriber list.
@no_const
struct CancelShared {
    pub flag: atomics::Atomic<i32>, // 0 = active, 1 = cancelled
    pub reason: atomics::Atomic<i32>, // caller-supplied cancellation reason code
    pub spin: UnsafeCell<i32>, // spinlock protecting `head`/`tail` list mutations
    pub head: UnsafeCell<*mut Member>,
    pub tail: UnsafeCell<*mut Member>,
}

// Heap-allocated registration node linking one coroutine (`key`) into a `CancelShared` subscriber list
// (`snext`/`sprev`, guarded by `src.spin`) and into the coroutine's own teardown list (`tnext`).
@no_const
struct Member
    invariant self.tnext == null || Global::owns(self.tnext, sizeof(Member), alignof(Member))
{
    pub src: arc::Arc<CancelShared>,
    pub key: runtime::TaskKey, // target coroutine slot + generation to cancel when `src` fires
    pub snext: *mut Member, // doubly-linked list inside `src`
    pub sprev: *mut Member,
    tnext: *mut Member, // singly-linked ownership chain on the coroutine's `memb` list
    pub linked: i32, // non-zero while still linked in `src`'s list (protected by `src.spin`)
}

// Safety: `spin` guards all accesses to `head`, `tail`, and member links; `flag`/`reason` are atomic.
unsafe extend CancelShared as Send {}

unsafe extend CancelShared as Sync {}

static_assert(sizeof(Member) <= sizeof(runtime::Membership) - 16, "the first membership must fit the task block's inline storage");

/// Cloneable handle that triggers cooperative cancellation for all bound tasks.
@no_const
pub struct CancelSource {
    shared: arc::Arc<CancelShared>,
}

/// Read-only cloneable handle used to observe cancellation or bind tasks to a [`CancelSource`].
@no_const
pub struct CancelToken {
    shared: arc::Arc<CancelShared>,
}

/// Per-category outcome counts returned by [`TaskGroup::join`].
pub struct GroupReport {
    pub completed: usize, /// children that returned normally
    pub cancelled: usize, /// children that exited through cancellation cleanup
    pub unresponsive: usize, /// children still unfinished when join exited early
}

// Atomic outcome tallies shared between a `TaskGroup` and its spawned child coroutines.
@no_const
struct GroupShared {
    pub completed: atomics::Atomic<i64>, // children finished normally
    pub cancelled: atomics::Atomic<i64>, // children observed cancelled before/during completion
}

/// Structured owner for spawned child tasks sharing a [`CancelSource`].
///
/// Ownership: dropping a `TaskGroup` cancels all children and performs a masked join so no child
/// task can outlive the group.
@no_const
pub struct TaskGroup {
    src: CancelSource,
    counts: arc::Arc<GroupShared>,
    wg: sync::WaitGroup,
    spawned: usize,
}

fn new_shared() arc::Arc<CancelShared> {
    return arc::Arc::<CancelShared>::new(
        CancelShared {
            flag: atomics::Atomic::<i32>::new(0),
            reason: atomics::Atomic::<i32>::new(0),
            spin: UnsafeCell::<i32>::new(0),
            head: UnsafeCell::<*mut Member>::new(null),
            tail: UnsafeCell::<*mut Member>::new(null),
        },
    );
}

fn unlink_locked(sh: &CancelShared, m: *mut Member) {
    let nx = unsafe (*m).snext;
    let pv = unsafe (*m).sprev;
    if pv != null {
        unsafe (*pv).snext = nx;
    } else {
        unsafe sh.head.get()[0] = nx;
    }
    if nx != null {
        unsafe (*nx).sprev = pv;
    } else {
        unsafe sh.tail.get()[0] = pv;
    }
    unsafe atomic::store_i32(&mut (*m).linked, 0, 2);
}

fn membership_release(mb: *mut runtime::Membership) {
    let inl = ((&mut unsafe (*mb).inline_mem) as *mut Array<u64, 6>) as *mut Member;
    if unsafe (*mb).head == null {
        return;
    }
    unsafe (*mb).head = null;
    let mut g = Global {};
    let mut m = inl;
    while m != null
        invariant m == null || m == inl || Global::owns(m, sizeof(Member), alignof(Member))
    {
        let nx = unsafe (*m).tnext;
        unsafe (*m).tnext = null;
        let sh = unsafe (*m).src.get();
        // Skip taking the source lock when a cancel sweep already unlinked this record.
        if unsafe atomic::load_i32(&mut (*m).linked, 1) != 0 {
            unsafe sc_runtime::sc_rt_spin_lock(sh.spin.get());
            if unsafe atomic::load_i32(&mut (*m).linked, 0) != 0 {
                unlink_locked(sh, m);
            }
            unsafe sc_runtime::sc_rt_spin_unlock(sh.spin.get());
        }
        let sp = (&mut unsafe (*m).src) as *mut arc::Arc<CancelShared>;
        unsafe (*sp).free();
        if m != inl {
            unsafe g.dealloc(m, sizeof(Member), alignof(Member));
        }
        m = nx;
    }
}

const CANCEL_BATCH: usize = 64;

// Per-child handle bundle moved into each `TaskGroup` coroutine to propagate cancellation and completion.
@no_const
struct GroupRefs {
    pub tok: CancelToken,
    pub counts: arc::Arc<GroupShared>,
    pub w: sync::WaitGroup,
}

fn group_finish(refs: GroupRefs) {
    if runtime::cancelling() {
        let _ = refs.counts.get().cancelled.fetch_add(1, atomics::MemoryOrder::Relaxed);
    } else {
        let _ = refs.counts.get().completed.fetch_add(1, atomics::MemoryOrder::Relaxed);
    }
    refs.w.done();
}

// Closure-plus-group-metadata environment moved into a `TaskGroup::spawn` coroutine trampoline.
@no_const
struct ChildEnv<F> {
    pub f: F,
    pub refs: GroupRefs,
}

const fn child_inline<F>() bool {
    return sizeof(ChildEnv<F>) <= runtime::ENV_INLINE && alignof(ChildEnv<F>) <= 8;
}

/// Coroutine entry trampoline for [`TaskGroup::spawn`]; internal linkage hook.
///
/// Safety: `env` must point to an initialized `ChildEnv<F>` either inline in the task block or
/// heap-allocated via `Global` when `!child_inline::<F>()`.
pub unsafe fn child_entry<F: fn move() + Send + 'static>(env: *mut void)
    requires child_inline::<F>() || Global::owns(env, sizeof(ChildEnv<F>), alignof(ChildEnv<F>))
    panics if true
{
    let pp = env as *mut ChildEnv<F>;
    let refs = (*pp).refs;
    let f = (*pp).f;
    if !child_inline::<F>() {
        let mut g = Global {};
        g.dealloc(env, sizeof(ChildEnv<F>), alignof(ChildEnv<F>));
    }
    refs.tok.bind_current();
    defer group_finish(move refs);
    f();
}

extend CancelSource {
    fn wrap(sh: arc::Arc<CancelShared>) CancelSource {
        return CancelSource { shared: sh };
    }
    /// Create a fresh [`CancelSource`] paired with its initial [`CancelToken`].
    pub fn new() (CancelSource, CancelToken) {
        let sh = new_shared();
        let tok = CancelToken::wrap(sh.clone());
        return (CancelSource { shared: sh }, tok);
    }
    /// Clone this cancellation source handle targeting the same member set.
    pub fn clone(self: &CancelSource) CancelSource {
        return CancelSource { shared: self.shared.clone() };
    }
    /// Mint a read-only [`CancelToken`] observing this source.
    pub fn token(self: &CancelSource) CancelToken {
        return CancelToken::wrap(self.shared.clone());
    }
    /// Return the current number of live tasks bound to this source (`0` once cancelled).
    pub fn members(self: &CancelSource) usize {
        let sh = self.shared.get();
        let mut n: usize = 0;
        unsafe sc_runtime::sc_rt_spin_lock(sh.spin.get());
        let mut m = unsafe sh.head.get()[0];
        while m != null {
            n = n + 1;
            m = unsafe (*m).snext;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(sh.spin.get());
        return n;
    }
    /// Request cooperative cancellation of all bound tasks with a `runtime::CR_*` reason.
    ///
    /// Idempotent: the first call's reason is preserved, and tasks binding afterward are cancelled immediately.
    pub fn cancel(self: &CancelSource, reason: u32) {
        let sh = self.shared.get();
        let mut keys = Array::<u64, CANCEL_BATCH>::new();
        // Raise `flag` under `spin` so concurrent `bind_current` sees either the flag or its list entry.
        unsafe sc_runtime::sc_rt_spin_lock(sh.spin.get());
        if sh.flag.load(atomics::MemoryOrder::Relaxed) != 0 {
            unsafe sc_runtime::sc_rt_spin_unlock(sh.spin.get());
            return;
        }
        sh.reason.store(reason as i32, atomics::MemoryOrder::Relaxed);
        sh.flag.store(1, atomics::MemoryOrder::Release);
        loop {
            let mut n: usize = 0;
            while n < CANCEL_BATCH && unsafe sh.head.get()[0] != null {
                let m = unsafe sh.head.get()[0];
                let k = unsafe (*m).key;
                keys[n] = k.slot as u64 << 32 | k.gen as u64;
                unlink_locked(sh, m);
                n = n + 1;
            }
            unsafe sc_runtime::sc_rt_spin_unlock(sh.spin.get());
            for i in 0..n {
                let key = runtime::TaskKey { slot: (keys[i] >> 32) as u32, gen: keys[i] as u32 };
                let _ = runtime::request_cancel(key, reason);
            }
            if n < CANCEL_BATCH {
                return;
            }
            unsafe sc_runtime::sc_rt_spin_lock(sh.spin.get());
        }
    }
}

extend CancelSource as Free {
    pub fn free(self: &mut CancelSource) {
        self.shared.free();
    }
}

extend CancelToken {
    fn wrap(sh: arc::Arc<CancelShared>) CancelToken {
        return CancelToken { shared: sh };
    }
    /// Return `true` if the backing [`CancelSource`] has been cancelled.
    pub fn is_cancelled(self: &CancelToken) bool {
        return self.shared.get().flag.load(atomics::MemoryOrder::Acquire) != 0;
    }
    /// Clone this read-only cancellation token.
    pub fn clone(self: &CancelToken) CancelToken {
        return CancelToken { shared: self.shared.clone() };
    }
    /// Bind the currently running coroutine to this token's source until the task exits.
    ///
    /// No-op off the worker pool or if already bound to the same source; cancels the task immediately
    /// if the source was already cancelled.
    pub fn bind_current(self: &CancelToken) {
        let mb = runtime::current_membership();
        if mb == null {
            return;
        }
        let sh = self.shared.get();
        let want = sh as *const CancelShared;
        let inl = ((&mut unsafe (*mb).inline_mem) as *mut Array<u64, 6>) as *mut Member;
        let mut m = (unsafe (*mb).head) as *mut Member;
        while m != null {
            if (unsafe (*m).src.get()) as *const CancelShared == want {
                return;
            }
            m = unsafe (*m).tnext;
        }
        let src = self.shared.clone();
        let key = runtime::current_key();
        if unsafe (*mb).head == null {
            unsafe (*mb).hook = membership_release;
            m = inl;
            unsafe m[0] = Member { src: src, key: key, snext: null, sprev: null, tnext: null, linked: 1 };
            unsafe (*mb).head = m;
        } else {
            let mut g = Global {};
            m = (unsafe g.alloc(sizeof(Member), alignof(Member))) as *mut Member;
            let after = unsafe (*inl).tnext;
            unsafe (*inl).tnext = m;
            unsafe m[0] = Member { src: src, key: key, snext: null, sprev: null, tnext: after, linked: 1 };
        }
        unsafe sc_runtime::sc_rt_spin_lock(sh.spin.get());
        let cancelled = sh.flag.load(atomics::MemoryOrder::Relaxed) != 0;
        let reason = sh.reason.load(atomics::MemoryOrder::Relaxed) as u32;
        if !cancelled {
            let last = unsafe sh.tail.get()[0];
            unsafe (*m).sprev = last;
            if last != null {
                unsafe (*last).snext = m;
            } else {
                unsafe sh.head.get()[0] = m;
            }
            unsafe sh.tail.get()[0] = m;
        } else {
            unsafe atomic::store_i32(&mut (*m).linked, 0, 0);
        }
        unsafe sc_runtime::sc_rt_spin_unlock(sh.spin.get());
        if cancelled {
            let _ = runtime::request_cancel(unsafe (*m).key, reason);
        }
    }
}

extend CancelToken as Free {
    pub fn free(self: &mut CancelToken) {
        self.shared.free();
    }
}

extend TaskGroup {
    /// Create an empty task group with a fresh internal [`CancelSource`].
    pub fn new() TaskGroup {
        return TaskGroup {
            src: CancelSource::wrap(new_shared()),
            counts: arc::Arc::<GroupShared>::new(
                GroupShared { completed: atomics::Atomic::<i64>::new(0), cancelled: atomics::Atomic::<i64>::new(0) },
            ),
            wg: sync::WaitGroup::new(),
            spawned: 0,
        };
    }
    /// Return a read-only [`CancelToken`] observing this group's cancellation state.
    pub fn token(self: &TaskGroup) CancelToken {
        return self.src.token();
    }
    /// Spawn `f` as a child coroutine bound to this group's cancellation token.
    ///
    /// Note: if runtime shutdown has already started, `f` is dropped without spawning.
    pub fn spawn<F: fn move() + Send + 'static>(self: &mut TaskGroup, f: F) {
        if runtime::closed() {
            return;
        }
        self.wg.add(1);
        self.spawned = self.spawned + 1;
        let c = ChildEnv::<F> {
            f: f,
            refs: GroupRefs { tok: self.src.token(), counts: self.counts.clone(), w: self.wg.clone() },
        };
        if child_inline::<F>() {
            unsafe runtime::spawn_coroutine_env(child_entry::<F>, null, (&c) as *const ChildEnv<F>, sizeof(ChildEnv<F>));
            forget(c);
            return;
        }
        let mut g = Global {};
        let env = (unsafe g.alloc(sizeof(ChildEnv<F>), alignof(ChildEnv<F>))) as *mut ChildEnv<F>;
        unsafe env[0] = c;
        unsafe runtime::spawn_coroutine(child_entry::<F>, env);
    }
    /// Request cooperative cancellation (`CR_USER`) for all child tasks in this group.
    pub fn cancel(self: &TaskGroup) {
        self.src.cancel(runtime::CR_USER);
    }
    /// Wait for every spawned child to finish or unwind, returning a [`GroupReport`].
    pub fn join(self: &TaskGroup) GroupReport {
        self.wg.wait();
        let c = self.counts.get();
        let completed = c.completed.load(atomics::MemoryOrder::Acquire) as usize;
        let cancelled = c.cancelled.load(atomics::MemoryOrder::Acquire) as usize;
        let mut report = GroupReport { completed: completed, cancelled: cancelled, unresponsive: 0 };
        if self.spawned > completed + cancelled {
            report.unresponsive = self.spawned - completed - cancelled;
        }
        return report;
    }
}

extend TaskGroup as Free {
    pub fn free(self: &mut TaskGroup) {
        self.cancel();
        self.wg.wait_masked();
        self.src.free();
        self.counts.free();
        self.wg.free();
    }
}

/// Execute `body` under a task-scoped deadline `limit` inherited by spawned child tasks.
///
/// Nested calls retain the earlier deadline; task-aware waits terminate once the deadline expires.
pub fn within<T, F: fn() T>(limit: time::Duration, body: F) T {
    let dl = time::deadline_in(limit);
    let prev = runtime::scope_deadline_enter(dl);
    defer {
        runtime::scope_deadline_exit(prev);
    }
    return body();
}

/// Return `true` if an enclosing [`within`] deadline on the current task has already elapsed.
pub fn deadline_expired() bool {
    return runtime::deadline_expired();
}
