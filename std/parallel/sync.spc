// Task-aware synchronization primitives: `Mutex`, `RwLock`, `Condvar`, `Once`, `WaitGroup`,
// `Barrier`, `Semaphore`, and the `Selectable` interface. Coroutines park and yield their worker
// thread while waiting; plain OS threads block on the platform futex/parking lot.

import atomic;
import sc_runtime;
import std::parallel::atomics as atomics;
import std::parallel::arc as arc;
import std::parallel::runtime as runtime;
import std::time;

/// Intrusive wait-queue node shared by mutexes, condition variables, and `select`.
///
/// Safety: Owned on the waiting task's or thread's stack and unlinked before returning.
@no_const
pub struct Waiter {
    /// Parked coroutine pointer, or `null` for a plain OS thread waiting on `os`.
    pub co: *mut runtime::Coroutine,
    /// Park generation token matching the coroutine's current park.
    pub token: u32,
    /// Select arm index published through `claim` on wakeup.
    pub arm: i32,
    /// Next waiter in the intrusive queue.
    pub next: *mut Waiter,
    /// Multi-queue claim word for `select`, or `null` for single-queue waits.
    pub claim: *mut i32,
    /// Plain-thread futex wake word (`0` parked, `1` notified, `2` timed out or cancelled).
    pub os: *mut i32,
}

const SYNC_STATS: bool = false;

/// Returns whether synchronization statistics collection is compiled in.
pub const fn sync_stats_on() bool {
    return SYNC_STATS;
}

/// Process-wide synchronization contention counters (all zero unless [`sync_stats_on`] is true).
pub struct SyncStats {
    /// Lock acquisitions that entered the contended spin-then-park path.
    pub lock_slow: u64,
    /// Lock waits that parked a coroutine.
    pub lock_parks: u64,
    /// Lock waits that blocked a plain OS thread.
    pub lock_blocks: u64,
    /// Spin-hint iterations executed while waiting for a held lock.
    pub lock_spins: u64,
    /// CAS failures on the lock word under contention.
    pub lock_cas_fail: u64,
    /// Lock acquisitions that barged ahead of an already-queued waiter.
    pub lock_barges: u64,
    /// Queue nodes scanned under a bucket lock during pop and removal.
    pub lock_scan: u64,
    /// Bucket-lock acquisitions.
    pub lock_buckets: u64,
    /// Condition-variable waits that parked a coroutine.
    pub cv_waits: u64,
    /// Condition-variable waits that blocked a plain OS thread.
    pub cv_blocks: u64,
    /// Notifications that successfully woke a waiter.
    pub wakes: u64,
    /// Popped waiter nodes whose wait had already ended before notification.
    pub wakes_stale: u64,
    /// Notifications that found an empty wait queue.
    pub notifies_idle: u64,
}

static mut G_SYNC: SyncStats = SyncStats {
    lock_slow: 0,
    lock_parks: 0,
    lock_blocks: 0,
    lock_spins: 0,
    lock_cas_fail: 0,
    lock_barges: 0,
    lock_scan: 0,
    lock_buckets: 0,
    cv_waits: 0,
    cv_blocks: 0,
    wakes: 0,
    wakes_stale: 0,
    notifies_idle: 0,
};

/// Race-hunt hook fired after publishing the queued bit and before taking the bucket lock.
pub const HOOK_BEFORE_ENQUEUE: i32 = 2;

/// Race-hunt hook fired after popping a waiter and before publishing the unlock.
pub const HOOK_AFTER_POP: i32 = 3;

/// Race-hunt hook fired after publishing the unlock and before waking the chosen waiter.
pub const HOOK_AFTER_RELEASE: i32 = 4;

fn stat_add(p: *mut u64) {
    let _ = unsafe atomic::add_u64(p, 1, 0);
}

fn stat_addn(p: *mut u64, n: u64) {
    let _ = unsafe atomic::add_u64(p, n, 0);
}

/// Returns a snapshot of process-wide synchronization counters.
pub fn sync_stats() SyncStats {
    return SyncStats {
        lock_slow: unsafe atomic::load_u64(&mut G_SYNC.lock_slow, 0),
        lock_parks: unsafe atomic::load_u64(&mut G_SYNC.lock_parks, 0),
        lock_blocks: unsafe atomic::load_u64(&mut G_SYNC.lock_blocks, 0),
        lock_spins: unsafe atomic::load_u64(&mut G_SYNC.lock_spins, 0),
        lock_cas_fail: unsafe atomic::load_u64(&mut G_SYNC.lock_cas_fail, 0),
        lock_barges: unsafe atomic::load_u64(&mut G_SYNC.lock_barges, 0),
        lock_scan: unsafe atomic::load_u64(&mut G_SYNC.lock_scan, 0),
        lock_buckets: unsafe atomic::load_u64(&mut G_SYNC.lock_buckets, 0),
        cv_waits: unsafe atomic::load_u64(&mut G_SYNC.cv_waits, 0),
        cv_blocks: unsafe atomic::load_u64(&mut G_SYNC.cv_blocks, 0),
        wakes: unsafe atomic::load_u64(&mut G_SYNC.wakes, 0),
        wakes_stale: unsafe atomic::load_u64(&mut G_SYNC.wakes_stale, 0),
        notifies_idle: unsafe atomic::load_u64(&mut G_SYNC.notifies_idle, 0),
    };
}

/// Low-level one-word task-aware mutex backing [`Mutex`].
///
/// The queued bit is cleared only under the hash-bucket lock when popping finds no remaining
/// waiter, guaranteeing no waiter is stranded without a wake.
@no_const
pub struct RawMutex {
    /// Atomic lock word: bit 0 is locked, bit 1 indicates queued waiters.
    pub locked: i32,
    /// Lock-order checker identity that moves with the mutex.
    pub id: u32,
}

// Stack-allocated waiter node queued inside a `LotBucket` hash chain for contended `RawMutex` locks.
// Represents either a coroutine (`co != null`, woken via `token`) or an OS thread (`co == null`, woken via `oswake`).
@no_const
struct LotNode {
    pub co: *mut runtime::Coroutine, // waiting coroutine, or null for an external OS thread
    pub token: u32, // coroutine park generation token
    pub oswake: i32, // futex/park word for external OS-thread waiters (`0` = sleeping, `1` = woken)
    pub addr: *mut void, // address of the `RawMutex` being waited on (disambiguates hash collisions)
    pub next: *mut LotNode, // singly-linked FIFO bucket queue link
}

// One parking-lot hash bucket protecting a FIFO queue of `LotNode` waiters with an inline spinlock.
@no_const
@ordered
struct LotBucket {
    pub lock: i32, // spinlock guarding `head` and `tail`
    pub pad: i32,
    pub head: *mut LotNode,
    pub tail: *mut LotNode,
}

@platform(!wasm)
const MUTEX_SPIN: i32 = 256;

@platform(wasm)
const MUTEX_SPIN: i32 = 32;

const MUTEX_LOSSES: i32 = 64;

const TRY_ATTEMPTS: i32 = 8;

@platform(!wasm)
const MUTEX_SPIN_QUEUED: i32 = 128;

@platform(wasm)
const MUTEX_SPIN_QUEUED: i32 = 16;

spec fn raw_mutex_state(w: i32) bool {
    return w == 0 || w == 1 || w == 2 || w == 3;
}

spec fn raw_mutex_locked(w: i32) bool {
    return (w & 1) != 0;
}

spec fn raw_mutex_queued(w: i32) bool {
    return (w & 2) != 0;
}

lemma raw_mutex_transitions(w: i32, more: bool)
    requires raw_mutex_state(w)
    ensures !raw_mutex_locked(w) ==> raw_mutex_state(w | 1) && raw_mutex_locked(w | 1) && raw_mutex_queued(w | 1) == raw_mutex_queued(
        w,
    )
    ensures w == 1 ==> raw_mutex_state(3) && raw_mutex_locked(3) && raw_mutex_queued(3)
    ensures w == 1 ==> raw_mutex_state(0) && !raw_mutex_locked(0) && !raw_mutex_queued(0)
    ensures raw_mutex_state(
        if more {
            2
        } else {
            0
        },
    ) && !raw_mutex_locked(
        if more {
            2
        } else {
            0
        },
    )
{}

fn lot_bucket(m: *mut RawMutex) *mut LotBucket {
    return (unsafe sc_runtime::sc_rt_lot_bucket(m)) as *mut LotBucket;
}

fn lot_push(b: *mut LotBucket, n: *mut LotNode)
    requires b != null && n != null
    ensures unsafe (*b).tail == n
{
    unsafe (*n).next = null;
    if unsafe (*b).tail == null {
        unsafe (*b).head = n;
    } else {
        unsafe (*(*b).tail).next = n;
    }
    unsafe (*b).tail = n;
}

fn lot_remove(b: *mut LotBucket, n: *mut LotNode)
    requires b != null && n != null
{
    let mut prev: *mut LotNode = null;
    let mut cur = unsafe (*b).head;
    let mut seen: u64 = 0;
    while cur != null && cur != n {
        prev = cur;
        cur = unsafe (*cur).next;
        seen = seen.wrapping_add(1);
    }
    if sync_stats_on() {
        stat_addn(&mut unsafe G_SYNC.lock_scan, seen);
    }
    if cur != n {
        return;
    }
    if prev == null {
        unsafe (*b).head = unsafe (*n).next;
    } else {
        unsafe (*prev).next = unsafe (*n).next;
    }
    if unsafe (*b).tail == n {
        unsafe (*b).tail = prev;
    }
    unsafe (*n).next = null;
}

fn lot_pop(b: *mut LotBucket, addr: *mut void, more: &mut bool) *mut LotNode
    requires b != null
    ensures |r| r == null ==> !*more
{
    *more = false;
    let mut prev: *mut LotNode = null;
    let mut cur = unsafe (*b).head;
    let mut found: *mut LotNode = null;
    let mut seen: u64 = 0;
    while cur != null {
        let nx = unsafe (*cur).next;
        seen = seen.wrapping_add(1);
        if unsafe (*cur).addr == addr {
            if found != null {
                *more = true;
                break;
            }
            found = cur;
            if prev == null {
                unsafe (*b).head = nx;
            } else {
                unsafe (*prev).next = nx;
            }
            if unsafe (*b).tail == cur {
                unsafe (*b).tail = prev;
            }
            unsafe (*cur).next = null;
        } else {
            prev = cur;
        }
        cur = nx;
    }
    if sync_stats_on() {
        stat_addn(&mut unsafe G_SYNC.lock_scan, seen);
    }
    return found;
}

fn commit_lot_unlock(p: *mut void) {
    unsafe sc_runtime::sc_rt_spin_unlock(p as *mut i32);
}

/// Park hand-off callback that releases the [`RawMutex`] pointed to by `p`.
///
/// Safety: `p` must be a valid `*mut RawMutex` currently held by the parking task.
pub unsafe fn commit_raw_unlock(p: *mut void) {
    raw_mutex_unlock(p as *mut RawMutex);
}

/// Acquires `m`, parking the current coroutine or blocking the current thread while held.
///
/// Safety: `m` must be a valid, initialized [`RawMutex`] not already held by the caller.
pub unsafe fn raw_mutex_lock(m: *mut RawMutex)
    panics if true
{
    if likely(atomic::cas_i32(&mut (*m).locked, 0, 1, false, 1, 0)) {
        sc_runtime::sc_rt_lockdep_acquire(&mut (*m).id);
        if unlikely(runtime::deadlock_detect_on()) {
            runtime::lock_note_acquire(m as usize);
        }
        return;
    }
    let _ = raw_mutex_lock_slow(m, false);
    sc_runtime::sc_rt_lockdep_acquire(&mut (*m).id);
    if unlikely(runtime::deadlock_detect_on()) {
        runtime::lock_note_acquire(m as usize);
    }
}

/// Acquires `m` with a cancellation point, returning `false` if cancelled before acquiring.
///
/// Safety: `m` must be a valid, initialized [`RawMutex`]. On `false`, the lock is not held and
/// the caller must unwind rather than unlock `m`.
pub unsafe fn raw_mutex_lock_c(m: *mut RawMutex) bool
    panics if true
{
    if likely(atomic::cas_i32(&mut (*m).locked, 0, 1, false, 1, 0)) {
        sc_runtime::sc_rt_lockdep_acquire(&mut (*m).id);
        if unlikely(runtime::deadlock_detect_on()) {
            runtime::lock_note_acquire(m as usize);
        }
        return true;
    }
    if !raw_mutex_lock_slow(m, true) {
        let _ = runtime::cancel_after_wait(true);
        return false;
    }
    sc_runtime::sc_rt_lockdep_acquire(&mut (*m).id);
    if unlikely(runtime::deadlock_detect_on()) {
        runtime::lock_note_acquire(m as usize);
    }
    return true;
}

// Contended acquisition slow path for `RawMutex` (`locked` bit 0 = held, bit 1 = waiters queued).
// Spins briefly (capped by `MUTEX_LOSSES` CAS failures), sets the queued bit (`1 -> 3`), locks the
// hashed parking-lot bucket, re-verifies `locked == 3`, and parks either the coroutine (with optional
// cancellation removal from the bucket) or the calling OS thread until woken.
@noinline
@cold
fn raw_mutex_lock_slow(m: *mut RawMutex, cancellable: bool) bool
    panics if true
    ensures |ok| !cancellable ==> ok
{
    if sync_stats_on() {
        stat_add(&mut unsafe G_SYNC.lock_slow);
    }
    let w = &mut unsafe (*m).locked;
    let mut spins: i32 = 0;
    let mut losses: i32 = 0;
    loop
        invariant 0 <= spins && spins <= MUTEX_SPIN && 0 <= losses && losses <= MUTEX_LOSSES
    {
        let c = unsafe atomic::load_i32(w, 0);
        if (c & 1) == 0 {
            if unsafe atomic::cas_i32(w, c, c | 1, false, 1, 0) {
                if sync_stats_on() && (c & 2) != 0 {
                    stat_add(&mut unsafe G_SYNC.lock_barges);
                }
                return true;
            }
            if losses < MUTEX_LOSSES {
                losses = losses + 1;
            }
            if sync_stats_on() {
                stat_add(&mut unsafe G_SYNC.lock_cas_fail);
            }
            continue;
        }
        let budget = if losses >= MUTEX_LOSSES {
            0
        } else if (c & 2) != 0 {
            MUTEX_SPIN_QUEUED
        } else {
            MUTEX_SPIN
        };
        if spins < budget {
            spins = spins + 1;
            if sync_stats_on() {
                stat_add(&mut unsafe G_SYNC.lock_spins);
            }
            sc_runtime::sc_rt_cpu_relax();
            continue;
        }
        // Slow path: set queued bit (`3`), lock the parking-lot bucket, re-check, and park coroutine or OS thread.
        if c != 3 && !unsafe atomic::cas_i32(w, 1, 3, false, 0, 0) {
            continue;
        }
        if runtime::sched_hooks_on() {
            runtime::hook_delay(HOOK_BEFORE_ENQUEUE);
        }
        let b = lot_bucket(m);
        if b == null {
            continue;
        }
        if sync_stats_on() {
            stat_add(&mut unsafe G_SYNC.lock_buckets);
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*b).lock);
        if unsafe atomic::load_i32(w, 0) != 3 {
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).lock);
            continue;
        }
        let co = runtime::current();
        if co != null {
            if sync_stats_on() {
                stat_add(&mut unsafe G_SYNC.lock_parks);
            }
            runtime::wait_note(runtime::WK_MUTEX, m as usize);
            let token = unsafe runtime::park_begin(co);
            let mut n = LotNode { co: co, token: token, oswake: 0, addr: m, next: null };
            lot_push(b, &mut n);
            let reason = unsafe runtime::park_current(token, commit_lot_unlock, &mut (*b).lock, cancellable);
            if cancellable && (reason == runtime::WR_CANCEL || reason == runtime::WR_SHUTDOWN) {
                if sync_stats_on() {
                    stat_add(&mut unsafe G_SYNC.lock_buckets);
                }
                unsafe sc_runtime::sc_rt_spin_lock(&mut (*b).lock);
                lot_remove(b, &mut n);
                unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).lock);
                runtime::wait_clear();
                unsafe runtime::park_done(co);
                return false;
            }
            runtime::wait_clear();
            unsafe runtime::park_done(co);
        } else {
            if sync_stats_on() {
                stat_add(&mut unsafe G_SYNC.lock_blocks);
            }
            let mut n = LotNode { co: null, token: 0, oswake: 0, addr: m, next: null };
            lot_push(b, &mut n);
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).lock);
            runtime::ext_wait_enter();
            runtime::replay_release();
            while unsafe atomic::load_i32(&mut n.oswake, 1) == 0 {
                unsafe sc_runtime::sc_rt_park(&mut n.oswake, 0, -1);
            }
            runtime::ext_wait_leave();
        }
        spins = 0;
        losses = 0;
    }
}

/// Attempts to acquire `m` without waiting, returning `true` on success.
///
/// May report `false` spuriously under concurrent bucket-lock updates.
///
/// Safety: `m` must be a valid, initialized [`RawMutex`].
pub unsafe fn raw_mutex_try_lock(m: *mut RawMutex) bool
    panics if true
    ensures |_| true
{
    let w = &mut (*m).locked;
    let mut tries: i32 = 0;
    while tries < TRY_ATTEMPTS
        invariant 0 <= tries && tries <= TRY_ATTEMPTS
        decreases TRY_ATTEMPTS - tries
    {
        let c = atomic::load_i32(w, 0);
        if (c & 1) != 0 {
            return false;
        }
        if atomic::cas_i32(w, c, c | 1, false, 1, 0) {
            sc_runtime::sc_rt_lockdep_acquire(&mut (*m).id);
            if unlikely(runtime::deadlock_detect_on()) {
                runtime::lock_note_acquire(m as usize);
            }
            return true;
        }
        tries = tries + 1;
    }
    return false;
}

/// Returns whether `m` currently observes the locked or contended state via an Acquire load.
///
/// Safety: `m` must point to a valid, initialized [`RawMutex`].
pub unsafe fn raw_mutex_is_locked(m: *mut RawMutex) bool {
    return atomic::load_i32(&mut (*m).locked, 1) != 0;
}

/// Releases `m` and wakes the longest-waiting contender, if any.
///
/// Safety: `m` must be currently held by the caller.
pub unsafe fn raw_mutex_unlock(m: *mut RawMutex)
    panics if true
{
    if unlikely(runtime::deadlock_detect_on()) {
        runtime::lock_note_release(m as usize);
    }
    sc_runtime::sc_rt_lockdep_release(&mut (*m).id);
    if likely(atomic::cas_i32(&mut (*m).locked, 1, 0, false, 2, 0)) {
        return;
    }
    raw_mutex_unlock_slow(m);
}

@noinline
@cold
fn raw_mutex_unlock_slow(m: *mut RawMutex)
    panics if true
{
    let b = lot_bucket(m);
    if b == null {
        unsafe atomic::store_i32(&mut (*m).locked, 0, 2);
        return;
    }
    let mut released = false;
    loop {
        if sync_stats_on() {
            stat_add(&mut unsafe G_SYNC.lock_buckets);
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*b).lock);
        let mut more = false;
        let n = lot_pop(b, m, &mut more);
        if runtime::sched_hooks_on() {
            runtime::hook_delay(HOOK_AFTER_POP);
        }
        if !released {
            let next_word = if more {
                2
            } else {
                0
            };
            unsafe atomic::store_i32(&mut (*m).locked, next_word, 2);
            released = true;
            if runtime::sched_hooks_on() {
                runtime::hook_delay(HOOK_AFTER_RELEASE);
            }
        }
        if n == null {
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).lock);
            return;
        }
        let wco = unsafe (*n).co;
        if wco == null {
            unsafe atomic::store_i32(&mut (*n).oswake, 1, 2);
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).lock);
            unsafe sc_runtime::sc_rt_unpark_one(&mut (*n).oswake);
            return;
        }
        let woke = unsafe runtime::wake(wco, (*n).token);
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).lock);
        if woke {
            return;
        }
    }
}

/// Task-aware mutual exclusion lock owning a value of type `T`.
///
/// Waiting coroutines park and yield their worker thread; plain OS threads block on the platform
/// futex. Share across tasks via `Arc<Mutex<T>>`.
///
/// Examples:
/// ```superc
/// # import std::parallel::sync;
/// # fn main() i32 {
/// let m = sync::Mutex::<i32>::new(40);
/// {
///     let mut g = m.lock();
///     *g.get_mut() = *g.get() + 2;
/// }
/// let g = m.lock();
/// assert(*g.get() == 42);
/// # return 0;
/// # }
/// ```
@no_const
pub struct Mutex<T> {
    raw: UnsafeCell<RawMutex>,
    data: UnsafeCell<T>,
}

/// RAII guard granting exclusive access to the value inside a [`Mutex`].
///
/// Automatically unlocks the mutex when dropped. Neither `Send` nor `Sync` because the acquiring
/// thread or coroutine must release the lock.
@no_const
pub struct MutexGuard<'a, T> {
    mutex: &'a Mutex<T>,
    // Raw pointer makes the guard structurally !Send and !Sync so unlocks stay on the acquirer.
    _pin: *const void,
}

unsafe extend<T: Send> Mutex<T> as Send {}

unsafe extend<T: Send> Mutex<T> as Sync {}

extend<T> Mutex<T> {
    /// Creates an unlocked mutex owning `value`.
    pub fn new(value: T) Mutex<T>
        ensures |_| true
    {
        return Mutex::<T> {
            raw: UnsafeCell::<RawMutex>::new(RawMutex { locked: 0, id: 0 }),
            data: UnsafeCell::<T>::new(value),
        };
    }
    /// Acquires the mutex, parking the current coroutine or blocking the current thread until free.
    pub fn lock(self: &Mutex<T>) MutexGuard<T>
        panics if true
    {
        unsafe raw_mutex_lock(self.raw.get());
        return MutexGuard::<T>::hold(self);
    }
    /// Attempts to acquire the mutex without waiting, returning `None` if already held.
    pub fn try_lock(self: &Mutex<T>) Option<MutexGuard<T>>
        panics if true
        ensures |_| true
    {
        if unsafe raw_mutex_try_lock(self.raw.get()) {
            return Some(MutexGuard::<T>::hold(self));
        }
        return None;
    }
    /// Acquires the mutex with a cancellation point, returning `None` if the task is cancelled.
    pub fn lock_c(self: &Mutex<T>) Option<MutexGuard<T>>
        panics if true
    {
        if !unsafe raw_mutex_lock_c(self.raw.get()) {
            return None;
        }
        return Some(MutexGuard::<T>::hold(self));
    }
    /// Returns direct mutable access to the inner value without locking when uniquely borrowed.
    pub fn get_mut(self: &mut Mutex<T>) &mut T {
        return &mut unsafe self.data.get()[0];
    }
    /// Returns whether the lock word currently observes the held or contended state.
    pub fn is_locked(self: &Mutex<T>) bool {
        return unsafe atomic::load_i32(&mut (*self.raw.get()).locked, 1) != 0;
    }
    /// Returns a pointer to the underlying [`RawMutex`] for multi-lock protocols such as `select`.
    ///
    /// Safety: Caller must keep lock/unlock pairing balanced and respect lock ordering.
    pub unsafe fn raw_handle(self: &Mutex<T>) *mut RawMutex {
        return self.raw.get();
    }
    /// Borrows the guarded value without locking.
    ///
    /// Safety: Caller must hold [`Mutex::raw_handle`] for the entire lifetime of the borrow.
    pub unsafe fn locked_ref(self: &Mutex<T>) &T {
        return self.data.get_ref();
    }
    fn unlock_raw(self: &Mutex<T>) {
        unsafe raw_mutex_unlock(self.raw.get());
    }
    fn data_ref(self: &Mutex<T>) &T {
        return self.data.get_ref();
    }
    fn data_mut(self: &Mutex<T>) &mut T {
        return &mut unsafe self.data.get()[0];
    }
}

extend<T> Mutex<T> as Free {
    pub fn free(self: &mut Mutex<T>) {
        self.data.get().free();
        unsafe sc_runtime::sc_rt_lockdep_forget(&mut (*self.raw.get()).id);
    }
}

extend<T> MutexGuard<T> {
    /// Wraps an already-acquired `mutex` into a [`MutexGuard`] (internal linkage helper).
    pub fn hold(mutex: &Mutex<T>) MutexGuard<T> {
        return MutexGuard::<T> { mutex: mutex, _pin: null };
    }
    /// Returns the underlying [`RawMutex`] pointer for [`Condvar::wait`] hand-offs.
    pub fn lock_handle(self: &MutexGuard<T>) *mut RawMutex {
        return unsafe self.mutex.raw_handle();
    }
    /// Borrows the guarded value immutably.
    pub fn get(self: &MutexGuard<T>) &T {
        return self.mutex.data_ref();
    }
    /// Borrows the guarded value mutably.
    pub fn get_mut(self: &mut MutexGuard<T>) &mut T {
        return self.mutex.data_mut();
    }
}

extend<T> MutexGuard<T> as Deref<T> {
    pub fn deref(self: &MutexGuard<T>) &T {
        return self.mutex.data_ref();
    }
}

extend<T> MutexGuard<T> as DerefMut<T> {
    pub fn deref_mut(self: &mut MutexGuard<T>) &mut T {
        return self.mutex.data_mut();
    }
}

extend<T> MutexGuard<T> as Free {
    pub fn free(self: &mut MutexGuard<T>) {
        self.mutex.unlock_raw();
    }
}

const RW_WRITER: u32 = 0x80000000u32;
const RW_WAIT_W: u32 = 0x40000000u32;
const RW_WAIT_R: u32 = 0x20000000u32;
const RW_READER_MASK: u32 = 0x1FFFFFFFu32;

// Waiter counts guarded by `RwLock`'s internal slow-path mutex to enforce writer preference.
@no_const
struct RwState
    invariant self.waiting_writers >= 0 && self.waiting_readers >= 0
{
    waiting_writers: i32,
    waiting_readers: i32,
}

/// Task-aware reader-writer lock allowing many concurrent readers or one exclusive writer.
///
/// Writer-preferring when a writer is queued; waiting coroutines park without holding their worker.
///
/// Examples:
/// ```superc
/// # import std::parallel::sync;
/// # fn main() i32 {
/// let rw = sync::RwLock::<i32>::new(10);
/// {
///     let mut w = rw.write();
///     *w.get_mut() = 25;
/// }
/// let r1 = rw.read();
/// let r2 = rw.read();
/// assert(*r1.get() == 25 && *r2.get() == 25);
/// # return 0;
/// # }
/// ```
@no_const
pub struct RwLock<T> {
    word: atomics::Atomic<u32>,
    state: Mutex<RwState>,
    cv: Condvar,
    data: UnsafeCell<T>,
}

/// RAII guard providing shared read access to an [`RwLock`]; releases on drop.
@no_const
pub struct RwLockReadGuard<'a, T> {
    lock: &'a RwLock<T>,
    // Raw pointer keeps the guard !Send and !Sync so unlocks run on the acquiring task/thread.
    _pin: *const void,
}

/// RAII guard providing exclusive write access to an [`RwLock`]; releases on drop.
@no_const
pub struct RwLockWriteGuard<'a, T> {
    lock: &'a RwLock<T>,
    // Raw pointer keeps the guard !Send and !Sync so unlocks run on the acquiring task/thread.
    _pin: *const void,
}

unsafe extend<T: Send> RwLock<T> as Send {}

unsafe extend<T: Send + Sync> RwLock<T> as Sync {}

extend<T> RwLock<T> {
    /// Creates an unlocked reader-writer lock owning `value`.
    pub fn new(value: T) RwLock<T> {
        return RwLock::<T> {
            word: atomics::Atomic::<u32>::new(0),
            state: Mutex::<RwState>::new(RwState { waiting_writers: 0, waiting_readers: 0 }),
            cv: Condvar::new(),
            data: UnsafeCell::<T>::new(value),
        };
    }
    fn try_read_fast(self: &RwLock<T>) bool {
        let mut cur = self.word.load(atomics::MemoryOrder::Relaxed);
        while (cur & (RW_WRITER | RW_WAIT_W)) == 0 {
            if unlikely((cur & RW_READER_MASK) == RW_READER_MASK) {
                panic("RwLock: too many concurrent readers");
            }
            if self.word.compare_exchange_weak(
                cur,
                cur + 1,
                atomics::MemoryOrder::Acquire,
                atomics::MemoryOrder::Relaxed,
            ) {
                return true;
            }
            cur = self.word.load(atomics::MemoryOrder::Relaxed);
        }
        return false;
    }
    fn try_write_fast(self: &RwLock<T>) bool {
        let mut cur = self.word.load(atomics::MemoryOrder::Relaxed);
        while (cur & (RW_WRITER | RW_READER_MASK)) == 0 {
            if self.word.compare_exchange_weak(
                cur,
                cur | RW_WRITER,
                atomics::MemoryOrder::Acquire,
                atomics::MemoryOrder::Relaxed,
            ) {
                return true;
            }
            cur = self.word.load(atomics::MemoryOrder::Relaxed);
        }
        return false;
    }
    /// Acquires shared read access, parking or blocking while a writer holds or waits for the lock.
    pub fn read(self: &RwLock<T>) RwLockReadGuard<T>
        panics if true
    {
        if likely(self.try_read_fast()) {
            return RwLockReadGuard::<T>::hold(self);
        }
        return self.read_slow();
    }
    @noinline
    @cold
    fn read_slow(self: &RwLock<T>) RwLockReadGuard<T>
        panics if true
    {
        let mut g = self.state.lock();
        {
            let s = g.get_mut();
            if s.waiting_readers == i32::MAX {
                panic("RwLock: waiting reader count overflow");
            }
            s.waiting_readers = s.waiting_readers + 1;
            if s.waiting_readers == 1 {
                let _ = self.word.fetch_or(RW_WAIT_R, atomics::MemoryOrder::AcqRel);
            }
        }
        while !self.try_read_fast() {
            self.cv.wait_masked(&g);
        }
        {
            let s = g.get_mut();
            if s.waiting_readers > 0 {
                s.waiting_readers = s.waiting_readers - 1;
            }
            if s.waiting_readers == 0 {
                let _ = self.word.fetch_and(~RW_WAIT_R, atomics::MemoryOrder::AcqRel);
            }
        }
        return RwLockReadGuard::<T>::hold(self);
    }
    /// Acquires shared read access with a cancellation point, returning `None` if cancelled.
    pub fn read_c(self: &RwLock<T>) Option<RwLockReadGuard<T>>
        panics if true
    {
        if likely(self.try_read_fast()) {
            return Some(RwLockReadGuard::<T>::hold(self));
        }
        return self.read_c_slow();
    }
    @noinline
    @cold
    fn read_c_slow(self: &RwLock<T>) Option<RwLockReadGuard<T>>
        panics if true
    {
        let mut g = self.state.lock();
        {
            let s = g.get_mut();
            if s.waiting_readers == i32::MAX {
                panic("RwLock: waiting reader count overflow");
            }
            s.waiting_readers = s.waiting_readers + 1;
            if s.waiting_readers == 1 {
                let _ = self.word.fetch_or(RW_WAIT_R, atomics::MemoryOrder::AcqRel);
            }
        }
        while !self.try_read_fast() {
            let r = unsafe self.cv.wait_raw_ex(
                g.lock_handle(),
                0,
                true,
                runtime::WK_RWLOCK,
                (self as *const RwLock<T>) as usize,
                0,
                0,
                0,
            );
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                let s = g.get_mut();
                if s.waiting_readers > 0 {
                    s.waiting_readers = s.waiting_readers - 1;
                }
                if s.waiting_readers == 0 {
                    let _ = self.word.fetch_and(~RW_WAIT_R, atomics::MemoryOrder::AcqRel);
                }
                let _ = runtime::cancel_after_wait(true);
                return None;
            }
        }
        {
            let s = g.get_mut();
            if s.waiting_readers > 0 {
                s.waiting_readers = s.waiting_readers - 1;
            }
            if s.waiting_readers == 0 {
                let _ = self.word.fetch_and(~RW_WAIT_R, atomics::MemoryOrder::AcqRel);
            }
        }
        return Some(RwLockReadGuard::<T>::hold(self));
    }
    /// Acquires exclusive write access, parking or blocking until all readers and writers finish.
    pub fn write(self: &RwLock<T>) RwLockWriteGuard<T>
        panics if true
    {
        if likely(
            self.word.compare_exchange(0u32, RW_WRITER, atomics::MemoryOrder::Acquire, atomics::MemoryOrder::Relaxed),
        ) {
            if unlikely(runtime::deadlock_detect_on()) {
                runtime::lock_note_acquire((self as *const RwLock<T>) as usize);
            }
            return RwLockWriteGuard::<T>::hold(self);
        }
        return self.write_slow();
    }
    @noinline
    @cold
    fn write_slow(self: &RwLock<T>) RwLockWriteGuard<T>
        panics if true
    {
        let mut g = self.state.lock();
        {
            let s = g.get_mut();
            if s.waiting_writers == i32::MAX {
                panic("RwLock: waiting writer count overflow");
            }
            s.waiting_writers = s.waiting_writers + 1;
            if s.waiting_writers == 1 {
                let _ = self.word.fetch_or(RW_WAIT_W, atomics::MemoryOrder::AcqRel);
            }
        }
        while !self.try_write_fast() {
            self.cv.wait_masked(&g);
        }
        {
            let s = g.get_mut();
            if s.waiting_writers > 0 {
                s.waiting_writers = s.waiting_writers - 1;
            }
            if s.waiting_writers == 0 {
                let _ = self.word.fetch_and(~RW_WAIT_W, atomics::MemoryOrder::AcqRel);
            }
        }
        if unlikely(runtime::deadlock_detect_on()) {
            runtime::lock_note_acquire((self as *const RwLock<T>) as usize);
        }
        return RwLockWriteGuard::<T>::hold(self);
    }
    /// Acquires exclusive write access with a cancellation point, returning `None` if cancelled.
    pub fn write_c(self: &RwLock<T>) Option<RwLockWriteGuard<T>>
        panics if true
    {
        if likely(
            self.word.compare_exchange(0u32, RW_WRITER, atomics::MemoryOrder::Acquire, atomics::MemoryOrder::Relaxed),
        ) {
            if unlikely(runtime::deadlock_detect_on()) {
                runtime::lock_note_acquire((self as *const RwLock<T>) as usize);
            }
            return Some(RwLockWriteGuard::<T>::hold(self));
        }
        return self.write_c_slow();
    }
    @noinline
    @cold
    fn write_c_slow(self: &RwLock<T>) Option<RwLockWriteGuard<T>>
        panics if true
    {
        let mut g = self.state.lock();
        {
            let s = g.get_mut();
            if s.waiting_writers == i32::MAX {
                panic("RwLock: waiting writer count overflow");
            }
            s.waiting_writers = s.waiting_writers + 1;
            if s.waiting_writers == 1 {
                let _ = self.word.fetch_or(RW_WAIT_W, atomics::MemoryOrder::AcqRel);
            }
        }
        while !self.try_write_fast() {
            let r = unsafe self.cv.wait_raw_ex(
                g.lock_handle(),
                0,
                true,
                runtime::WK_RWLOCK,
                (self as *const RwLock<T>) as usize,
                0,
                0,
                0,
            );
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                let s = g.get_mut();
                if s.waiting_writers > 0 {
                    s.waiting_writers = s.waiting_writers - 1;
                }
                if s.waiting_writers == 0 {
                    let _ = self.word.fetch_and(~RW_WAIT_W, atomics::MemoryOrder::AcqRel);
                    self.cv.notify_all();
                }
                let _ = runtime::cancel_after_wait(true);
                return None;
            }
        }
        {
            let s = g.get_mut();
            if s.waiting_writers > 0 {
                s.waiting_writers = s.waiting_writers - 1;
            }
            if s.waiting_writers == 0 {
                let _ = self.word.fetch_and(~RW_WAIT_W, atomics::MemoryOrder::AcqRel);
            }
        }
        if unlikely(runtime::deadlock_detect_on()) {
            runtime::lock_note_acquire((self as *const RwLock<T>) as usize);
        }
        return Some(RwLockWriteGuard::<T>::hold(self));
    }
    /// Attempts to acquire shared read access without waiting, returning `None` if contended.
    pub fn try_read(self: &RwLock<T>) Option<RwLockReadGuard<T>>
        panics if true
    {
        if self.try_read_fast() {
            return Some(RwLockReadGuard::<T>::hold(self));
        }
        return None;
    }
    /// Attempts to acquire exclusive write access without waiting, returning `None` if held.
    pub fn try_write(self: &RwLock<T>) Option<RwLockWriteGuard<T>> {
        if self.try_write_fast() {
            if unlikely(runtime::deadlock_detect_on()) {
                runtime::lock_note_acquire((self as *const RwLock<T>) as usize);
            }
            return Some(RwLockWriteGuard::<T>::hold(self));
        }
        return None;
    }
    /// Returns direct mutable access to the inner value without locking when uniquely borrowed.
    pub fn get_mut(self: &mut RwLock<T>) &mut T {
        return &mut unsafe self.data.get()[0];
    }
    @noinline
    @cold
    fn unlock_wake(self: &RwLock<T>)
        panics if true
    {
        let _g = self.state.lock();
        self.cv.notify_all();
    }
    fn unlock_read(self: &RwLock<T>)
        panics if true
    {
        let prev = self.word.fetch_sub(1, atomics::MemoryOrder::Release);
        let readers = prev & RW_READER_MASK;
        if likely(readers > 1 || (prev & RW_WAIT_W) == 0) {
            return;
        }
        self.unlock_wake();
    }
    fn unlock_write(self: &RwLock<T>)
        panics if true
    {
        if unlikely(runtime::deadlock_detect_on()) {
            runtime::lock_note_release((self as *const RwLock<T>) as usize);
        }
        let prev = self.word.fetch_and(~RW_WRITER, atomics::MemoryOrder::Release);
        if likely((prev & (RW_WAIT_W | RW_WAIT_R)) == 0) {
            return;
        }
        self.unlock_wake();
    }
    fn data_ref(self: &RwLock<T>) &T {
        return self.data.get_ref();
    }
    fn data_mut(self: &RwLock<T>) &mut T {
        return &mut unsafe self.data.get()[0];
    }
}

extend<T> RwLock<T> as Free {
    pub fn free(self: &mut RwLock<T>) {
        self.data.get().free();
        self.state.free();
    }
}

extend<T> RwLockReadGuard<T> {
    /// Wraps an already-held read lock on `lock` into a guard (internal linkage helper).
    pub fn hold(lock: &RwLock<T>) RwLockReadGuard<T> {
        return RwLockReadGuard::<T> { lock: lock, _pin: null };
    }
    /// Borrows the guarded value immutably.
    pub fn get(self: &RwLockReadGuard<T>) &T {
        return self.lock.data_ref();
    }
}

extend<T> RwLockReadGuard<T> as Deref<T> {
    pub fn deref(self: &RwLockReadGuard<T>) &T {
        return self.lock.data_ref();
    }
}

extend<T> RwLockReadGuard<T> as Free {
    pub fn free(self: &mut RwLockReadGuard<T>) {
        self.lock.unlock_read();
    }
}

extend<T> RwLockWriteGuard<T> {
    /// Wraps an already-held write lock on `lock` into a guard (internal linkage helper).
    pub fn hold(lock: &RwLock<T>) RwLockWriteGuard<T> {
        return RwLockWriteGuard::<T> { lock: lock, _pin: null };
    }
    /// Borrows the guarded value immutably.
    pub fn get(self: &RwLockWriteGuard<T>) &T {
        return self.lock.data_ref();
    }
    /// Borrows the guarded value mutably.
    pub fn get_mut(self: &mut RwLockWriteGuard<T>) &mut T {
        return self.lock.data_mut();
    }
}

extend<T> RwLockWriteGuard<T> as Deref<T> {
    pub fn deref(self: &RwLockWriteGuard<T>) &T {
        return self.lock.data_ref();
    }
}

extend<T> RwLockWriteGuard<T> as DerefMut<T> {
    pub fn deref_mut(self: &mut RwLockWriteGuard<T>) &mut T {
        return self.lock.data_mut();
    }
}

extend<T> RwLockWriteGuard<T> as Free {
    pub fn free(self: &mut RwLockWriteGuard<T>) {
        self.lock.unlock_write();
    }
}

// Intrusive FIFO doubly/singly-linked waiter queue stored inside `Condvar` under its spinlock.
@no_const
struct CondQ {
    pub head: *mut Waiter,
    pub tail: *mut Waiter,
}

fn wait_cancel_requested(reason: u32) bool {
    return reason == runtime::WR_CANCEL || reason == runtime::WR_SHUTDOWN || runtime::cancel_requested();
}

fn publish_arm(wp: *mut Waiter) {
    let c = unsafe (*wp).claim;
    if c != null {
        unsafe atomic::store_i32(c, (*wp).arm, 0);
    }
}

fn wake_waiter(wp: *mut Waiter) bool {
    publish_arm(wp);
    let co = unsafe (*wp).co;
    let mut won = false;
    if co != null {
        won = unsafe runtime::wake(co, (*wp).token);
    } else {
        let word = unsafe (*wp).os;
        won = unsafe atomic::cas_i32(word, 0, 1, false, 2, 0);
        if won {
            unsafe sc_runtime::sc_rt_unpark_one(word);
        }
    }
    if sync_stats_on() {
        if won {
            stat_add(&mut unsafe G_SYNC.wakes);
        } else {
            stat_add(&mut unsafe G_SYNC.wakes_stale);
        }
    }
    return won;
}

/// Blocks a plain OS thread on futex `word` (`0` parked) until notified or `deadline` elapses.
///
/// Returns `WR_NOTIFY` when notified or `WR_TIMEOUT` when this call claimed `word` (`2`) first.
///
/// Safety: `word` must remain valid until the call returns and any waiter node is unlinked.
@noinline
@cold
pub unsafe fn os_wait(word: *mut i32, deadline: u64) u32 {
    while atomic::load_i32(word, 1) == 0 {
        let mut rel = -1i64;
        if deadline != 0 {
            rel = time::remaining_ns(deadline) as i64;
            if rel == 0 {
                if atomic::cas_i32(word, 0, 2, false, 1, 1) {
                    return runtime::WR_TIMEOUT;
                }
                break;
            }
        }
        sc_runtime::sc_rt_park(word, 0, rel);
    }
    return runtime::WR_NOTIFY;
}

/// Task-aware condition variable paired with a [`Mutex`] for blocking until a state predicate holds.
@no_const
pub struct Condvar {
    wq: UnsafeCell<CondQ>,
    waiters: atomics::Atomic<i32>,
}

unsafe extend Condvar as Send {}

unsafe extend Condvar as Sync {}

extend Condvar {
    /// Creates a new condition variable with no queued waiters.
    pub fn new() Condvar {
        return Condvar {
            wq: UnsafeCell::<CondQ>::new(CondQ { head: null, tail: null }),
            waiters: atomics::Atomic::<i32>::new(0),
        };
    }
    /// Returns whether any waiter is currently registered via a lock-free Acquire load.
    pub fn has_waiters(self: &Condvar) bool {
        return self.waiters.load(atomics::MemoryOrder::Acquire) > 0;
    }
    /// Atomically releases `guard`'s lock, waits until notified, and re-acquires the lock.
    ///
    /// Returns `false` if the wait was cancelled (the mutex is still re-held so `guard` stays
    /// sound; the caller must unwind). Spurious wakeups may occur; always re-check the predicate.
    pub fn wait<T>(self: &Condvar, guard: &MutexGuard<T>) bool {
        return self.wait_until(guard, 0);
    }
    /// Like [`Condvar::wait`], also returning `true` once monotonic `deadline` elapses.
    ///
    /// Returns `false` only on task cancellation; callers must re-check both predicate and deadline.
    pub fn wait_until<T>(self: &Condvar, guard: &MutexGuard<T>, deadline: u64) bool {
        let reason = unsafe self.wait_raw(guard.lock_handle(), deadline, true, runtime::WK_CONDVAR);
        return reason == runtime::WR_NOTIFY || !wait_cancel_requested(reason) || !runtime::cancel_after_wait(true);
    }
    /// Waits like [`Condvar::wait`] with cancellation masked for non-unwinding runtime callers.
    pub fn wait_masked<T>(self: &Condvar, guard: &MutexGuard<T>) {
        let _ = unsafe self.wait_raw(guard.lock_handle(), 0, false, runtime::WK_CONDVAR);
    }
    /// Non-generic condition-variable wait primitive returning the winning `WR_*` wake reason.
    ///
    /// Safety: Caller must hold `m` on entry; `m` is re-acquired before return.
    pub unsafe fn wait_raw(self: &Condvar, m: *mut RawMutex, deadline: u64, cancellable: bool, kind: i32) u32 {
        return self.wait_raw_ex(m, deadline, cancellable, kind, self.wq.get() as usize, 0, 0, 0);
    }
    /// Like [`Condvar::wait_raw`] with explicit deadlock-diagnostic target, holder, and counters.
    ///
    /// Safety: Caller must hold `m` on entry; `m` is re-acquired before return.
    @noinline
    @cold
    pub unsafe fn wait_raw_ex(
        self: &Condvar,
        m: *mut RawMutex,
        deadline: u64,
        cancellable: bool,
        kind: i32,
        obj: usize,
        holder: u64,
        aux_a: u64,
        aux_b: u64,
    ) u32 {
        let co = runtime::current();
        let mut eff_dl = deadline;
        if cancellable {
            let sd = if co != null {
                (*co).scope_deadline
            } else {
                runtime::current_deadline()
            };
            if unlikely(sd != 0 && (eff_dl == 0 || sd < eff_dl)) {
                eff_dl = sd;
            }
        }
        if unlikely(eff_dl != 0 && time::remaining_ns(eff_dl) == 0) {
            return runtime::WR_TIMEOUT;
        }
        if co != null {
            if sync_stats_on() {
                stat_add(&mut G_SYNC.cv_waits);
            }
            let wobj = if obj != 0 {
                obj
            } else {
                m as usize
            };
            runtime::wait_note_ex_co(co, kind, wobj, holder, aux_a, aux_b);
            let token = runtime::park_begin(co);
            let mut w = Waiter { co: co, token: token, arm: 0, next: null, claim: null, os: null };
            let wp = &mut w;
            self.register(wp);
            let reason = runtime::park_timed(token, eff_dl, commit_raw_unlock, m, cancellable);
            runtime::cancel_timer(co);
            raw_mutex_lock(m);
            self.unlink(wp);
            runtime::wait_clear_co(co);
            runtime::park_done(co);
            return reason;
        }
        if sync_stats_on() {
            stat_add(&mut G_SYNC.cv_blocks);
        }
        let mut word: i32 = 0;
        let mut w = Waiter { co: null, token: 0, arm: 0, next: null, claim: null, os: &mut word };
        let wp = &mut w;
        self.register(wp);
        raw_mutex_unlock(m);
        runtime::ext_wait_enter();
        runtime::replay_release();
        let reason = os_wait(&mut word, eff_dl);
        runtime::ext_wait_leave();
        raw_mutex_lock(m);
        self.unlink(wp);
        return reason;
    }
    /// Like [`Condvar::wait_raw_ex`], leaving `m` unlocked on return so lock-free fast paths
    /// avoid redundant re-locking after notification.
    ///
    /// Safety: Caller must hold `m` on entry and must not assume `m` is held on return.
    @noinline
    @cold
    pub unsafe fn wait_raw_ex_unlock(
        self: &Condvar,
        m: *mut RawMutex,
        deadline: u64,
        cancellable: bool,
        kind: i32,
        obj: usize,
        holder: u64,
        aux_a: u64,
        aux_b: u64,
    ) u32 {
        let co = runtime::current();
        let mut eff_dl = deadline;
        if cancellable {
            let sd = if co != null {
                (*co).scope_deadline
            } else {
                runtime::current_deadline()
            };
            if unlikely(sd != 0 && (eff_dl == 0 || sd < eff_dl)) {
                eff_dl = sd;
            }
        }
        if unlikely(eff_dl != 0 && time::remaining_ns(eff_dl) == 0) {
            raw_mutex_unlock(m);
            return runtime::WR_TIMEOUT;
        }
        if co != null {
            if sync_stats_on() {
                stat_add(&mut G_SYNC.cv_waits);
            }
            let wobj = if obj != 0 {
                obj
            } else {
                m as usize
            };
            runtime::wait_note_ex_co(co, kind, wobj, holder, aux_a, aux_b);
            let token = runtime::park_begin(co);
            let mut w = Waiter { co: co, token: token, arm: 0, next: null, claim: null, os: null };
            let wp = &mut w;
            self.register(wp);
            let reason = runtime::park_timed(token, eff_dl, commit_raw_unlock, m, cancellable);
            runtime::cancel_timer(co);
            if unlikely(reason != runtime::WR_NOTIFY) {
                raw_mutex_lock(m);
                self.unlink(wp);
                raw_mutex_unlock(m);
            }
            runtime::wait_clear_co(co);
            runtime::park_done(co);
            return reason;
        }
        if sync_stats_on() {
            stat_add(&mut G_SYNC.cv_blocks);
        }
        let mut word: i32 = 0;
        let mut w = Waiter { co: null, token: 0, arm: 0, next: null, claim: null, os: &mut word };
        let wp = &mut w;
        self.register(wp);
        raw_mutex_unlock(m);
        runtime::ext_wait_enter();
        runtime::replay_release();
        let reason = os_wait(&mut word, eff_dl);
        runtime::ext_wait_leave();
        raw_mutex_lock(m);
        self.unlink(wp);
        raw_mutex_unlock(m);
        return reason;
    }
    /// Appends externally owned waiter node `wp` to this queue for multi-queue waits (`select`).
    ///
    /// Safety: Caller must hold the paired mutex and call [`Condvar::unregister`] before `wp` dies.
    pub unsafe fn register(self: &Condvar, wp: *mut Waiter)
        requires wp != null
        ensures true
    {
        let q = self.wq.get();
        (*wp).next = null;
        if (*q).tail == null {
            (*q).head = wp;
        } else {
            (*(*q).tail).next = wp;
        }
        (*q).tail = wp;
        let cur = self.waiters.load(atomics::MemoryOrder::Relaxed);
        self.waiters.store(cur.wrapping_add(1), atomics::MemoryOrder::Release);
    }
    /// Removes a previously registered waiter node `wp` if still queued (no-op if already popped).
    ///
    /// Safety: Caller must hold the paired mutex.
    pub unsafe fn unregister(self: &Condvar, wp: *mut Waiter)
        requires wp != null
        ensures true
    {
        self.unlink(wp);
    }
    fn unlink(self: &Condvar, wp: *mut Waiter)
        requires wp != null
        ensures true
    {
        let q = self.wq.get();
        let mut prev: *mut Waiter = null;
        let mut cur = unsafe (*q).head;
        while cur != null && cur != wp {
            prev = cur;
            cur = unsafe (*cur).next;
        }
        if cur != wp {
            return;
        }
        if prev == null {
            unsafe (*q).head = unsafe (*wp).next;
        } else {
            unsafe (*prev).next = unsafe (*wp).next;
        }
        if unsafe (*q).tail == wp {
            unsafe (*q).tail = prev;
        }
        unsafe (*wp).next = null;
        let wcnt = self.waiters.load(atomics::MemoryOrder::Relaxed);
        self.waiters.store(wcnt.wrapping_sub(1), atomics::MemoryOrder::Release);
    }
    fn pop(self: &Condvar) *mut Waiter
        ensures |r| r == null || unsafe (*r).next == null
    {
        let q = self.wq.get();
        let wp = unsafe (*q).head;
        if wp == null {
            return null;
        }
        unsafe (*q).head = unsafe (*wp).next;
        if unsafe (*q).head == null {
            unsafe (*q).tail = null;
        }
        let cur = self.waiters.load(atomics::MemoryOrder::Relaxed);
        self.waiters.store(cur.wrapping_sub(1), atomics::MemoryOrder::Release);
        unsafe (*wp).next = null;
        return wp;
    }
    /// Wakes one queued waiter; call while holding the paired mutex.
    pub fn notify_one(self: &Condvar) {
        let q = self.wq.get();
        if likely(unsafe (*q).head == null) {
            if sync_stats_on() {
                stat_add(&mut unsafe G_SYNC.notifies_idle);
            }
            return;
        }
        self.notify_one_slow();
    }
    @noinline
    @cold
    fn notify_one_slow(self: &Condvar) {
        loop {
            let wp = self.pop();
            if wp == null {
                return;
            }
            if wake_waiter(wp) {
                return;
            }
        }
    }
    /// Wakes up to `n` live waiters in FIFO order; call while holding the paired mutex.
    pub fn notify_some(self: &Condvar, n: usize) {
        if n == 0 {
            return;
        }
        let q = self.wq.get();
        if likely(unsafe (*q).head == null) {
            if sync_stats_on() {
                stat_add(&mut unsafe G_SYNC.notifies_idle);
            }
            return;
        }
        if n == 1 {
            self.notify_one_slow();
            return;
        }
        self.wake_batch(n, false);
    }

    @noinline
    @cold
    fn wake_batch(self: &Condvar, limit: usize, all: bool) {
        let mut left = limit;
        let mut chead: *mut runtime::Coroutine = null;
        let mut ctail: *mut runtime::Coroutine = null;
        let mut ccount: i32 = 0;
        while all || left > 0 {
            let wp = self.pop();
            if wp == null {
                break;
            }
            publish_arm(wp);
            let co = unsafe (*wp).co;
            let mut won = false;
            if co != null {
                won = unsafe runtime::claim_wake(co, (*wp).token, runtime::WR_NOTIFY);
                if won {
                    unsafe (*co).run.next = null;
                    if ctail == null {
                        chead = co;
                    } else {
                        unsafe (*ctail).run.next = co as *mut runtime::Runnable;
                    }
                    ctail = co;
                    ccount = ccount + 1;
                }
            } else {
                let word = unsafe (*wp).os;
                won = unsafe atomic::cas_i32(word, 0, 1, false, 2, 0);
                if won {
                    unsafe sc_runtime::sc_rt_unpark_one(word);
                }
            }
            if sync_stats_on() {
                if won {
                    stat_add(&mut unsafe G_SYNC.wakes);
                } else {
                    stat_add(&mut unsafe G_SYNC.wakes_stale);
                }
            }
            if won && !all {
                left = left - 1;
            }
        }
        if ccount > 0 {
            unsafe runtime::run_claimed(chead, ctail, ccount);
        }
    }

    /// Wakes all queued waiters; call while holding the paired mutex.
    pub fn notify_all(self: &Condvar) {
        let q = self.wq.get();
        if likely(unsafe (*q).head == null) {
            return;
        }
        self.wake_batch(0, true);
    }
}

/// Protocol implemented by waitable primitives participating in multi-arm `select`.
///
/// Implementors guarantee `select_ready` is callable while holding `select_lock` without
/// re-acquiring it, and returns `true` only when the corresponding operation will not block.
pub interface Selectable {
    /// Returns the raw mutex guarding readiness state and `select_queue`.
    ///
    /// Safety: Returned pointer must remain valid for the lifetime of `self`.
    unsafe fn select_lock(self: &Self) *mut RawMutex;
    /// Returns the condition variable notified when readiness changes.
    ///
    /// Safety: Returned pointer must remain valid for the lifetime of `self`.
    unsafe fn select_queue(self: &Self) *const Condvar;
    /// Reports whether the arm can proceed immediately while `select_lock` is held.
    ///
    /// Safety: Caller must hold the lock returned by `select_lock`.
    unsafe fn select_ready(self: &Self) bool;
}

/// One-time initialization cell that runs a closure at most once across all threads and tasks.
@no_const
pub struct Once {
    done: atomics::Atomic<i32>,
    gate: Mutex<i32>,
}

unsafe extend Once as Send {}

unsafe extend Once as Sync {}

extend Once {
    /// Creates a new uninitialized [`Once`].
    pub fn new() Once {
        return Once { done: atomics::Atomic::<i32>::new(0), gate: Mutex::<i32>::new(0) };
    }
    /// Returns whether initialization has already completed.
    pub fn is_completed(self: &Once) bool {
        return self.done.load(atomics::MemoryOrder::Acquire) == 1;
    }
    /// Runs `f` once across all callers; subsequent callers return immediately via an Acquire load.
    pub fn call_once<F: fn move()>(self: &Once, f: F) {
        if likely(self.done.load(atomics::MemoryOrder::Acquire) == 1) {
            return;
        }
        self.call_once_slow(f);
    }
    @noinline
    @cold
    fn call_once_slow<F: fn move()>(self: &Once, f: F) {
        let _g = self.gate.lock();
        if self.done.load(atomics::MemoryOrder::Relaxed) == 0 {
            f();
            self.done.store(1, atomics::MemoryOrder::Release);
        }
    }
}

extend Once as Free {
    pub fn free(self: &mut Once) {
        self.gate.free();
    }
}

@platform(!wasm)
const WG_OS_SPINS: i32 = 64;

@platform(wasm)
const WG_OS_SPINS: i32 = 16;

// Shared `Arc`-owned core of `WaitGroup`: lock-free atomic `count` paired with a gated `Condvar`
// woken only when `count` hits 0 while `waiters > 0`.
@no_const
struct WaitGroupInner {
    pub count: atomics::Atomic<i64>,
    pub waiters: atomics::Atomic<i32>,
    pub gate: Mutex<i32>,
    pub cv: Condvar,
}

@noinline
@cold
fn wg_done_slow(inner: &WaitGroupInner, prev: i64)
    panics if true
{
    if prev <= 0 {
        panic("WaitGroup::done called more times than add");
    }
    atomic::fence(4);
    if inner.waiters.load(atomics::MemoryOrder::Acquire) == 0 {
        return;
    }
    let _g = inner.gate.lock();
    inner.cv.notify_all();
}

@noinline
@cold
fn wg_wait_slow(inner: &WaitGroupInner, cancellable: bool) bool {
    if runtime::current() == null {
        let mut spins: i32 = 0;
        while spins < WG_OS_SPINS {
            if inner.count.load(atomics::MemoryOrder::Acquire) <= 0 {
                return true;
            }
            sc_runtime::sc_rt_cpu_relax();
            spins = spins + 1;
        }
    }
    let _ = inner.waiters.fetch_add(1, atomics::MemoryOrder::SeqCst);
    defer {
        let _ = inner.waiters.fetch_sub(1, atomics::MemoryOrder::Release);
    }
    let g = inner.gate.lock();
    while inner.count.load(atomics::MemoryOrder::Acquire) > 0 {
        let r = unsafe inner.cv.wait_raw(g.lock_handle(), 0, cancellable, runtime::WK_WAIT_GROUP);
        if cancellable && (r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN) {
            return false;
        }
    }
    return true;
}

@noinline
@cold
fn wg_wait_timeout_slow(inner: &WaitGroupInner, d: time::Duration) bool {
    let deadline = time::deadline_in(d);
    let _ = inner.waiters.fetch_add(1, atomics::MemoryOrder::SeqCst);
    defer {
        let _ = inner.waiters.fetch_sub(1, atomics::MemoryOrder::Release);
    }
    let g = inner.gate.lock();
    while inner.count.load(atomics::MemoryOrder::Acquire) > 0 {
        if time::remaining_ns(deadline) == 0 {
            return false;
        }
        let r = unsafe inner.cv.wait_raw(g.lock_handle(), deadline, true, runtime::WK_WAIT_GROUP);
        if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
            let _ = runtime::cancel_after_wait(true);
            return false;
        }
    }
    return true;
}

/// Reference-counted task completion counter: `add` before launching, `done` on completion,
/// `wait` until the count reaches zero.
@no_const
pub struct WaitGroup {
    inner: arc::Arc<WaitGroupInner>,
}

extend WaitGroup {
    /// Creates a new [`WaitGroup`] with count `0`.
    pub fn new() WaitGroup {
        return WaitGroup {
            inner: arc::Arc::<WaitGroupInner>::new(
                WaitGroupInner {
                    count: atomics::Atomic::<i64>::new(0),
                    waiters: atomics::Atomic::<i32>::new(0),
                    gate: Mutex::<i32>::new(0),
                    cv: Condvar::new(),
                },
            ),
        };
    }
    /// Returns another handle sharing the same counter.
    pub fn clone(self: &WaitGroup) WaitGroup {
        return WaitGroup { inner: self.inner.clone() };
    }
    /// Adds `n` to the outstanding task count (call before spawning those tasks).
    pub fn add(self: &WaitGroup, n: i64) {
        let inner = self.inner.get();
        let _ = inner.count.fetch_add(n, atomics::MemoryOrder::Relaxed);
    }
    /// Decrements the outstanding count by one and wakes all waiters if it reaches zero.
    ///
    /// Panics: If the count would drop below zero.
    pub fn done(self: &WaitGroup)
        panics if true
    {
        let inner = self.inner.get();
        let prev = inner.count.fetch_sub(1, atomics::MemoryOrder::AcqRel);
        if likely(prev > 1) {
            return;
        }
        wg_done_slow(inner, prev);
    }
    /// Waits for the count to reach zero with cancellation masked for non-unwinding callers.
    pub fn wait_masked(self: &WaitGroup) {
        let inner = self.inner.get();
        if likely(inner.count.load(atomics::MemoryOrder::Acquire) <= 0) {
            return;
        }
        let _ = wg_wait_slow(inner, false);
    }
    /// Waits until the count reaches zero, returning early with the count unchanged if cancelled.
    pub fn wait(self: &WaitGroup) {
        let inner = self.inner.get();
        if likely(inner.count.load(atomics::MemoryOrder::Acquire) <= 0) {
            return;
        }
        if !wg_wait_slow(inner, true) {
            let _ = runtime::cancel_after_wait(true);
        }
    }
    /// Waits up to `d` for the count to reach zero, returning `false` on timeout or cancellation.
    pub fn wait_timeout(self: &WaitGroup, d: time::Duration) bool {
        let inner = self.inner.get();
        if likely(inner.count.load(atomics::MemoryOrder::Acquire) <= 0) {
            return true;
        }
        return wg_wait_timeout_slow(inner, d);
    }
}

extend WaitGroup as Free {
    pub fn free(self: &mut WaitGroup) {
        self.inner.free();
    }
}

// Mutex-guarded arrival counter and epoch generation for `Barrier`.
@no_const
struct BarrierState
    invariant self.arrived >= 0
{
    arrived: i64, // participants arrived in the current `generation` (`< threshold`)
    generation: i64, // incremented each time `arrived` reaches `threshold` to prevent spurious re-entry
    broken: bool, // set if a waiting participant is cancelled, releasing remaining waiters with error
}

// Shared `Arc`-owned core of `Barrier` pairing `BarrierState`, wakeup `Condvar`, and fixed `threshold`.
@no_const
struct BarrierInner {
    pub state: Mutex<BarrierState>,
    pub cv: Condvar,
    pub threshold: i64,
}

/// Reusable synchronization barrier releasing `n` participants together per generation.
@no_const
pub struct Barrier {
    inner: arc::Arc<BarrierInner>,
}

extend Barrier {
    /// Creates a barrier requiring `n` participants per generation.
    ///
    /// Panics: If `n <= 0`.
    pub fn new(n: i64) Barrier
        panics if true
    {
        return Barrier {
            inner: arc::Arc::<BarrierInner>::new(
                BarrierInner {
                    state: Mutex::<BarrierState>::new(BarrierState { arrived: 0, generation: 0, broken: false }),
                    cv: Condvar::new(),
                    threshold: n,
                },
            ),
        };
    }
    /// Returns another handle sharing the same barrier.
    pub fn clone(self: &Barrier) Barrier
        panics if true
    {
        return Barrier { inner: self.inner.clone() };
    }
    /// Blocks until `n` participants arrive, returning `true` on completion or `false` if broken
    /// by a cancelled participant (remains broken until [`Barrier::reset`]).
    pub fn wait(self: &Barrier) bool
        panics if true
    {
        let inner = self.inner.get();
        let mut g = inner.state.lock();
        let gen = {
            let s = g.get_mut();
            if s.broken {
                return false;
            }
            let cur_gen = s.generation;
            if inner.threshold <= 1 || s.arrived >= inner.threshold - 1 {
                s.arrived = 0;
                s.generation = s.generation.wrapping_add(1);
                inner.cv.notify_all();
                return true;
            }
            s.arrived = s.arrived + 1;
            cur_gen
        };
        while g.get().generation == gen && !g.get().broken {
            let r = unsafe inner.cv.wait_raw(g.lock_handle(), 0, true, runtime::WK_BARRIER);
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                let s = g.get_mut();
                s.broken = true;
                inner.cv.notify_all();
                let _ = runtime::cancel_after_wait(true);
                return false;
            }
        }
        return !g.get().broken;
    }
    /// Clears a broken barrier and begins a fresh generation.
    pub fn reset(self: &Barrier)
        panics if true
    {
        let inner = self.inner.get();
        let mut g = inner.state.lock();
        let s = g.get_mut();
        s.arrived = 0;
        s.generation = s.generation.wrapping_add(1);
        s.broken = false;
        inner.cv.notify_all();
    }
}

extend Barrier as Free {
    pub fn free(self: &mut Barrier) {
        self.inner.free();
    }
}

// Shared `Arc`-owned core of `Semaphore`: lock-free `permits` counter with gated `Condvar` slow path.
@no_const
struct SemaphoreInner {
    pub permits: atomics::Atomic<i64>,
    pub waiters: atomics::Atomic<i32>,
    pub gate: Mutex<i32>,
    pub cv: Condvar,
}

fn sem_try_take(inner: &SemaphoreInner) bool {
    let mut cur = inner.permits.load(atomics::MemoryOrder::Relaxed);
    while cur > 0 {
        if inner.permits.compare_exchange_weak(
            cur,
            cur - 1,
            atomics::MemoryOrder::Acquire,
            atomics::MemoryOrder::Relaxed,
        ) {
            return true;
        }
        cur = inner.permits.load(atomics::MemoryOrder::Relaxed);
    }
    return false;
}

@noinline
@cold
fn sem_acquire_slow(inner: &SemaphoreInner, cancellable: bool) bool
    panics if true
{
    let _ = inner.waiters.fetch_add(1, atomics::MemoryOrder::SeqCst);
    defer {
        let _ = inner.waiters.fetch_sub(1, atomics::MemoryOrder::Release);
    }
    let g = inner.gate.lock();
    while !sem_try_take(inner) {
        let r = unsafe inner.cv.wait_raw(g.lock_handle(), 0, cancellable, runtime::WK_SEMAPHORE);
        if cancellable && (r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN) {
            return false;
        }
    }
    return true;
}

@noinline
@cold
fn sem_acquire_timeout_slow(inner: &SemaphoreInner, d: time::Duration) bool
    panics if true
{
    let deadline = time::deadline_in(d);
    let _ = inner.waiters.fetch_add(1, atomics::MemoryOrder::SeqCst);
    defer {
        let _ = inner.waiters.fetch_sub(1, atomics::MemoryOrder::Release);
    }
    let g = inner.gate.lock();
    while !sem_try_take(inner) {
        if time::remaining_ns(deadline) == 0 {
            return false;
        }
        let r = unsafe inner.cv.wait_raw(g.lock_handle(), deadline, true, runtime::WK_SEMAPHORE);
        if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
            let _ = runtime::cancel_after_wait(true);
            return false;
        }
    }
    return true;
}

@noinline
@cold
fn sem_release_slow(inner: &SemaphoreInner)
    panics if true
{
    let _g = inner.gate.lock();
    inner.cv.notify_one();
}

/// Reference-counted task-aware counting semaphore bounding concurrent access.
@no_const
pub struct Semaphore {
    inner: arc::Arc<SemaphoreInner>,
}

extend Semaphore {
    /// Creates a semaphore initialized with `permits` permits (negative values clamp to `0`).
    pub fn new(permits: i64) Semaphore
        panics if true
    {
        let init = if permits < 0 {
            0
        } else {
            permits
        };
        return Semaphore {
            inner: arc::Arc::<SemaphoreInner>::new(
                SemaphoreInner {
                    permits: atomics::Atomic::<i64>::new(init),
                    waiters: atomics::Atomic::<i32>::new(0),
                    gate: Mutex::<i32>::new(0),
                    cv: Condvar::new(),
                },
            ),
        };
    }
    /// Returns another handle sharing the same permit pool.
    pub fn clone(self: &Semaphore) Semaphore
        panics if true
    {
        return Semaphore { inner: self.inner.clone() };
    }
    /// Acquires one permit with cancellation masked for non-unwinding runtime callers.
    pub fn acquire_masked(self: &Semaphore)
        panics if true
    {
        let inner = self.inner.get();
        if likely(sem_try_take(inner)) {
            return;
        }
        let _ = sem_acquire_slow(inner, false);
    }
    /// Acquires one permit, parking until available; returns without a permit if cancelled.
    pub fn acquire(self: &Semaphore)
        panics if true
    {
        let inner = self.inner.get();
        if likely(sem_try_take(inner)) {
            return;
        }
        if !sem_acquire_slow(inner, true) {
            let _ = runtime::cancel_after_wait(true);
        }
    }
    /// Attempts to acquire one permit within `d`, returning `false` on timeout or cancellation.
    pub fn acquire_timeout(self: &Semaphore, d: time::Duration) bool
        panics if true
    {
        let inner = self.inner.get();
        if likely(sem_try_take(inner)) {
            return true;
        }
        return sem_acquire_timeout_slow(inner, d);
    }
    /// Attempts to acquire one permit without waiting, returning `true` if one was taken.
    pub fn try_acquire(self: &Semaphore) bool {
        return sem_try_take(self.inner.get());
    }
    /// Releases one permit and wakes one parked waiter, if any.
    pub fn release(self: &Semaphore)
        panics if true
    {
        let inner = self.inner.get();
        let _ = inner.permits.fetch_add(1, atomics::MemoryOrder::Release);
        atomic::fence(4);
        if likely(inner.waiters.load(atomics::MemoryOrder::Acquire) == 0) {
            return;
        }
        sem_release_slow(inner);
    }
}

extend Semaphore as Free {
    pub fn free(self: &mut Semaphore) {
        self.inner.free();
    }
}
