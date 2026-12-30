// Multi-channel wait multiplexer (`Selector`) backing the `select` statement.
// Registers one stack-allocated waiter node per armed `Selectable` sharing a single wake token (or
// OS futex word off the pool), locking armed mutexes in ascending pointer order to prevent deadlock.
// Simultaneously ready arms are chosen uniformly at random; waking from sleep prefers the arm named
// by the winning notifier. Selectors borrow armed endpoints and must not outlive them.
import std::parallel::sync as sync;
import std::parallel::channel as channel;
import std::parallel::runtime as runtime;
import std::time;
import std::parallel::platform as platform;

/// Maximum number of operations a single [`Selector`] can arm simultaneously.
pub const MAX_ARMS: usize = 16;

/// Outcome of a [`Selector`] wait or poll operation.
pub enum Selected {
    Ready(usize), /// arm at the given registration index became ready
    TimedOut, /// deadline expired, task was cancelled, or `poll` found no ready arm
}

// Registered readiness arm inside a `Selector` wait set pairing a channel/primitive endpoint
// with its readiness predicate, wait mutex/condvar pointers, and intrusive `Waiter` node.
@no_const
struct Arm {
    pub obj: *const void, // type-erased endpoint pointer passed to `ready`
    pub ready: fn(*const void) bool, // non-blocking readiness check evaluated under `raw`
    pub raw: *mut sync::RawMutex, // endpoint wait-queue mutex
    pub cv: *const sync::Condvar, // endpoint condition variable where `w` is linked while waiting
    pub w: sync::Waiter, // intrusive waiter node linked into `cv`
}

/// Reusable multiplexer that waits until any armed [`sync::Selectable`] operation can proceed.
///
/// Ownership: holds raw pointers to armed endpoints; must not outlive them.
@no_const
pub struct Selector {
    arms: [Arm; MAX_ARMS],
    order: [usize; MAX_ARMS],
    n: usize,
    woken: i32,
    rng: u64,
    winner: i64,
    cursor: usize,
}

fn iface_ready<S: sync::Selectable>(p: *const void) bool {
    let s = p as *const S;
    return unsafe (*s).select_ready();
}

fn commit_unlock_all(p: *mut void) {
    let s = p as *mut Selector;
    unsafe (*s).unlock_all();
}

extend Selector {
    /// Create an empty selector with no armed operations.
    pub fn new() Selector {
        let empty = Arm {
            obj: null,
            ready: null,
            raw: null,
            cv: null,
            w: sync::Waiter { co: null, token: 0, arm: 0, next: null, claim: null, os: null },
        };
        return Selector {
            arms: [empty; MAX_ARMS],
            order: [0usize; MAX_ARMS],
            n: 0,
            woken: 0,
            rng: 0,
            winner: 0,
            cursor: 0,
        };
    }
    /// Arm any `sync::Selectable` endpoint and return its zero-based arm index.
    ///
    /// Panics: more than [`MAX_ARMS`] operations are armed.
    pub fn arm<S: sync::Selectable>(self: &mut Selector, s: &S) usize {
        return unsafe self.push(s, iface_ready::<S>, s.select_lock(), s.select_queue());
    }
    /// Arm a channel receive on `rx` and return its arm index.
    ///
    /// Panics: more than [`MAX_ARMS`] operations are armed.
    pub fn arm_recv<T>(self: &mut Selector, rx: &channel::Receiver<T>) usize {
        return self.arm(rx);
    }
    /// Arm a channel send on `tx` and return its arm index.
    ///
    /// Panics: more than [`MAX_ARMS`] operations are armed.
    pub fn arm_send<T>(self: &mut Selector, tx: &channel::Sender<T>) usize {
        return self.arm(tx);
    }
    /// Return the number of currently armed operations.
    pub fn len(self: &Selector) usize {
        return self.n;
    }
    /// Remove all armed operations so the selector can be reused for a new set.
    pub fn clear(self: &mut Selector) {
        self.n = 0;
        self.woken = 0;
    }
    /// Wait indefinitely until an armed operation becomes ready, or until task cancellation.
    ///
    /// Panics: no arms are registered.
    pub fn wait(self: &mut Selector) Selected {
        return self.wait_deadline(0);
    }
    /// Wait up to `d` for an armed operation to become ready.
    pub fn wait_timeout(self: &mut Selector, d: time::Duration) Selected {
        return self.wait_deadline(time::deadline_in(d));
    }
    /// Wait until monotonic `deadline` (`0` waits forever) for an armed operation to become ready.
    ///
    /// Panics: no arms are registered and `deadline == 0`.
    pub fn wait_deadline(self: &mut Selector, deadline: u64) Selected {
        loop {
            let hit = self.ready_now();
            switch hit {
                Ready(i) => {
                    return Ready(i);
                },
                TimedOut => {},
            }
            if deadline != 0 && time::remaining_ns(deadline) == 0 {
                return TimedOut;
            }
            let r = self.block(deadline);
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                return TimedOut;
            }
        }
    }
    /// Poll all armed operations once without blocking.
    pub fn poll(self: &mut Selector) Selected {
        return self.ready_now();
    }
    fn ready_now(self: &mut Selector) Selected {
        let hint = self.woken - 1;
        self.woken = 0;
        if hint >= 0 && hint < self.n as i32 && self.arm_ready(hint as usize) {
            return Ready(hint as usize);
        }
        let mut ready: [usize; MAX_ARMS] = [0usize; MAX_ARMS];
        let mut c: usize = 0;
        for i in 0..self.n {
            if self.arm_ready(i) {
                ready[c] = i;
                c = c + 1;
            }
        }
        if c == 0 {
            return TimedOut;
        }
        if c == 1 {
            return Ready(ready[0]);
        }
        let pick = (self.next_rand() % c as u64) as usize;
        return Ready(ready[pick]);
    }
    fn arm_ready(self: &Selector, i: usize) bool {
        let f = self.arms[i].ready;
        if f == null {
            return false;
        }
        let raw = self.arms[i].raw;
        unsafe sync::raw_mutex_lock(raw);
        let r = f(self.arms[i].obj);
        unsafe sync::raw_mutex_unlock(raw);
        return r;
    }
    fn block(self: &mut Selector, deadline: u64) u32 {
        if self.n == 0 {
            if deadline == 0 {
                panic("select: waiting on no arms with no deadline");
            }
            runtime::sleep_ns(time::remaining_ns(deadline) as i64);
            return runtime::WR_NONE;
        }
        let co = runtime::current();
        self.lock_all();
        for i in 0..self.n {
            let f = self.arms[i].ready;
            if f != null && f(self.arms[i].obj) {
                self.unlock_all();
                return runtime::WR_NONE;
            }
        }
        let mut token: u32 = 0;
        if co != null {
            runtime::wait_note(runtime::WK_SELECT, self as usize);
            // Must run after `lock_all`: a contended mutex park would invalidate an earlier token.
            token = unsafe runtime::park_begin(co);
        }
        self.woken = 0;
        let claim = &mut self.woken;
        let mut word: i32 = 0;
        for i in 0..self.n {
            self.arms[i].w = sync::Waiter {
                co: co,
                token: token,
                arm: (i + 1) as i32,
                next: null,
                claim: claim,
                os: &mut word,
            };
            let cv = self.arms[i].cv;
            let wp = &mut self.arms[i].w;
            unsafe (*cv).register(wp);
        }
        let mut reason = runtime::WR_NONE;
        if co != null {
            reason = unsafe runtime::park_timed(token, deadline, commit_unlock_all, self, true);
            if deadline != 0 {
                unsafe runtime::cancel_timer(co);
            }
        } else {
            self.unlock_all();
            runtime::replay_release();
            reason = unsafe sync::os_wait(&mut word, deadline);
        }
        for i in 0..self.n {
            let cv = self.arms[i].cv;
            let raw = self.arms[i].raw;
            unsafe sync::raw_mutex_lock(raw);
            let wp = &mut self.arms[i].w;
            unsafe (*cv).unregister(wp);
            unsafe sync::raw_mutex_unlock(raw);
        }
        if co == null {
            return reason;
        }
        runtime::wait_clear();
        unsafe runtime::park_done(co);
        if reason != runtime::WR_NOTIFY && runtime::cancel_after_wait(true) {
            reason = runtime::WR_CANCEL;
        }
        return reason;
    }
    // Lock all unique armed mutexes in ascending pointer order to guarantee deadlock freedom.
    fn lock_all(self: &mut Selector) {
        for i in 0..self.n {
            let mut j = i;
            while j > 0 && self.arms[self.order[j - 1]].raw as usize > self.arms[i].raw as usize {
                self.order[j] = self.order[j - 1];
                j = j - 1;
            }
            self.order[j] = i;
        }
        for k in 0..self.n {
            let i = self.order[k];
            if k > 0 && self.arms[i].raw == self.arms[self.order[k - 1]].raw {
                continue;
            }
            unsafe sync::raw_mutex_lock(self.arms[i].raw);
        }
    }
    /// Release all deduplicated locks acquired by `lock_all`; runtime park-handoff hook.
    pub fn unlock_all(self: &Selector) {
        for k in 0..self.n {
            let i = self.order[k];
            if k > 0 && self.arms[i].raw == self.arms[self.order[k - 1]].raw {
                continue;
            }
            unsafe sync::raw_mutex_unlock(self.arms[i].raw);
        }
    }
    /// Append a type-erased selectable arm and return its index; internal linkage hook for [`Selector::arm`].
    ///
    /// Safety: `obj`, `raw`, and `cv` must remain valid until this selector is cleared or dropped, and `ready` must expect `obj` under `raw`.
    /// Panics: [`MAX_ARMS`] arms are already registered.
    pub unsafe fn push(
        self: &mut Selector,
        obj: *const void,
        ready: fn(*const void) bool,
        raw: *mut sync::RawMutex,
        cv: *const sync::Condvar,
    ) usize {
        if self.n == MAX_ARMS {
            panic("select: too many arms");
        }
        let i = self.n;
        self.arms[i].obj = obj;
        self.arms[i].ready = ready;
        self.arms[i].raw = raw;
        self.arms[i].cv = cv;
        self.n = i + 1;
        return i;
    }
    /// Record the winning arm from a `select` wait and reset the lowering cursor.
    pub fn settle(self: &mut Selector, hit: Selected) {
        self.winner = (switch hit {
            Ready(i) => (i + 1) as i64,
            TimedOut => 0i64,
        });
        self.cursor = 0;
    }
    /// Return `true` if the next arm in registration order won the wait and advance the lowering cursor.
    pub fn take_turn(self: &mut Selector) bool {
        let hit = (self.cursor + 1) as i64 == self.winner;
        self.cursor = self.cursor + 1;
        return hit;
    }
    fn next_rand(self: &mut Selector) u64 {
        let mut r = self.rng;
        if r == 0 {
            r = platform::now_ns() ^ runtime::current_id() << 17 | 1;
        }
        r = r ^ r << 13;
        r = r ^ r >> 7;
        r = r ^ r << 17;
        self.rng = r;
        return r;
    }
}

/// Construct a [`Selector`] for a lowered `select` statement; compiler lowering shim.
pub fn sugar_new() Selector {
    return Selector::new();
}

/// Arm a receive operation on `sel`; compiler lowering shim.
pub fn sugar_arm_recv<T>(sel: &mut Selector, rx: &channel::Receiver<T>) {
    let _ = sel.arm_recv(rx);
}

/// Arm a send operation on `sel`; compiler lowering shim.
pub fn sugar_arm_send<T>(sel: &mut Selector, tx: &channel::Sender<T>) {
    let _ = sel.arm_send(tx);
}

/// Wait on `sel` and record the winning arm; compiler lowering shim.
pub fn sugar_wait(sel: &mut Selector) {
    let hit = sel.wait();
    sel.settle(hit);
}

/// Wait on `sel` up to `d` and record the winning arm; compiler lowering shim.
pub fn sugar_wait_timeout(sel: &mut Selector, d: time::Duration) {
    let hit = sel.wait_timeout(d);
    sel.settle(hit);
}

/// Poll `sel` without blocking and record the winning arm; compiler lowering shim.
pub fn sugar_poll(sel: &mut Selector) {
    let hit = sel.poll();
    sel.settle(hit);
}

/// Return `true` if the next registered arm won and advance the cursor; compiler lowering shim.
pub fn sugar_won(sel: &mut Selector) bool {
    return sel.take_turn();
}

/// Perform a non-blocking receive after a receive arm wins; compiler lowering shim.
pub fn sugar_recv<T>(rx: &channel::Receiver<T>) Option<T> {
    return rx.try_recv();
}

/// Perform a non-blocking send after a send arm wins; compiler lowering shim.
pub fn sugar_send<T>(tx: &channel::Sender<T>, value: T) channel::SendResult<T> {
    return tx.try_send(value);
}
