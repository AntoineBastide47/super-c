// One-shot single-value channel: one affine `Sender<T>` delivers at most one value to one
// affine `Receiver<T>`. Import with `import std::parallel::oneshot;`.
//
// Dropping `Sender<T>` without calling `send` closes the channel and wakes a waiting receiver
// with `None`. Dropping `Receiver<T>` before `send` makes `send` return `Err(value)` so
// ownership is never lost. Waits are task-aware and honor cancellation and `task::within`.

import std::parallel::arc as arc;
import std::parallel::runtime as runtime;
import std::parallel::sync as sync;
import std::time as time;

struct OneshotState<T> {
    value: Option<T>,
    sent: bool,
    sender_closed: bool,
    receiver_closed: bool,
}

struct OneshotInner<T> {
    state: sync::Mutex<OneshotState<T>>,
    cv: sync::Condvar,
}

/// The sending half of a one-shot channel. Consumed on `send`; dropping closes the channel.
pub struct Sender<T: Send> {
    inner: arc::Arc<OneshotInner<T>>,
}

/// The receiving half of a one-shot channel. Consumed on `recv` / `recv_until` / `recv_timeout`.
pub struct Receiver<T: Send> {
    inner: arc::Arc<OneshotInner<T>>,
}

/// Create a paired one-shot `(Sender<T>, Receiver<T>)`.
pub fn channel<T: Send>() (Sender<T>, Receiver<T>) {
    let inner = arc::Arc::<OneshotInner<T>>::new(
        OneshotInner::<T> {
            state: sync::Mutex::<OneshotState<T>>::new(
                OneshotState::<T> { value: None, sent: false, sender_closed: false, receiver_closed: false },
            ),
            cv: sync::Condvar::new(),
        },
    );
    let rx_inner = inner.clone();
    return (Sender::<T> { inner: inner }, Receiver::<T> { inner: rx_inner });
}

fn effective_deadline(deadline: u64) u64 {
    let sd = runtime::current_deadline();
    if deadline == 0 {
        return sd;
    }
    if sd != 0 && sd < deadline {
        return sd;
    }
    return deadline;
}

extend<T: Send> Sender<T> {
    /// Deliver `value` to the receiver (at most once). Returns `Err(value)` if already sent
    /// or if the receiver was already dropped.
    pub fn send(self: &mut Sender<T>, value: T) Result<Unit, T> {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        if st.sent || st.sender_closed || st.receiver_closed {
            st.sender_closed = true;
            return Err(value);
        }
        st.value = Some(value);
        st.sent = true;
        st.sender_closed = true;
        self.inner.get().cv.notify_one();
        return Ok(Unit {});
    }

    /// Close this sender without delivering a value, waking any waiting receiver with `None`.
    pub fn close(self: &mut Sender<T>) {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        if !st.sender_closed {
            st.sender_closed = true;
            self.inner.get().cv.notify_one();
        }
    }

    /// True once the paired receiver has been dropped.
    pub fn is_closed(self: &Sender<T>) bool {
        let g = self.inner.get().state.lock();
        return g.get().receiver_closed;
    }
}

extend<T: Send> Sender<T> as Free {
    pub fn free(self: &mut Sender<T>) {
        {
            let mut g = self.inner.get().state.lock();
            let st = g.get_mut();
            if !st.sender_closed {
                st.sender_closed = true;
                self.inner.get().cv.notify_one();
            }
        }
        self.inner.free();
    }
}

extend<T: Send> Receiver<T> {
    /// Wait until a value arrives or the sender drops. Returns `None` if the sender dropped
    /// without sending, the value was already taken, the task was cancelled, or an active
    /// `task::within` deadline expired.
    pub fn recv(self: &mut Receiver<T>) Option<T> {
        return self.recv_until(0);
    }

    /// Wait until a value arrives, the sender drops, or `deadline` (a `time::deadline_in`
    /// timestamp; 0 means unbounded) passes.
    pub fn recv_until(self: &mut Receiver<T>, deadline: u64) Option<T> {
        let eff_dl = effective_deadline(deadline);
        let mut g = self.inner.get().state.lock();
        loop {
            if g.get().sent {
                let st = g.get_mut();
                st.receiver_closed = true;
                return st.value.take();
            }
            if g.get().sender_closed {
                g.get_mut().receiver_closed = true;
                return None;
            }
            if eff_dl != 0 && time::remaining_ns(eff_dl) == 0 {
                return None;
            }
            let ok = if eff_dl == 0 {
                self.inner.get().cv.wait(&g)
            } else {
                self.inner.get().cv.wait_until(&g, eff_dl)
            };
            if !ok {
                return None;
            }
        }
    }

    /// Wait up to `d` for a value.
    pub fn recv_timeout(self: &mut Receiver<T>, d: time::Duration) Option<T> {
        return self.recv_until(time::deadline_in(d));
    }

    /// Take the value if it has already been sent, without blocking.
    pub fn try_recv(self: &mut Receiver<T>) Option<T> {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        if st.sent {
            return st.value.take();
        }
        return None;
    }

    /// True once a value has been sent or the sender has dropped.
    pub fn is_ready(self: &Receiver<T>) bool {
        let g = self.inner.get().state.lock();
        let st = g.get();
        return st.sent || st.sender_closed;
    }
}

extend<T: Send> Receiver<T> as Free {
    pub fn free(self: &mut Receiver<T>) {
        {
            let mut g = self.inner.get().state.lock();
            let st = g.get_mut();
            st.receiver_closed = true;
            let _ = st.value.take();
        }
        self.inner.free();
    }
}
