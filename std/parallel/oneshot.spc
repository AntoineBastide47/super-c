// Single-use one-shot channel transferring at most one `T` between a `Sender<T>` and `Receiver<T>`.
// Dropping `Sender` without sending wakes a waiting receiver with `None`; dropping `Receiver` before
// sending causes `Sender::send` to return `Err(value)`. All waits honor task cancellation and
// `task::within` deadlines.
import std::parallel::arc as arc;
import std::parallel::runtime as runtime;
import std::parallel::sync as sync;
import std::time as time;

// Mutex-guarded state of a single-use `oneshot` channel tracking value transfer and endpoint closure.
struct OneshotState<T> {
    value: Option<T>,
    sent: bool,
    sender_closed: bool,
    receiver_closed: bool,
}

// Shared `Arc`-owned core pairing `OneshotState<T>` with the receiver wakeup `Condvar`.
struct OneshotInner<T> {
    state: sync::Mutex<OneshotState<T>>,
    cv: sync::Condvar,
}

/// Sending half of a one-shot channel delivering at most one value; dropping closes the channel.
pub struct Sender<T: Send> {
    inner: arc::Arc<OneshotInner<T>>,
}

/// Receiving half of a one-shot channel waiting for a single value from its paired [`Sender`].
pub struct Receiver<T: Send> {
    inner: arc::Arc<OneshotInner<T>>,
}

/// Create a paired one-shot `(Sender<T>, Receiver<T>)` channel.
///
/// ```superc
/// # import std::parallel::oneshot;
/// # fn main() i32 {
/// let (mut tx, mut rx) = oneshot::channel::<i32>();
/// assert(tx.send(7).is_ok());
/// assert(rx.recv() == Some(7));
/// # return 0;
/// # }
/// ```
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
    /// Deliver `value` to the paired receiver at most once, returning `Err(value)` if already sent,
    /// closed, or the receiver has dropped.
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

    /// Close this sender without sending, waking a waiting receiver with `None`.
    pub fn close(self: &mut Sender<T>) {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        if !st.sender_closed {
            st.sender_closed = true;
            self.inner.get().cv.notify_one();
        }
    }

    /// Return `true` once the paired [`Receiver`] has been dropped or consumed.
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
    /// Wait for the value or sender closure, returning `None` if dropped unsent, already consumed,
    /// cancelled, or an active `task::within` deadline expires.
    pub fn recv(self: &mut Receiver<T>) Option<T> {
        return self.recv_until(0);
    }

    /// Wait until monotonic `deadline` (`0` means unbounded) for a value or sender closure.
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

    /// Wait up to `d` for a value or sender closure.
    pub fn recv_timeout(self: &mut Receiver<T>, d: time::Duration) Option<T> {
        return self.recv_until(time::deadline_in(d));
    }

    /// Take the value without blocking if already sent, else return `None`.
    pub fn try_recv(self: &mut Receiver<T>) Option<T> {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        if st.sent {
            return st.value.take();
        }
        return None;
    }

    /// Return `true` if a value has been sent or the sender has closed.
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
