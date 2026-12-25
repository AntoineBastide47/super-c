// Single-producer multi-consumer latest-value watch channel (`Sender<T>`, `Receiver<T>`).
// Intermediate writes between observations coalesce to the newest value tracked by a monotonic
// version counter. All waits are task-aware and honor cancellation and `task::within` deadlines.
import std::parallel::arc as arc;
import std::parallel::runtime as runtime;
import std::parallel::sync as sync;
import std::time as time;

// Mutex-guarded latest value and monotonic change counter backing a `watch` channel.
struct WatchState<T> {
    value: T,
    version: u64, // incremented on every `send`; receivers track their last seen version
    receivers: usize,
    closed: bool, // true once the sole `Sender` drops
}

// Shared `Arc`-owned core of a `watch` channel pairing `WatchState<T>` with a broadcast `Condvar`.
struct WatchInner<T> {
    state: sync::Mutex<WatchState<T>>,
    cv: sync::Condvar,
}

/// Publishing half of a watch channel; dropping closes the channel and wakes waiting receivers.
pub struct Sender<T: Send + Clone> {
    inner: arc::Arc<WatchInner<T>>,
}

/// Cloneable observing half of a watch channel tracking the last version observed.
pub struct Receiver<T: Send + Clone> {
    inner: arc::Arc<WatchInner<T>>,
    seen: u64,
}

/// Create a watch channel initialized with `initial` (version 0 already marked seen on the initial receiver).
pub fn channel<T: Send + Clone>(initial: T) (Sender<T>, Receiver<T>) {
    let inner = arc::Arc::<WatchInner<T>>::new(
        WatchInner::<T> {
            state: sync::Mutex::<WatchState<T>>::new(
                WatchState::<T> { value: initial, version: 0, receivers: 1, closed: false },
            ),
            cv: sync::Condvar::new(),
        },
    );
    let rx_inner = inner.clone();
    return (Sender::<T> { inner: inner }, Receiver::<T> { inner: rx_inner, seen: 0 });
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

extend<T: Send + Clone> Sender<T> {
    /// Publish `value`, increment the version, and wake all waiting receivers; returns `true` if any receiver is live.
    pub fn send(self: &Sender<T>, value: T) bool {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        st.value = value;
        st.version = st.version.wrapping_add(1);
        let has_rx = st.receivers > 0;
        self.inner.get().cv.notify_all();
        return has_rx;
    }

    /// Return a clone of the latest published value.
    pub fn get(self: &Sender<T>) T {
        let g = self.inner.get().state.lock();
        return g.get().value.clone();
    }

    /// Create a new [`Receiver`] positioned at the current version.
    pub fn subscribe(self: &Sender<T>) Receiver<T> {
        let ver: u64;
        {
            let mut g = self.inner.get().state.lock();
            let st = g.get_mut();
            st.receivers = st.receivers + 1;
            ver = st.version;
        }
        return Receiver::<T> { inner: self.inner.clone(), seen: ver };
    }

    /// Return the number of currently live receivers.
    pub fn receiver_count(self: &Sender<T>) usize {
        let g = self.inner.get().state.lock();
        return g.get().receivers;
    }

    /// Return `true` when no receivers remain alive.
    pub fn is_closed(self: &Sender<T>) bool {
        return self.receiver_count() == 0;
    }
}

extend<T: Send + Clone> Sender<T> as Free {
    pub fn free(self: &mut Sender<T>) {
        {
            let mut g = self.inner.get().state.lock();
            g.get_mut().closed = true;
            self.inner.get().cv.notify_all();
        }
        self.inner.free();
    }
}

extend<T: Send + Clone> Receiver<T> {
    /// Return a clone of the latest value without marking its version seen.
    pub fn get(self: &Receiver<T>) T {
        let g = self.inner.get().state.lock();
        return g.get().value.clone();
    }

    /// Return a clone of the latest value and mark the current version seen.
    pub fn get_and_update(self: &mut Receiver<T>) T {
        let g = self.inner.get().state.lock();
        let st = g.get();
        self.seen = st.version;
        return st.value.clone();
    }

    /// Return `true` if a newer version has been published since this receiver last observed one.
    pub fn has_changed(self: &Receiver<T>) bool {
        let g = self.inner.get().state.lock();
        return g.get().version != self.seen;
    }

    /// Wait until a newer version is published and mark it seen; returns `false` on sender drop,
    /// cancellation, or `task::within` deadline expiration.
    pub fn changed(self: &mut Receiver<T>) bool {
        return self.changed_until(0);
    }

    /// Wait until a newer version is published or monotonic `deadline` (`0` means unbounded) elapses.
    pub fn changed_until(self: &mut Receiver<T>, deadline: u64) bool {
        let eff_dl = effective_deadline(deadline);
        let g = self.inner.get().state.lock();
        loop {
            let st = g.get();
            if st.version != self.seen {
                self.seen = st.version;
                return true;
            }
            if st.closed {
                return false;
            }
            if eff_dl != 0 && time::remaining_ns(eff_dl) == 0 {
                return false;
            }
            let ok = if eff_dl == 0 {
                self.inner.get().cv.wait(&g)
            } else {
                self.inner.get().cv.wait_until(&g, eff_dl)
            };
            if !ok {
                return false;
            }
        }
    }

    /// Wait up to `d` for a newer version to be published.
    pub fn changed_timeout(self: &mut Receiver<T>, d: time::Duration) bool {
        return self.changed_until(time::deadline_in(d));
    }
}

extend<T: Send + Clone> Receiver<T> as Clone {
    pub fn clone(self: &Receiver<T>) Receiver<T> {
        {
            let mut g = self.inner.get().state.lock();
            g.get_mut().receivers = g.get().receivers + 1;
        }
        return Receiver::<T> { inner: self.inner.clone(), seen: self.seen };
    }
}

extend<T: Send + Clone> Receiver<T> as Free {
    pub fn free(self: &mut Receiver<T>) {
        {
            let mut g = self.inner.get().state.lock();
            let st = g.get_mut();
            if st.receivers > 0 {
                st.receivers = st.receivers - 1;
            }
        }
        self.inner.free();
    }
}
