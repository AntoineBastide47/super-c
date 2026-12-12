// Latest-value watch channel: one `Sender<T>` publishes updates and any number of cloneable
// `Receiver<T>` handles observe the latest value and wait for changes. Import with
// `import std::parallel::watch;`.
//
// Intermediate updates between two observations are coalesced into the latest value. Every
// wait is task-aware and honors cancellation and `task::within`.

import std::parallel::arc as arc;
import std::parallel::runtime as runtime;
import std::parallel::sync as sync;
import std::time as time;

struct WatchState<T> {
    value: T,
    version: u64,
    receivers: usize,
    closed: bool,
}

struct WatchInner<T> {
    state: sync::Mutex<WatchState<T>>,
    cv: sync::Condvar,
}

/// The publishing half of a watch channel. Dropping it closes the channel and wakes receivers.
pub struct Sender<T: Send + Clone> {
    inner: arc::Arc<WatchInner<T>>,
}

/// A cloneable observing handle of a watch channel, tracking the last version it saw.
pub struct Receiver<T: Send + Clone> {
    inner: arc::Arc<WatchInner<T>>,
    seen: u64,
}

/// Create a watch channel initialized with `initial`. The initial receiver starts with version
/// 0 already marked as seen, so `changed()` waits for the first `send()`.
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
    /// Publish a new value, advancing the version and waking all waiting receivers.
    /// Returns `true` when at least one receiver is alive.
    pub fn send(self: &Sender<T>, value: T) bool {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        st.value = value;
        st.version = st.version.wrapping_add(1);
        let has_rx = st.receivers > 0;
        self.inner.get().cv.notify_all();
        return has_rx;
    }

    /// Return a clone of the current value.
    pub fn get(self: &Sender<T>) T {
        let g = self.inner.get().state.lock();
        return g.get().value.clone();
    }

    /// Create a new receiver initialized to the current version.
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

    /// Number of currently live receivers.
    pub fn receiver_count(self: &Sender<T>) usize {
        let g = self.inner.get().state.lock();
        return g.get().receivers;
    }

    /// True when no receivers remain alive.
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
    /// Return a clone of the latest value without marking it as seen.
    pub fn get(self: &Receiver<T>) T {
        let g = self.inner.get().state.lock();
        return g.get().value.clone();
    }

    /// Return a clone of the latest value and mark the current version as seen.
    pub fn get_and_update(self: &mut Receiver<T>) T {
        let g = self.inner.get().state.lock();
        let st = g.get();
        self.seen = st.version;
        return st.value.clone();
    }

    /// True if a newer value has been published since this receiver last marked seen.
    pub fn has_changed(self: &Receiver<T>) bool {
        let g = self.inner.get().state.lock();
        return g.get().version != self.seen;
    }

    /// Wait until a newer value is published. Returns `true` and marks the new version seen,
    /// or `false` if the sender dropped, the task was cancelled, or `task::within` expired.
    pub fn changed(self: &mut Receiver<T>) bool {
        return self.changed_until(0);
    }

    /// Wait until a newer value is published or `deadline` passes.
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

    /// Wait up to `d` for a newer value.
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
