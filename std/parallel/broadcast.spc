// Backpressured bounded broadcast channel: every live subscriber receives every published
// message in FIFO order without silent drops. Senders wait when the ring is full relative to
// the slowest active subscriber; dropping a slow subscriber immediately reclaims its unread
// slots and unblocks waiting senders. Import with `import std::parallel::broadcast;`.

import std::parallel::arc as arc;
import std::parallel::runtime as runtime;
import std::parallel::sync as sync;
import std::time as time;

/// Outcome of a broadcast `send`: `Sent`, or `Rejected(value)` when closed, cancelled, timed
/// out, or when no subscribers exist.
pub enum SendResult<T> {
    Sent,
    Rejected(T),
}

struct SubSlot {
    alive: bool,
    next_seq: u64,
}

struct BroadcastState<T> {
    cap: usize,
    ring: Vector<Option<T>>,
    head_seq: u64,
    tail_seq: u64,
    subs: Vector<SubSlot>,
    active_subs: usize,
    senders: usize,
    closed: bool,
}

struct BroadcastInner<T> {
    state: sync::Mutex<BroadcastState<T>>,
    not_empty: sync::Condvar,
    not_full: sync::Condvar,
}

/// Cloneable sender handle of a backpressured broadcast channel.
pub struct Sender<T: Send + Clone> {
    inner: arc::Arc<BroadcastInner<T>>,
}

/// Cloneable subscriber handle of a backpressured broadcast channel.
pub struct Receiver<T: Send + Clone> {
    inner: arc::Arc<BroadcastInner<T>>,
    sub_id: usize,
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

// Advance `head_seq` to the minimum cursor among live subscribers, freeing consumed ring slots.
// Returns true if at least one slot was reclaimed.
fn reclaim_locked<T>(st: &mut BroadcastState<T>) bool {
    let mut min_seq = st.tail_seq;
    for i in 0..st.subs.len() {
        let s = st.subs.at(i);
        if s.alive && s.next_seq < min_seq {
            min_seq = s.next_seq;
        }
    }
    let mut freed = false;
    while st.head_seq < min_seq {
        let slot = (st.head_seq % st.cap as u64) as usize;
        let _ = st.ring.index_mut(slot).take();
        st.head_seq = st.head_seq + 1;
        freed = true;
    }
    return freed;
}

fn alloc_sub_locked<T>(st: &mut BroadcastState<T>, start_seq: u64) usize {
    for i in 0..st.subs.len() {
        if !st.subs.at(i).alive {
            let slot = st.subs.index_mut(i);
            slot.alive = true;
            slot.next_seq = start_seq;
            st.active_subs = st.active_subs + 1;
            return i;
        }
    }
    let id = st.subs.len();
    st.subs.push(SubSlot { alive: true, next_seq: start_seq });
    st.active_subs = st.active_subs + 1;
    return id;
}

/// Create a bounded backpressured broadcast channel with capacity `cap` (must be > 0),
/// returning the initial `(Sender<T>, Receiver<T>)` pair.
pub fn channel<T: Send + Clone>(cap: usize) (Sender<T>, Receiver<T>) {
    assert(cap > 0, "broadcast channel capacity must be > 0");
    let mut ring = Vector::<Option<T>>::with_capacity(cap);
    for _ in 0..cap {
        ring.push(None);
    }
    let mut subs = Vector::<SubSlot>::with_capacity(4);
    subs.push(SubSlot { alive: true, next_seq: 0 });
    let inner = arc::Arc::<BroadcastInner<T>>::new(
        BroadcastInner::<T> {
            state: sync::Mutex::<BroadcastState<T>>::new(
                BroadcastState::<T> {
                    cap: cap,
                    ring: ring,
                    head_seq: 0,
                    tail_seq: 0,
                    subs: subs,
                    active_subs: 1,
                    senders: 1,
                    closed: false,
                },
            ),
            not_empty: sync::Condvar::new(),
            not_full: sync::Condvar::new(),
        },
    );
    let rx_inner = inner.clone();
    return (Sender::<T> { inner: inner }, Receiver::<T> { inner: rx_inner, sub_id: 0 });
}

extend<T: Send + Clone> Sender<T> {
    /// Publish `value` to all active subscribers, waiting for buffer space if the slowest
    /// subscriber has not yet drained a full ring.
    pub fn send(self: &Sender<T>, value: T) SendResult<T> {
        return self.send_until(value, 0);
    }

    /// Publish `value`, waiting until `deadline` (0 = unbounded) if the ring is full.
    pub fn send_until(self: &Sender<T>, value: T, deadline: u64) SendResult<T> {
        let eff_dl = effective_deadline(deadline);
        let mut g = self.inner.get().state.lock();
        loop {
            let st = g.get_mut();
            let _ = reclaim_locked(st);
            if st.closed || st.active_subs == 0 {
                return Rejected(value);
            }
            if st.tail_seq - st.head_seq < st.cap as u64 {
                let slot = (st.tail_seq % st.cap as u64) as usize;
                *st.ring.index_mut(slot) = Some(value);
                st.tail_seq = st.tail_seq + 1;
                self.inner.get().not_empty.notify_all();
                return Sent;
            }
            if eff_dl != 0 && time::remaining_ns(eff_dl) == 0 {
                return Rejected(value);
            }
            let ok = if eff_dl == 0 {
                self.inner.get().not_full.wait(&g)
            } else {
                self.inner.get().not_full.wait_until(&g, eff_dl)
            };
            if !ok {
                return Rejected(value);
            }
        }
    }

    /// Publish `value`, waiting up to `d` if the ring is full.
    pub fn send_timeout(self: &Sender<T>, value: T, d: time::Duration) SendResult<T> {
        return self.send_until(value, time::deadline_in(d));
    }

    /// Attempt to publish `value` without blocking.
    pub fn try_send(self: &Sender<T>, value: T) SendResult<T> {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        let _ = reclaim_locked(st);
        if st.closed || st.active_subs == 0 || st.tail_seq - st.head_seq >= st.cap as u64 {
            return Rejected(value);
        }
        let slot = (st.tail_seq % st.cap as u64) as usize;
        *st.ring.index_mut(slot) = Some(value);
        st.tail_seq = st.tail_seq + 1;
        self.inner.get().not_empty.notify_all();
        return Sent;
    }

    /// Attach a new subscriber starting at the next message to be published.
    pub fn subscribe(self: &Sender<T>) Receiver<T> {
        let id: usize;
        {
            let mut g = self.inner.get().state.lock();
            let st = g.get_mut();
            let tail = st.tail_seq;
            id = alloc_sub_locked(st, tail);
        }
        return Receiver::<T> { inner: self.inner.clone(), sub_id: id };
    }

    /// Close the channel: receivers drain buffered messages then see `None`; new sends reject.
    pub fn close(self: &Sender<T>) {
        let mut g = self.inner.get().state.lock();
        g.get_mut().closed = true;
        self.inner.get().not_empty.notify_all();
        self.inner.get().not_full.notify_all();
    }

    /// Number of currently live subscribers.
    pub fn receiver_count(self: &Sender<T>) usize {
        let g = self.inner.get().state.lock();
        return g.get().active_subs;
    }
}

extend<T: Send + Clone> Sender<T> as Clone {
    pub fn clone(self: &Sender<T>) Sender<T> {
        {
            let mut g = self.inner.get().state.lock();
            g.get_mut().senders = g.get().senders + 1;
        }
        return Sender::<T> { inner: self.inner.clone() };
    }
}

extend<T: Send + Clone> Sender<T> as Free {
    pub fn free(self: &mut Sender<T>) {
        {
            let mut g = self.inner.get().state.lock();
            let st = g.get_mut();
            if st.senders > 0 {
                st.senders = st.senders - 1;
            }
            if st.senders == 0 {
                st.closed = true;
                self.inner.get().not_empty.notify_all();
            }
        }
        self.inner.free();
    }
}

extend<T: Send + Clone> Receiver<T> {
    /// Wait for the next message in this subscriber's stream. Returns `None` once closed and
    /// drained, or if cancelled / `task::within` deadline expires.
    pub fn recv(self: &mut Receiver<T>) Option<T> {
        return self.recv_until(0);
    }

    /// Wait until `deadline` (0 = unbounded) for the next message.
    pub fn recv_until(self: &mut Receiver<T>, deadline: u64) Option<T> {
        let eff_dl = effective_deadline(deadline);
        let mut g = self.inner.get().state.lock();
        loop {
            let st = g.get_mut();
            let seq = st.subs.at(self.sub_id).next_seq;
            if seq < st.tail_seq {
                let slot = (seq % st.cap as u64) as usize;
                let item = switch st.ring.at(slot) {
                    Some(v) => v.clone(),
                    None => {
                        panic("broadcast ring slot empty before head_seq");
                    },
                };
                st.subs.index_mut(self.sub_id).next_seq = seq + 1;
                if reclaim_locked(st) {
                    self.inner.get().not_full.notify_all();
                }
                return Some(item);
            }
            if st.closed {
                return None;
            }
            if eff_dl != 0 && time::remaining_ns(eff_dl) == 0 {
                return None;
            }
            let ok = if eff_dl == 0 {
                self.inner.get().not_empty.wait(&g)
            } else {
                self.inner.get().not_empty.wait_until(&g, eff_dl)
            };
            if !ok {
                return None;
            }
        }
    }

    /// Wait up to `d` for the next message.
    pub fn recv_timeout(self: &mut Receiver<T>, d: time::Duration) Option<T> {
        return self.recv_until(time::deadline_in(d));
    }

    /// Non-blocking receive.
    pub fn try_recv(self: &mut Receiver<T>) Option<T> {
        let mut g = self.inner.get().state.lock();
        let st = g.get_mut();
        let seq = st.subs.at(self.sub_id).next_seq;
        if seq < st.tail_seq {
            let slot = (seq % st.cap as u64) as usize;
            let item = switch st.ring.at(slot) {
                Some(v) => v.clone(),
                None => {
                    panic("broadcast ring slot empty before head_seq");
                },
            };
            st.subs.index_mut(self.sub_id).next_seq = seq + 1;
            if reclaim_locked(st) {
                self.inner.get().not_full.notify_all();
            }
            return Some(item);
        }
        return None;
    }
}

extend<T: Send + Clone> Receiver<T> as Clone {
    pub fn clone(self: &Receiver<T>) Receiver<T> {
        let id: usize;
        {
            let mut g = self.inner.get().state.lock();
            let st = g.get_mut();
            let cur = st.subs.at(self.sub_id).next_seq;
            id = alloc_sub_locked(st, cur);
        }
        return Receiver::<T> { inner: self.inner.clone(), sub_id: id };
    }
}

extend<T: Send + Clone> Receiver<T> as Free {
    pub fn free(self: &mut Receiver<T>) {
        {
            let mut g = self.inner.get().state.lock();
            let st = g.get_mut();
            let slot = st.subs.index_mut(self.sub_id);
            if slot.alive {
                slot.alive = false;
                if st.active_subs > 0 {
                    st.active_subs = st.active_subs - 1;
                }
                if reclaim_locked(st) || st.active_subs == 0 {
                    self.inner.get().not_full.notify_all();
                }
            }
        }
        self.inner.free();
    }
}
