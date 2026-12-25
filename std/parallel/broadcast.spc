// Backpressured bounded MPMC broadcast channel delivering every message in FIFO order to all
// active subscribers without silent drops.
// Senders block when the ring is full relative to the slowest live subscriber; dropping a slow
// subscriber immediately reclaims its unread slots and wakes blocked senders. All waits honor task
// cancellation and `task::within` deadlines.
import std::parallel::arc as arc;
import std::parallel::runtime as runtime;
import std::parallel::sync as sync;
import std::time as time;

/// Outcome of a broadcast send operation.
pub enum SendResult<T> {
    Sent, /// message was enqueued for all active subscribers
    Rejected(T), /// send failed (closed, no subscribers, cancelled, or timed out), returning the value
}

// Per-subscriber cursor slot inside `BroadcastState.subs`; protected by `BroadcastInner.state`.
struct SubSlot {
    alive: bool, // false once the corresponding `Receiver` drops
    next_seq: u64, // next monotonic sequence number to deliver to this subscriber
}

// Ring-buffer and subscriber-tracking state guarded by `BroadcastInner.state`.
// Messages in `[head_seq, tail_seq)` remain live in `ring[seq % cap]` until all active subscribers advance.
struct BroadcastState<T> {
    cap: usize,
    ring: Vector<Option<T>>,
    head_seq: u64, // oldest retained sequence number in `ring`
    tail_seq: u64, // next sequence number to be assigned on send
    subs: Vector<SubSlot>,
    active_subs: usize,
    senders: usize,
    closed: bool,
}

// Shared `Arc`-owned core of a broadcast channel pairing mutex-guarded state with condition variables.
struct BroadcastInner<T> {
    state: sync::Mutex<BroadcastState<T>>,
    not_empty: sync::Condvar, // notified when new items arrive or channel closes
    not_full: sync::Condvar, // notified when slowest subscriber advances `head_seq`
}

/// Cloneable publisher handle for a backpressured broadcast channel.
pub struct Sender<T: Send + Clone> {
    inner: arc::Arc<BroadcastInner<T>>,
}

/// Cloneable subscriber handle for a backpressured broadcast channel.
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

/// Create a bounded backpressured broadcast channel of capacity `cap`, returning `(Sender, Receiver)`.
///
/// Panics: `cap == 0`.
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
    /// Publish `value` to all active subscribers, waiting for space when the ring is full.
    pub fn send(self: &Sender<T>, value: T) SendResult<T> {
        return self.send_until(value, 0);
    }

    /// Publish `value`, waiting until monotonic `deadline` (`0` means unbounded) if the ring is full.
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

    /// Publish `value` without blocking, returning [`SendResult::Rejected`] if full, closed, or no subscribers exist.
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

    /// Attach a new [`Receiver`] positioned at the next message to be published.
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

    /// Close the channel so receivers drain buffered items then receive `None` and future sends reject.
    pub fn close(self: &Sender<T>) {
        let mut g = self.inner.get().state.lock();
        g.get_mut().closed = true;
        self.inner.get().not_empty.notify_all();
        self.inner.get().not_full.notify_all();
    }

    /// Return the number of currently active subscribers.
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
            st.senders = st.senders - 1;
            if st.senders == 0 {
                st.closed = true;
                self.inner.get().not_empty.notify_all();
            }
        }
        self.inner.free();
    }
}

extend<T: Send + Clone> Receiver<T> {
    /// Wait for the next broadcast message, returning `None` when closed and drained, cancelled, or expired.
    pub fn recv(self: &mut Receiver<T>) Option<T> {
        return self.recv_until(0);
    }

    /// Wait until monotonic `deadline` (`0` means unbounded) for the next broadcast message.
    pub fn recv_until(self: &mut Receiver<T>, deadline: u64) Option<T> {
        let eff_dl = effective_deadline(deadline);
        let mut g = self.inner.get().state.lock();
        loop {
            let st = g.get_mut();
            if let Some(item) = self.try_recv_locked(st) {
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

    @inline
    fn try_recv_locked(self: &Receiver<T>, st: &mut BroadcastState<T>) Option<T> {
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

    /// Wait up to `d` for the next broadcast message.
    pub fn recv_timeout(self: &mut Receiver<T>, d: time::Duration) Option<T> {
        return self.recv_until(time::deadline_in(d));
    }

    /// Return the next buffered message without blocking, or `None` if none is available.
    pub fn try_recv(self: &mut Receiver<T>) Option<T> {
        let mut g = self.inner.get().state.lock();
        return self.try_recv_locked(g.get_mut());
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
            slot.alive = false;
            st.active_subs = st.active_subs - 1;
            if reclaim_locked(st) || st.active_subs == 0 {
                self.inner.get().not_full.notify_all();
            }
        }
        self.inner.free();
    }
}
