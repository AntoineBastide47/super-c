// A multi-producer / multi-consumer channel: a lock-free Vyukov bounded MPMC ring for bounded channels
// (with a mutex + dual-mode condvar slow path only when waiting or selecting) and a mutex-guarded growable
// ring for unbounded / zero-sized channels. Import with `import std::parallel::channel;`.
//
// A `Channel<T>` vends cloneable `Sender<T>` and `Receiver<T>` handles; move them into tasks (`launch`) or
// threads. A `bounded(n)` channel makes `send` wait while the buffer is full: that backpressure is the
// point: while an `unbounded()` one grows instead and never makes a sender wait. `recv` waits while the
// buffer is empty. The channel closes: `recv` then drains the buffer and returns `None`, and further
// `send`s hand the value back: when its last `Sender` is dropped, when its last `Receiver` is dropped, or
// on an explicit `close()`. `T` must be `Send`.
//
// Every wait is task-aware, because it goes through `sync::Condvar`: a coroutine parks and its worker moves
// on to another task, so a program may have far more blocked senders and receivers than worker threads.
//
// A channel is ONE allocation: the handle count, the lock-free Vyukov head/tail lines, the slow-path lock,
// state, both wait queues and, for a bounded channel, the slot ring itself share a block that lives until
// the last handle drops, so construction costs one `malloc`. An unbounded channel starts on an inline ring
// and moves to a heap ring when it outgrows it. A zero-sized payload has no ring at all. Every wait node
// lives in the waiting task's frame, so an operation allocates nothing.

import atomic;
import sc_runtime;
import std::parallel::sync as sync;
import std::parallel::atomics as atomics;
import std::time;
import std::mem::cache as mem_cache;
import std::parallel::runtime as runtime;
import std::spec::arith;

/// The outcome of a `send`: `Sent`, or `Rejected(value)` when the channel is closed or has no receivers;
/// the value is handed back so ownership is never dropped on the floor (and is auto-freed if discarded).
pub enum SendResult<T> {
    Sent,
    Rejected(T),
}

// Outcome of one lock-free bounded push attempt: sent, ring full (payload returned), or closed/no receivers.
enum LfPush<T> {
    Pushed,
    Full(T),
    Closed(T),
}

// One slot in a bounded lock-free Vyukov MPMC ring. `seq` uses 2-step turn numbers (even = empty,
// odd = full) so even `cap == 1` never aliases `full` with the next lap's `empty`:
// empty at `pos` when `seq == 2*pos`, filled when `seq == 2*pos + 1`, recycled to `2*(pos + cap)` on pop.
@no_const
pub struct ChanSlot<T> {
    pub seq: usize,
    pub val: T,
}

// The slot count an unbounded channel starts with, on its inline ring.
const UNBOUNDED_START: usize = 8;

// Overflow-free ring index `(head + off) % cap` without integer division.
const fn ring_idx(head: usize, off: usize, cap: usize) usize
    requires cap > 0 && head < cap && off <= cap
    ensures |r| r < cap && r as int == (head as int + off as int) % cap as int
{
    let rem = cap - head;
    if off < rem {
        return head + off;
    }
    return off - rem;
}

// The mutex-guarded state for unbounded/ZST channels and deadlock-detection metadata.
@no_const
pub struct ChannelState<T>
    invariant self.cap > 0 && self.head < self.cap && self.count <= self.cap
    invariant !self.heap_ring || self.cap as int * sizeof(T) as int <= isize::MAX as int && Global::owns(
        self.slots,
        self.cap * sizeof(T),
        alignof(T),
    )
{
    slots: *mut T,
    cap: usize,
    head: usize, // index of the oldest buffered item
    count: usize, // number of buffered items
    pub sole_sender: u64, // 0 = unknown, tid = single task using Sender, u64::MAX = multiple tasks
    pub sole_receiver: u64, // 0 = unknown, tid = single task using Receiver, u64::MAX = multiple tasks
    pub unbounded: bool, // grow the ring instead of making a sender wait
    heap_ring: bool, // `slots` is its own heap block (an unbounded channel that outgrew the inline ring)
}

extend<T> ChannelState<T> {
    /// Double the ring and rewind it to index 0. Only for an unbounded channel, only when full, and only
    /// under the state lock. `pub` for linkage (the generic methods that call it are monomorphized in the
    /// caller's module).
    pub fn grow(self: &mut ChannelState<T>)
        panics if true
        ensures self.cap == old(self.cap) * 2 && self.head == 0 && self.count == old(self.count)
        ensures self.count < self.cap
    {
        if self.cap > usize::MAX / 2 {
            panic("channel: capacity overflow");
        }
        let ncap = self.cap * 2;
        if sizeof(T) == 0 {
            self.head = 0;
            // Zero-sized items buffer by count alone.
            self.cap = ncap;
            return;
        }
        self.resize(ncap);
    }
    /// Move the buffered items to a fresh heap ring of `ncap` slots, rewound to index 0. Under the state
    /// lock, with `count <= ncap`. `pub` for linkage, like `grow`.
    pub fn resize(self: &mut ChannelState<T>, ncap: usize)
        requires ncap > 0 && self.count <= ncap
        panics if true
        ensures self.cap == ncap && self.head == 0 && self.count == old(self.count) && self.heap_ring
    {
        let mut g = Global {};
        let ns = (unsafe g.alloc(array_bytes::<T>(ncap), alignof(T))) as *mut T;
        for i in 0..self.count
            invariant 0 <= i && i <= self.count && self.count <= self.cap && self.head < self.cap
        {
            let idx = ring_idx(self.head, i, self.cap);
            unsafe ns[i] = unsafe {
                self.slots[idx]
            };
        }
        if self.heap_ring {
            unsafe g.dealloc(self.slots, self.cap * sizeof(T), alignof(T));
        }
        self.slots = ns;
        self.head = 0;
        self.cap = ncap;
        self.heap_ring = true;
    }
    /// Append `value` under the lock; the caller checked there is room (or that the ring may grow). `pub`
    /// for linkage, like `grow`.
    pub fn push(self: &mut ChannelState<T>, value: T)
        requires self.count < self.cap || self.unbounded
        panics if true
        ensures self.count == old(self.count) + 1
    {
        if self.count == self.cap {
            // Unbounded only: a bounded channel waited for room instead.
            self.grow();
        }
        let idx = ring_idx(self.head, self.count, self.cap);
        unsafe self.slots[idx] = value;
        self.count = self.count + 1;
    }
    /// Take the oldest item under the lock; the caller checked there is one. A heap ring that a burst grew
    /// is halved once three quarters of it are free, as the timer heap is: the hysteresis keeps a push and
    /// a pop at the boundary from resizing every time, and the copy is amortized over the pops that emptied
    /// it. The smallest heap ring is twice the inline one. `pub` for linkage.
    pub fn pop(self: &mut ChannelState<T>) T
        requires self.count > 0
        panics if true
        ensures self.count == old(self.count) - 1
    {
        let v = unsafe {
            self.slots[self.head]
        };
        self.head = ring_idx(self.head, 1, self.cap);
        self.count = self.count - 1;
        if self.heap_ring && self.cap > 2 * UNBOUNDED_START && self.count < self.cap / 4 {
            self.resize(self.cap / 2);
        }
        return v;
    }
}

extend<T> ChannelState<T> as Free {
    pub fn free(self: &mut ChannelState<T>)
        ensures self.count == 0 && !self.heap_ring
    {
        // Deep-free any items still buffered (no-op if T isn't Free), then release a heap ring. The inline
        // ring goes with the block. For lock-free bounded channels `count == 0` and `release` frees slots.
        for i in 0..self.count
            invariant 0 <= i && i <= self.count && self.count <= self.cap && self.head < self.cap
        {
            let idx = ring_idx(self.head, i, self.cap);
            let vp = (&mut unsafe self.slots[idx]) as *mut T;
            vp.free();
        }
        if self.heap_ring {
            let mut g = Global {};
            unsafe g.dealloc(self.slots, self.cap * sizeof(T), alignof(T));
            self.heap_ring = false;
        }
        self.count = 0;
        self.slots = null;
    }
}

// Wait-queue lock + condvar pair placed on its own cache line via `CachePadded<ChanWait>`.
@no_const
pub struct ChanWait {
    pub lock: sync::RawMutex,
    pub cv: sync::Condvar,
}

const LF_LINE: usize = mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE;
const USIZE_SHIFT_MASK: u8 = (sizeof(usize) * 8 - 1) as u8;

// Bijective bit-rotation permutation for power-of-two Vyukov rings: maps consecutive sequence numbers
// onto distinct cache lines (stride `1 << sh` slots) with zero extra memory. `sh == 0` is identity.
@inline
const fn lf_pow2_idx(pos: usize, mask: usize, sh: u8, inv_sh: u8) usize
    ensures true
{
    let raw = pos & mask;
    if sh == 0 {
        return raw;
    }
    let s = (sh & USIZE_SHIFT_MASK) as usize;
    let is_ = (inv_sh & USIZE_SHIFT_MASK) as usize;
    return raw << s & mask | raw >> is_;
}

// Compute `(sh, inv_sh)` for a power-of-two ring of `cap` `ChanSlot<T>`s so consecutive positions
// jump by one cache line (`LF_LINE`) when `sizeof(ChanSlot<T>) < LF_LINE` and `cap >= 256`
// (>= 32 cache lines even for 16 B slots on 128 B Apple Silicon, avoiding wrap-back line bouncing on small rings).
@inline
const fn lf_stride_shifts<T>(cap: usize, pow2: bool) (u8, u8)
    ensures true
{
    if !pow2 || cap < 256 {
        return (0u8, 0u8);
    }
    let sz = sizeof(ChanSlot<T>);
    if sz == 0 || sz >= LF_LINE {
        return (0u8, 0u8);
    }
    let sh: u8 = if sz <= LF_LINE / 8 {
        3u8
    } else if sz <= LF_LINE / 4 {
        2u8
    } else if sz <= LF_LINE / 2 {
        1u8
    } else {
        0u8
    };
    let bits = cap.trailing_zeros();
    if sh == 0 || bits <= sh as usize || bits >= 64 {
        return (0u8, 0u8);
    }
    return (sh, (bits - sh as usize) as u8);
}

@arch(x86_64)
fn select_ready_fence() {
    // Caller already acquired `select_lock` via `lock cmpxchg` (full store-load barrier on x86_64).
}

@arch(!x86_64)
fn select_ready_fence() {
    atomic::fence(4);
}

// On AArch64, a SeqCst slot-turn store (`stlr`) followed by a SeqCst wait-lock load (`ldar`) is hardware
// RCsc and satisfies C11 Dekker ordering against slow-path `raw_mutex_lock` + `atomic::fence(4)` without
// an explicit `dmb ish` per send/recv. Other architectures keep Release slot stores plus a SeqCst fence.
@arch(aarch64)
const LF_PUB_ORDER: i32 = 4;

@arch(!aarch64)
const LF_PUB_ORDER: i32 = 2;

@arch(aarch64)
fn lf_wake_fence() {}

@arch(!aarch64)
fn lf_wake_fence() {
    atomic::fence(4);
}

@arch(aarch64)
unsafe fn lf_lock_is_locked(m: *mut sync::RawMutex) bool {
    return unsafe atomic::load_i32(&mut unsafe (*m).locked, 4) != 0;
}

@arch(!aarch64)
unsafe fn lf_lock_is_locked(m: *mut sync::RawMutex) bool {
    return unsafe sync::raw_mutex_is_locked(m);
}

// The shared block: read-mostly control/wait metadata (128 bytes), then cache-line-isolated send/recv wait
// groups and Vyukov producer (`lf_tail`) / consumer (`lf_head`) cursors, then the inline ring right behind
// it. Freed by the handle that drops `strong` to zero.
@no_const
@ordered
pub struct ChannelInner<T> {
    @counter("chan_guard")
    pub strong: usize, // atomic: live handles, the `Channel` value included, one unit each
    pub bytes: usize, // the whole block, for its release
    pub lf_slots: *mut ChanSlot<T>, // inline Vyukov ring when `lf` is true
    pub lf_cap: usize, // logical capacity (always >= 1 when `lf`)
    pub lf_mask: usize, // `lf_cap - 1` when `lf_pow2`
    pub a_senders: i64, // atomic: live Sender handles
    pub a_receivers: i64, // atomic: live Receiver handles
    pub a_closed: i32, // atomic: 0 open, 1 closed
    pub lf: bool, // true: bounded channel with sizeof(T) > 0 uses lock-free Vyukov ring
    pub lf_pow2: bool, // true: `lf_cap` is a power of two (bitmask instead of modulo)
    pub lf_sh: u8, // cache-line-strided rotation shift (`0` = identity)
    pub lf_inv_sh: u8, // `log2(lf_cap) - lf_sh`
    pub state: sync::Mutex<ChannelState<T>>,
    // Separate cache lines for send waiters, recv waiters, and Vyukov producer/consumer cursors.
    pub send_wait: mem_cache::CachePadded<ChanWait>,
    pub recv_wait: mem_cache::CachePadded<ChanWait>,
    pub lf_tail: mem_cache::CachePadded<usize>, // atomic: next producer sequence position
    pub lf_head: mem_cache::CachePadded<usize>, // atomic: next consumer sequence position
}

/// A bounded or unbounded MPMC channel. Create it with `Channel::<T>::bounded(n)` or `unbounded()`, then
/// hand out `sender()` / `receiver()` handles. The `Channel` value is only a factory: dropping it does not
/// close the channel (its handles do).
@no_const
pub struct Channel<T>
    invariant rc_share(self.inner, 0, 1)
{
    inner: *mut ChannelInner<T>,
}

/// A sending endpoint. Cloneable (each clone is another producer); the channel closes for receiving once the
/// last one is dropped.
@no_const
pub struct Sender<T>
    invariant rc_share(self.inner, 0, 1)
{
    inner: *mut ChannelInner<T>,
}

/// A receiving endpoint. Cloneable (each clone is another consumer); the channel closes for sending once the
/// last one is dropped.
@no_const
pub struct Receiver<T>
    invariant rc_share(self.inner, 0, 1)
{
    inner: *mut ChannelInner<T>,
}

// The endpoints move a `Send` payload between threads, so they are Send + Sync when `T` is Send.
unsafe extend<T: Send> Channel<T> as Send {}

unsafe extend<T: Send> Channel<T> as Sync {}

unsafe extend<T: Send> Sender<T> as Send {}

unsafe extend<T: Send> Sender<T> as Sync {}

unsafe extend<T: Send> Receiver<T> as Send {}

unsafe extend<T: Send> Receiver<T> as Sync {}

// Where the inline ring starts for an unbounded channel (`T` slots): the header rounded up to the payload's alignment.
const fn ring_offset<T>() usize
    ensures |r| r >= sizeof(ChannelInner<T>) && r as int % alignof(T) as int == 0
{
    let a = alignof(T);
    let h = sizeof(ChannelInner<T>);
    let rem = h % a;
    let r = if rem == 0 {
        h
    } else {
        h + (a - rem)
    };
    assert r >= h && r as int % a as int == 0 by {
        arith::div_mod(h as int, a as int);
        if rem != 0 {
            let q = h as int / a as int;
            assert (q + 1) * a as int == q * a as int + a as int && r as int == (q + 1) * a as int by {};
            arith::div_mod(r as int, a as int);
            let q2 = r as int / a as int;
            if q2 > q + 1 {
                assert (q + 2) * a as int == (q + 1) * a as int + a as int by {};
                arith::mul_le(q + 2, q2, a as int);
            }
            if q2 < q + 1 {
                assert (q2 + 1) * a as int == q2 * a as int + a as int by {};
                arith::mul_le(q2 + 1, q + 1, a as int);
            }
        }
    };
    return r;
}

// Where the inline Vyukov ring starts for a bounded channel (`ChanSlot<T>` slots).
const fn lf_ring_offset<T>() usize
    ensures |r| r >= sizeof(ChannelInner<T>) && r as int % alignof(ChanSlot<T>) as int == 0
{
    let a = alignof(ChanSlot<T>);
    let h = sizeof(ChannelInner<T>);
    let rem = h % a;
    let r = if rem == 0 {
        h
    } else {
        h + (a - rem)
    };
    assert r >= h && r as int % a as int == 0 by {
        arith::div_mod(h as int, a as int);
        if rem != 0 {
            let q = h as int / a as int;
            assert (q + 1) * a as int == q * a as int + a as int && r as int == (q + 1) * a as int by {};
            arith::div_mod(r as int, a as int);
            let q2 = r as int / a as int;
            if q2 > q + 1 {
                assert (q + 2) * a as int == (q + 1) * a as int + a as int by {};
                arith::mul_le(q + 2, q2, a as int);
            }
            if q2 < q + 1 {
                assert (q2 + 1) * a as int == q2 * a as int + a as int by {};
                arith::mul_le(q2 + 1, q + 1, a as int);
            }
        }
    };
    return r;
}

// The block's alignment: the largest of header, payload, and Vyukov slot alignments.
const fn block_align<T>() usize
    ensures |r| r == alignof(T) || r == alignof(ChannelInner<T>) || r == alignof(ChanSlot<T>)
{
    let mut a = alignof(ChannelInner<T>);
    if alignof(T) > a {
        a = alignof(T);
    }
    if alignof(ChanSlot<T>) > a {
        a = alignof(ChanSlot<T>);
    }
    return a;
}

// What the live count of block `p` holds: the block, of the size its `bytes` field records.
spec fn chan_guard<T>(p: *mut ChannelInner<T>) bool {
    return Global::owns(p, unsafe (*p).bytes, block_align::<T>());
}

const MULTI_OWNER: u64 = 0xFFFFFFFFFFFFFFFFu64;

fn note_chan_owner(slot: &mut u64) {
    let tid = runtime::current_task_id();
    if tid == 0 {
        return;
    }
    if *slot == 0 {
        *slot = tid;
    } else if *slot != tid {
        *slot = MULTI_OWNER;
    }
}

const fn single_owner(slot: u64, handles: i64) u64 {
    if handles == 1 && slot != 0 && slot != MULTI_OWNER {
        return slot;
    }
    return 0;
}

@inline
unsafe fn init_lf_slots<T>(lf_slots: *mut ChanSlot<T>, cap: usize, mask: usize, sh: u8, inv_sh: u8)
    ensures true
{
    if sh == 0 {
        for idx in 0..cap {
            unsafe (*(lf_slots + idx)).seq = idx << 1;
        }
        return;
    }
    let s = (sh & USIZE_SHIFT_MASK) as usize;
    let is_ = (inv_sh & USIZE_SHIFT_MASK) as usize;
    // Sequential writes over physical indices using the exact inverse of `lf_pow2_idx`.
    for idx in 0..cap {
        let i = idx >> s | idx << is_ & mask;
        unsafe (*(lf_slots + idx)).seq = i << 1;
    }
}

@inline
fn block_layout<T>(cap: usize, unbounded: bool) (usize, usize)
    requires cap >= 1
    panics if sizeof(T) != 0 && (unbounded && ring_offset::<T>() as int + cap as int * sizeof(T) as int > isize::MAX as int || !unbounded && lf_ring_offset::<
        T
    >() as int + cap as int * sizeof(ChanSlot<T>) as int > isize::MAX as int)
    ensures |r| r.1 >= sizeof(ChannelInner<T>) && r.1 <= isize::MAX as usize
{
    let mut bytes = sizeof(ChannelInner<T>);
    let ro = if unbounded {
        ring_offset::<T>()
    } else {
        lf_ring_offset::<T>()
    };
    if sizeof(T) != 0 {
        let stride = if unbounded {
            sizeof(T)
        } else {
            sizeof(ChanSlot<T>)
        };
        // Past `isize::MAX` bytes the block cannot exist; a build that wraps would allocate a smaller one.
        if ro > isize::MAX as usize || cap > (isize::MAX as usize - ro) / stride {
            if ro <= isize::MAX as usize {
                arith::div_mod((isize::MAX as usize - ro) as int, stride as int);
                arith::mul_le(((isize::MAX as usize - ro) / stride) as int + 1, cap as int, stride as int);
            }
            panic("channel: capacity overflow");
        }
        arith::div_mod((isize::MAX as usize - ro) as int, stride as int);
        arith::mul_le(cap as int, ((isize::MAX as usize - ro) / stride) as int, stride as int);
        bytes = ro + cap * stride;
    }
    return (ro, bytes);
}

/// Allocate and initialise a block with a `cap`-slot inline ring and a count of one. `pub` for linkage.
pub fn new_block<T>(cap: usize, unbounded: bool) *mut ChannelInner<T>
    requires cap >= 1
    panics if sizeof(T) != 0 && (unbounded && ring_offset::<T>() as int + cap as int * sizeof(T) as int > isize::MAX as int || !unbounded && lf_ring_offset::<
        T
    >() as int + cap as int * sizeof(ChanSlot<T>) as int > isize::MAX as int)
    ensures |r| rc_share(r, 0, 1)
{
    let use_lf = !unbounded && sizeof(T) != 0;
    let (ro, bytes) = block_layout::<T>(cap, unbounded);
    let mut g = Global {};
    let p = (unsafe g.alloc(alloc_size(bytes), block_align::<T>())) as *mut ChannelInner<T>;
    let pow2 = (cap & cap - 1) == 0;
    let mask = cap - 1;
    let (lf_sh, lf_inv_sh) = lf_stride_shifts::<T>(cap, pow2 && use_lf);
    let mut slots = dangling::<T>();
    let mut lf_slots = dangling::<ChanSlot<T>>();
    if sizeof(T) != 0 {
        if use_lf {
            lf_slots = (unsafe (p as *mut u8 + ro)) as *mut ChanSlot<T>;
            unsafe init_lf_slots::<T>(lf_slots, cap, mask, lf_sh, lf_inv_sh);
        } else {
            slots = (unsafe (p as *mut u8 + ro)) as *mut T;
        }
    }
    let st = ChannelState::<T> {
        slots: slots,
        cap: cap,
        head: 0,
        count: 0,
        sole_sender: 0,
        sole_receiver: 0,
        unbounded: unbounded,
        heap_ring: false,
    };
    unsafe *p = ChannelInner::<T> {
        strong: 1,
        bytes: bytes,
        lf_slots: lf_slots,
        lf_cap: cap,
        lf_mask: mask,
        a_senders: 0,
        a_receivers: 0,
        a_closed: 0,
        lf: use_lf,
        lf_pow2: pow2,
        lf_sh: lf_sh,
        lf_inv_sh: lf_inv_sh,
        state: sync::Mutex::<ChannelState<T>>::new(st),
        send_wait: mem_cache::CachePadded::<ChanWait>::new(
            ChanWait { lock: sync::RawMutex { locked: 0, id: 0 }, cv: sync::Condvar::new() },
        ),
        recv_wait: mem_cache::CachePadded::<ChanWait>::new(
            ChanWait { lock: sync::RawMutex { locked: 0, id: 0 }, cv: sync::Condvar::new() },
        ),
        lf_tail: mem_cache::CachePadded::<usize>::new(0usize),
        lf_head: mem_cache::CachePadded::<usize>::new(0usize),
    };
    return p;
}

/// Another handle to the block: one relaxed increment, as for an `Arc`. Panics where the count would
/// wrap. `pub` for linkage.
pub unsafe fn retain<T>(p: *mut ChannelInner<T>) *mut ChannelInner<T>
    requires rc_units(p, 0) >= 1
    ensures |r| r == p && rc_share(p, 0, 1)
    panics if true
{
    let prev = unsafe atomic::add_usize(&mut (*p).strong, 1, atomics::MemoryOrder::Relaxed as i32);
    if prev == ~(0 as usize) {
        panic("channel: handle count overflow");
    }
    return p;
}

// Deep-free any items still buffered in a bounded lock-free ring on last handle drop.
unsafe fn lf_drop_buffered<T>(p: *mut ChannelInner<T>)
    ensures true
{
    if !unsafe (*p).lf {
        return;
    }
    let mut pos = *unsafe (*p).lf_head.get();
    let tail = *unsafe (*p).lf_tail.get();
    let slots = unsafe (*p).lf_slots;
    let cap = unsafe (*p).lf_cap;
    let mask = unsafe (*p).lf_mask;
    let pow2 = unsafe (*p).lf_pow2;
    let sh = unsafe (*p).lf_sh;
    let inv_sh = unsafe (*p).lf_inv_sh;
    if cap == 0 {
        return;
    }
    while pos != tail {
        let idx = if pow2 {
            lf_pow2_idx(pos, mask, sh, inv_sh)
        } else {
            pos % cap
        };
        let sl = unsafe (slots + idx);
        if unsafe (*sl).seq == (pos << 1 | 1) {
            let vp = (&mut unsafe (*sl).val) as *mut T;
            vp.free();
        }
        pos = pos.wrapping_add(1);
    }
}

/// Drop one handle; the one that observes the count fall to zero frees any buffered payloads, the state,
/// and the block. AcqRel, as for an `Arc`: the decrement chain orders every handle's last touch before
/// the free. `pub` for linkage.
pub unsafe fn release<T>(p: *mut ChannelInner<T>)
    requires rc_share(p, 0, 1)
{
    let prev = unsafe atomic::sub_usize(&mut (*p).strong, 1, atomics::MemoryOrder::AcqRel as i32);
    if prev != 1 {
        return;
    }
    let bytes = unsafe (*p).bytes;
    unsafe lf_drop_buffered(p);
    let sp = (&mut unsafe (*p).state) as *mut sync::Mutex<ChannelState<T>>;
    unsafe (*sp).free();
    let mut g = Global {};
    unsafe g.dealloc(p, bytes, block_align::<T>());
}

// --- lock-free Vyukov bounded MPMC helpers -------------------------------------------------------------

// Short spin before locking the slow-path wait mutex and parking a coroutine when the ring is
// transiently full/empty and no waiters are queued yet (matches `RawMutex`'s spin-before-park so active
// batch/ping-pong peers hand off in user space instead of paying a full coroutine park/unpark per batch).
const LF_WAIT_SPINS: i32 = 32;

// Attempt one lock-free push into a bounded Vyukov ring (`(*p).lf == true`).
fn lf_try_push<T>(p: *mut ChannelInner<T>, value: T) LfPush<T> {
    if unlikely(
        unsafe atomic::load_i32(&mut (*p).a_closed, 1) != 0 || unsafe atomic::load_i64(&mut (*p).a_receivers, 1) == 0,
    ) {
        return Closed(value);
    }
    let slots = unsafe (*p).lf_slots;
    let cap = unsafe (*p).lf_cap;
    let mask = unsafe (*p).lf_mask;
    let pow2 = unsafe (*p).lf_pow2;
    let sh = unsafe (*p).lf_sh;
    let inv_sh = unsafe (*p).lf_inv_sh;
    let mut pos = unsafe atomic::load_usize((*p).lf_tail.as_mut_ptr(), 0);
    let mut backoff: i32 = 1;
    loop {
        let idx = if pow2 {
            lf_pow2_idx(pos, mask, sh, inv_sh)
        } else {
            pos % cap
        };
        let sl = unsafe (slots + idx);
        let seq = unsafe atomic::load_usize(&mut unsafe (*sl).seq, 1);
        let turn = pos << 1;
        let dif = seq as isize - turn as isize;
        if dif == 0 {
            if unsafe atomic::cas_usize((*p).lf_tail.as_mut_ptr(), pos, pos + 1, false, 0, 0) {
                unsafe (*sl).val = value;
                unsafe atomic::store_usize(&mut unsafe (*sl).seq, turn | 1, LF_PUB_ORDER);
                return Pushed;
            }
        } else if dif < 0 {
            return Full(value);
        }
        for _ in 0..backoff {
            sc_runtime::sc_rt_cpu_relax();
        }
        if backoff < 8 {
            backoff = backoff << 1;
        }
        pos = unsafe atomic::load_usize((*p).lf_tail.as_mut_ptr(), 0);
    }
}

// Attempt one lock-free pop from a bounded Vyukov ring (`(*p).lf == true`).
fn lf_try_pop<T>(p: *mut ChannelInner<T>) Option<T> {
    let slots = unsafe (*p).lf_slots;
    let cap = unsafe (*p).lf_cap;
    let mask = unsafe (*p).lf_mask;
    let pow2 = unsafe (*p).lf_pow2;
    let sh = unsafe (*p).lf_sh;
    let inv_sh = unsafe (*p).lf_inv_sh;
    let mut pos = unsafe atomic::load_usize((*p).lf_head.as_mut_ptr(), 0);
    let mut backoff: i32 = 1;
    loop {
        let idx = if pow2 {
            lf_pow2_idx(pos, mask, sh, inv_sh)
        } else {
            pos % cap
        };
        let sl = unsafe (slots + idx);
        let seq = unsafe atomic::load_usize(&mut unsafe (*sl).seq, 1);
        let want = pos << 1 | 1;
        let dif = seq as isize - want as isize;
        if dif == 0 {
            if unsafe atomic::cas_usize((*p).lf_head.as_mut_ptr(), pos, pos + 1, false, 0, 0) {
                let v = unsafe {
                    (*sl).val
                };
                unsafe atomic::store_usize(&mut unsafe (*sl).seq, pos + cap << 1, LF_PUB_ORDER);
                return Some(v);
            }
        } else if dif < 0 {
            return None;
        }
        for _ in 0..backoff {
            sc_runtime::sc_rt_cpu_relax();
        }
        if backoff < 8 {
            backoff = backoff << 1;
        }
        pos = unsafe atomic::load_usize((*p).lf_head.as_mut_ptr(), 0);
    }
}

@inline
fn lf_commit_push_batch<T>(
    slots: *mut ChanSlot<T>,
    sl0: *mut ChanSlot<T>,
    pos: usize,
    fit: usize,
    cap: usize,
    mask: usize,
    pow2: bool,
    sh: u8,
    inv_sh: u8,
    items: &mut Vector<T>,
)
    requires 1 <= fit && fit <= items.len() && (!pow2 ==> cap > 0)
    ensures items.len() as int + fit as int == old(items.len()) as int
{
    ghost let want = items.len();
    // Write all payloads in FIFO order first, then publish `seq` in reverse (fit-1 down to 0) so
    // slot 0 becomes visible LAST: a racing consumer sees the full batch ready at once instead of
    // draining fragmented partial slices while the producer is still filling.
    if likely(pow2) {
        for k in 0..fit
            invariant 0 <= k && k <= fit && fit <= want && items.len() as int + k as int == want as int
        {
            let p_k = pos.wrapping_add(k);
            let slk = unsafe (slots + lf_pow2_idx(p_k, mask, sh, inv_sh));
            switch items.pop() {
                Some(v) => {
                    unsafe (*slk).val = v;
                },
                None => {},
            }
        }
        let mut k = fit;
        while k > 1 {
            k = k - 1;
            let p_k = pos.wrapping_add(k);
            let slk = unsafe (slots + lf_pow2_idx(p_k, mask, sh, inv_sh));
            unsafe atomic::store_usize(&mut unsafe (*slk).seq, p_k << 1 | 1, 2);
        }
    } else {
        for k in 0..fit
            invariant 0 <= k && k <= fit && fit <= want && items.len() as int + k as int == want as int
        {
            let p_k = pos.wrapping_add(k);
            let slk = unsafe (slots + p_k % cap);
            switch items.pop() {
                Some(v) => {
                    unsafe (*slk).val = v;
                },
                None => {},
            }
        }
        let mut k = fit;
        while k > 1 {
            k = k - 1;
            let p_k = pos.wrapping_add(k);
            let slk = unsafe (slots + p_k % cap);
            unsafe atomic::store_usize(&mut unsafe (*slk).seq, p_k << 1 | 1, 2);
        }
    }
    unsafe atomic::store_usize(&mut unsafe (*sl0).seq, pos << 1 | 1, LF_PUB_ORDER);
}

// Lock-free batch push: claim up to `items.len()` ready slots in ONE `lf_tail` CAS.
// Returns `>= 0` (number pushed; 0 means full), or `-1` if closed / no receivers.
fn lf_try_push_batch<T>(p: *mut ChannelInner<T>, items: &mut Vector<T>) isize
    panics if true
    ensures |r| r <= 0 ==> items.len() == old(items.len())
    ensures |r| r > 0 ==> r as int <= old(items.len()) as int && items.len() as int + r as int == old(items.len()) as int
{
    if unlikely(
        unsafe atomic::load_i32(&mut (*p).a_closed, 1) != 0 || unsafe atomic::load_i64(&mut (*p).a_receivers, 1) == 0,
    ) {
        return -1;
    }
    let want = items.len();
    if want == 0 {
        return 0;
    }
    let slots = unsafe (*p).lf_slots;
    let cap = unsafe (*p).lf_cap;
    let mask = unsafe (*p).lf_mask;
    let pow2 = unsafe (*p).lf_pow2;
    let sh = unsafe (*p).lf_sh;
    let inv_sh = unsafe (*p).lf_inv_sh;
    let mut limit = if want < cap {
        want
    } else {
        cap
    };
    if limit > isize::MAX as usize {
        limit = isize::MAX as usize;
    }
    if limit == 0 {
        return 0;
    }
    let mut pos = unsafe atomic::load_usize((*p).lf_tail.as_mut_ptr(), 0);
    let mut backoff: i32 = 1;
    loop {
        let idx0 = if pow2 {
            lf_pow2_idx(pos, mask, sh, inv_sh)
        } else {
            pos % cap
        };
        let sl0 = unsafe (slots + idx0);
        // Relaxed loads in the probe loop paired with ONE Acquire fence after winning `lf_tail` CAS.
        let seq0 = unsafe atomic::load_usize(&mut unsafe (*sl0).seq, 0);
        let dif0 = seq0 as isize - (pos << 1) as isize;
        if dif0 < 0 {
            return 0;
        }
        if dif0 > 0 {
            for _ in 0..backoff {
                sc_runtime::sc_rt_cpu_relax();
            }
            if backoff < 8 {
                backoff = backoff << 1;
            }
            pos = unsafe atomic::load_usize((*p).lf_tail.as_mut_ptr(), 0);
            continue;
        }
        let mut fit: usize = 1;
        if likely(pow2) {
            while fit < limit
                invariant 1 <= fit && fit <= limit
            {
                let p_k = pos.wrapping_add(fit);
                let slk = unsafe (slots + lf_pow2_idx(p_k, mask, sh, inv_sh));
                if unsafe atomic::load_usize(&mut unsafe (*slk).seq, 0) != p_k << 1 {
                    break;
                }
                fit = fit + 1;
            }
        } else {
            while fit < limit
                invariant 1 <= fit && fit <= limit
            {
                let p_k = pos.wrapping_add(fit);
                let slk = unsafe (slots + p_k % cap);
                if unsafe atomic::load_usize(&mut unsafe (*slk).seq, 0) != p_k << 1 {
                    break;
                }
                fit = fit + 1;
            }
        }
        if unsafe atomic::cas_usize((*p).lf_tail.as_mut_ptr(), pos, pos.wrapping_add(fit), false, 0, 0) {
            atomic::fence(1);
            lf_commit_push_batch(slots, sl0, pos, fit, cap, mask, pow2, sh, inv_sh, items);
            return fit as isize;
        }
        for _ in 0..backoff {
            sc_runtime::sc_rt_cpu_relax();
        }
        if backoff < 8 {
            backoff = backoff << 1;
        }
        pos = unsafe atomic::load_usize((*p).lf_tail.as_mut_ptr(), 0);
    }
}

// Lock-free batch pop: claim up to `max` ready slots in ONE `lf_head` CAS and append to `out`.
fn lf_try_pop_batch<T>(p: *mut ChannelInner<T>, out: &mut Vector<T>, max: usize) usize
    panics if true
    ensures |r| r <= max && out.len() as int == old(out.len()) as int + r as int
{
    let slots = unsafe (*p).lf_slots;
    let cap = unsafe (*p).lf_cap;
    let mask = unsafe (*p).lf_mask;
    let pow2 = unsafe (*p).lf_pow2;
    let sh = unsafe (*p).lf_sh;
    let inv_sh = unsafe (*p).lf_inv_sh;
    let limit = if max < cap {
        max
    } else {
        cap
    };
    if limit == 0 {
        return 0;
    }
    let mut pos = unsafe atomic::load_usize((*p).lf_head.as_mut_ptr(), 0);
    let mut backoff: i32 = 1;
    loop {
        let idx0 = if pow2 {
            lf_pow2_idx(pos, mask, sh, inv_sh)
        } else {
            pos % cap
        };
        let sl0 = unsafe (slots + idx0);
        // Relaxed loads in the probe loop paired with ONE Acquire fence after winning `lf_head` CAS.
        let seq0 = unsafe atomic::load_usize(&mut unsafe (*sl0).seq, 0);
        let dif0 = seq0 as isize - (pos << 1 | 1) as isize;
        if dif0 < 0 {
            return 0;
        }
        if dif0 > 0 {
            for _ in 0..backoff {
                sc_runtime::sc_rt_cpu_relax();
            }
            if backoff < 8 {
                backoff = backoff << 1;
            }
            pos = unsafe atomic::load_usize((*p).lf_head.as_mut_ptr(), 0);
            continue;
        }
        let mut fit: usize = 1;
        if likely(pow2) {
            while fit < limit
                invariant 1 <= fit && fit <= limit
            {
                let p_k = pos.wrapping_add(fit);
                let slk = unsafe (slots + lf_pow2_idx(p_k, mask, sh, inv_sh));
                if unsafe atomic::load_usize(&mut unsafe (*slk).seq, 0) != (p_k << 1 | 1) {
                    break;
                }
                fit = fit + 1;
            }
        } else {
            while fit < limit
                invariant 1 <= fit && fit <= limit
            {
                let p_k = pos.wrapping_add(fit);
                let slk = unsafe (slots + p_k % cap);
                if unsafe atomic::load_usize(&mut unsafe (*slk).seq, 0) != (p_k << 1 | 1) {
                    break;
                }
                fit = fit + 1;
            }
        }
        if unsafe atomic::cas_usize((*p).lf_head.as_mut_ptr(), pos, pos.wrapping_add(fit), false, 0, 0) {
            atomic::fence(1);
            out.reserve(fit);
            ghost let out0 = out.len();
            // Read all payloads in FIFO order first, then recycle `seq` in reverse (fit-1 down to 0) so
            // slot 0 becomes free LAST and a racing batch producer sees all freed slots together.
            if likely(pow2) {
                for k in 0..fit
                    invariant 0 <= k && k <= fit && out.len() as int == out0 as int + k as int
                {
                    let p_k = pos.wrapping_add(k);
                    let slk = unsafe (slots + lf_pow2_idx(p_k, mask, sh, inv_sh));
                    let v = unsafe {
                        (*slk).val
                    };
                    out.push(v);
                }
                let mut k = fit;
                while k > 1 {
                    k = k - 1;
                    let p_k = pos.wrapping_add(k);
                    let slk = unsafe (slots + lf_pow2_idx(p_k, mask, sh, inv_sh));
                    unsafe atomic::store_usize(&mut unsafe (*slk).seq, p_k.wrapping_add(cap) << 1, 2);
                }
            } else {
                for k in 0..fit
                    invariant 0 <= k && k <= fit && out.len() as int == out0 as int + k as int
                {
                    let p_k = pos.wrapping_add(k);
                    let slk = unsafe (slots + p_k % cap);
                    let v = unsafe {
                        (*slk).val
                    };
                    out.push(v);
                }
                let mut k = fit;
                while k > 1 {
                    k = k - 1;
                    let p_k = pos.wrapping_add(k);
                    let slk = unsafe (slots + p_k % cap);
                    unsafe atomic::store_usize(&mut unsafe (*slk).seq, p_k.wrapping_add(cap) << 1, 2);
                }
            }
            unsafe atomic::store_usize(&mut unsafe (*sl0).seq, pos.wrapping_add(cap) << 1, LF_PUB_ORDER);
            return fit;
        }
        for _ in 0..backoff {
            sc_runtime::sc_rt_cpu_relax();
        }
        if backoff < 8 {
            backoff = backoff << 1;
        }
        pos = unsafe atomic::load_usize((*p).lf_head.as_mut_ptr(), 0);
    }
}

// Wake waiting receiver(s) after a lock-free push.
// Dekker ordering (`lf_wake_fence` + `lf_lock_is_locked` before `not_empty.has_waiters()`) pairs with
// slow-path receivers and `select` (which lock `recv_lock`, SeqCst fence, check ring, register on
// `not_empty`, unlock).
fn lf_wake_recv<T>(p: *mut ChannelInner<T>, n: usize) {
    lf_wake_fence();
    let inner = &unsafe p[0];
    if unlikely(unsafe lf_lock_is_locked(&mut (*p).recv_wait.get_mut().lock) || inner.recv_wait.get().cv.has_waiters()) {
        unsafe sync::raw_mutex_lock(&mut (*p).recv_wait.get_mut().lock);
        if n == 1 {
            inner.recv_wait.get().cv.notify_one();
        } else {
            inner.recv_wait.get().cv.notify_some(n);
        }
        unsafe sync::raw_mutex_unlock(&mut (*p).recv_wait.get_mut().lock);
    }
}

// Wake waiting sender(s) after a lock-free pop. Symmetric to `lf_wake_recv`, using `send_lock` + `not_full`
// so sender contention never interferes with receiver fast-path wakes.
fn lf_wake_send<T>(p: *mut ChannelInner<T>, n: usize) {
    lf_wake_fence();
    let inner = &unsafe p[0];
    if unlikely(unsafe lf_lock_is_locked(&mut (*p).send_wait.get_mut().lock) || inner.send_wait.get().cv.has_waiters()) {
        unsafe sync::raw_mutex_lock(&mut (*p).send_wait.get_mut().lock);
        if n == 1 {
            inner.send_wait.get().cv.notify_one();
        } else {
            inner.send_wait.get().cv.notify_some(n);
        }
        unsafe sync::raw_mutex_unlock(&mut (*p).send_wait.get_mut().lock);
    }
}

extend<T> Channel<T> {
    /// A new channel buffering up to `capacity` items (at least one). A `send` into a full buffer waits.
    pub fn bounded(capacity: usize) Channel<T>
        panics if true
    {
        let cap = if capacity == 0 {
            1usize
        } else {
            capacity
        };
        return Channel::<T> { inner: new_block::<T>(cap, false) };
    }
    /// A new channel with no capacity limit: the ring grows as needed, so `send` never waits. Use it only
    /// when the producers are known to outpace the consumers by a bounded amount: `bounded` is what keeps
    /// a runaway producer from exhausting memory.
    pub fn unbounded() Channel<T>
        panics if true
    {
        return Channel::<T> { inner: new_block::<T>(UNBOUNDED_START, true) };
    }
    /// The shared block. `pub` for linkage; not user-facing.
    pub fn get(self: &Channel<T>) &ChannelInner<T> {
        return &unsafe self.inner[0];
    }
    /// A new sending handle.
    pub fn sender(self: &Channel<T>) Sender<T> {
        let _ = unsafe atomic::add_i64(&mut (*self.inner).a_senders, 1, 0);
        return Sender::<T> { inner: unsafe retain(self.inner) };
    }
    /// A new receiving handle.
    pub fn receiver(self: &Channel<T>) Receiver<T> {
        let _ = unsafe atomic::add_i64(&mut (*self.inner).a_receivers, 1, 0);
        return Receiver::<T> { inner: unsafe retain(self.inner) };
    }
}

extend<T> Channel<T> as Free {
    pub fn free(self: &mut Channel<T>) {
        unsafe release(self.inner);
    }
}

extend<T> Sender<T> {
    /// The shared block. `pub` for linkage; not user-facing.
    pub fn get(self: &Sender<T>) &ChannelInner<T> {
        return &unsafe self.inner[0];
    }
    /// Another producer handle for the same channel.
    pub fn clone(self: &Sender<T>) Sender<T> {
        let _ = unsafe atomic::add_i64(&mut (*self.inner).a_senders, 1, 0);
        return Sender::<T> { inner: unsafe retain(self.inner) };
    }
    /// Wait until there is room, then send `value`. Returns `Rejected(value)` if the channel is closed or has
    /// no receivers left (the value is handed back so the caller keeps ownership).
    pub fn send(self: &Sender<T>, value: T) SendResult<T> {
        return self.send_deadline(value, 0);
    }
    /// `send`, giving up after `d`. A timeout also returns `Rejected(value)`, so the value is never lost.
    pub fn send_timeout(self: &Sender<T>, value: T, d: time::Duration) SendResult<T> {
        return self.send_deadline(value, time::deadline_in(d));
    }
    /// `send` with an explicit monotonic `deadline` (a `time::deadline_in` value; `0` waits forever). The
    /// body of `send`/`send_timeout`; also `pub` because a deadline computed once and reused across several
    /// operations is the honest way to bound a whole sequence.
    pub fn send_deadline(self: &Sender<T>, value: T, deadline: u64) SendResult<T> {
        let inner = self.get();
        if likely(inner.lf) {
            if unlikely(runtime::deadlock_detect_on()) {
                let mut g = inner.state.lock();
                note_chan_owner(&mut g.get_mut().sole_sender);
            }
            let mut val = value;
            loop {
                switch lf_try_push(self.inner, val) {
                    Pushed => {
                        lf_wake_recv(self.inner, 1);
                        return Sent;
                    },
                    Closed(v) => {
                        return Rejected(v);
                    },
                    Full(v) => {
                        val = v;
                    },
                }
                if !inner.send_wait.get().cv.has_waiters() && runtime::worker_count() > 1 {
                    let mut spins: i32 = 0;
                    while spins < LF_WAIT_SPINS {
                        sc_runtime::sc_rt_cpu_relax();
                        switch lf_try_push(self.inner, val) {
                            Pushed => {
                                lf_wake_recv(self.inner, 1);
                                return Sent;
                            },
                            Closed(v) => {
                                return Rejected(v);
                            },
                            Full(v) => {
                                val = v;
                            },
                        }
                        if inner.send_wait.get().cv.has_waiters() {
                            break;
                        }
                        spins = spins + 1;
                    }
                }
                // Slow path: ring was full; lock `send_lock`, fence, re-check, and wait on `not_full`.
                let mut holder: u64 = 0;
                if unlikely(runtime::deadlock_detect_on()) {
                    let g = inner.state.lock();
                    let n_rcv = unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1);
                    holder = single_owner(g.get().sole_receiver, n_rcv);
                }
                unsafe sync::raw_mutex_lock(&mut (*self.inner).send_wait.get_mut().lock);
                atomic::fence(4);
                switch lf_try_push(self.inner, val) {
                    Pushed => {
                        unsafe sync::raw_mutex_unlock(&mut (*self.inner).send_wait.get_mut().lock);
                        lf_wake_recv(self.inner, 1);
                        return Sent;
                    },
                    Closed(v) => {
                        unsafe sync::raw_mutex_unlock(&mut (*self.inner).send_wait.get_mut().lock);
                        return Rejected(v);
                    },
                    Full(v) => {
                        val = v;
                    },
                }
                if runtime::tracing() {
                    runtime::trace("channel: send blocks (full)", runtime::current_id());
                }
                let mut eff_dl = deadline;
                let sd = runtime::current_deadline();
                if sd != 0 && (eff_dl == 0 || sd < eff_dl) {
                    eff_dl = sd;
                }
                if eff_dl != 0 && time::remaining_ns(eff_dl) == 0 {
                    unsafe sync::raw_mutex_unlock(&mut (*self.inner).send_wait.get_mut().lock);
                    return Rejected(val);
                }
                let n_senders = (unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1)) as u64;
                let n_receivers = (unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1)) as u64;
                let r = unsafe inner.send_wait.get().cv.wait_raw_ex_unlock(
                    &mut (*self.inner).send_wait.get_mut().lock,
                    eff_dl,
                    true,
                    runtime::WK_CHANNEL_SEND,
                    0,
                    holder,
                    n_senders,
                    n_receivers,
                );
                if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                    let _ = runtime::cancel_after_wait(true);
                    return Rejected(val);
                }
            }
        }
        let mut g = inner.state.lock();
        if unlikely(runtime::deadlock_detect_on()) {
            note_chan_owner(&mut g.get_mut().sole_sender);
        }
        loop {
            let mut n_senders: u64 = 0;
            let mut n_receivers: u64 = 0;
            let mut holder: u64 = 0;
            {
                let s = g.get_mut();
                let closed = unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0;
                let rcv = unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1);
                if unlikely(closed || rcv == 0) {
                    return Rejected(value);
                }
                if likely(s.count < s.cap || s.unbounded) {
                    s.push(value);
                    inner.recv_wait.get().cv.notify_one();
                    return Sent;
                }
                n_senders = (unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1)) as u64;
                n_receivers = rcv as u64;
                holder = single_owner(s.sole_receiver, rcv);
            }
            if runtime::tracing() {
                runtime::trace("channel: send blocks (full)", runtime::current_id());
            }
            let mut eff_dl = deadline;
            let sd = runtime::current_deadline();
            if sd != 0 && (eff_dl == 0 || sd < eff_dl) {
                eff_dl = sd;
            }
            if eff_dl != 0 && time::remaining_ns(eff_dl) == 0 {
                return Rejected(value);
            }
            let r = unsafe inner.send_wait.get().cv.wait_raw_ex(
                g.lock_handle(),
                eff_dl,
                true,
                runtime::WK_CHANNEL_SEND,
                0,
                holder,
                n_senders,
                n_receivers,
            );
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                let _ = runtime::cancel_after_wait(true);
                return Rejected(value);
            }
        }
    }
    /// Send without waiting. Returns `Rejected(value)` if the buffer is full or the channel is closed.
    pub fn try_send(self: &Sender<T>, value: T) SendResult<T> {
        let inner = self.get();
        if likely(inner.lf) {
            if unlikely(runtime::deadlock_detect_on()) {
                let mut g = inner.state.lock();
                note_chan_owner(&mut g.get_mut().sole_sender);
            }
            switch lf_try_push(self.inner, value) {
                Pushed => {
                    lf_wake_recv(self.inner, 1);
                    return Sent;
                },
                Closed(v) => {
                    return Rejected(v);
                },
                Full(v) => {
                    return Rejected(v);
                },
            }
        }
        let mut g = inner.state.lock();
        if unlikely(runtime::deadlock_detect_on()) {
            note_chan_owner(&mut g.get_mut().sole_sender);
        }
        let s = g.get_mut();
        let closed = unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0;
        let rcv = unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1);
        if closed || rcv == 0 || s.count >= s.cap && !s.unbounded {
            return Rejected(value);
        }
        s.push(value);
        inner.recv_wait.get().cv.notify_one();
        return Sent;
    }
    @inline
    fn lf_spin_push_batch(self: &Sender<T>, items: &mut Vector<T>) isize
        panics if true
        ensures |r| r <= 0 ==> items.len() == old(items.len())
        ensures |r| r > 0 ==> r as int <= old(items.len()) as int && items.len() as int + r as int == old(items.len()) as int
    {
        let inner = self.get();
        if !inner.send_wait.get().cv.has_waiters() && runtime::worker_count() > 1 {
            let mut spins: i32 = 0;
            while spins < LF_WAIT_SPINS
                invariant items.len() == old(items.len())
            {
                sc_runtime::sc_rt_cpu_relax();
                let got = lf_try_push_batch(self.inner, items);
                if got != 0 {
                    return got;
                }
                if inner.send_wait.get().cv.has_waiters() {
                    break;
                }
                spins = spins + 1;
            }
        }
        return 0;
    }

    @inline
    fn send_batch_lf(self: &Sender<T>, items: &mut Vector<T>) usize
        panics if true
        ensures |r| r <= old(items.len()) && items.len() as int + r as int == old(items.len()) as int
    {
        let inner = self.get();
        let mut sent: usize = 0;
        let mut open = true;
        let mut cancelled = false;
        if unlikely(runtime::deadlock_detect_on()) {
            let mut g = inner.state.lock();
            note_chan_owner(&mut g.get_mut().sole_sender);
        }
        while open && !cancelled && !items.is_empty()
            invariant items.len() as int + sent as int == old(items.len()) as int
        {
            let pushed = lf_try_push_batch(self.inner, items);
            if pushed > 0 {
                sent = sent + pushed as usize;
                lf_wake_recv(self.inner, pushed as usize);
                continue;
            }
            if pushed < 0 {
                open = false;
                break;
            }
            let got_batch = self.lf_spin_push_batch(items);
            if got_batch > 0 {
                sent = sent + got_batch as usize;
                lf_wake_recv(self.inner, got_batch as usize);
                continue;
            }
            if got_batch < 0 {
                open = false;
                break;
            }
            // Ring full: lock `send_lock`, fence, retry, and wait on `not_full`.
            let mut holder: u64 = 0;
            if unlikely(runtime::deadlock_detect_on()) {
                let g = inner.state.lock();
                let n_rcv = unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1);
                holder = single_owner(g.get().sole_receiver, n_rcv);
            }
            unsafe sync::raw_mutex_lock(&mut (*self.inner).send_wait.get_mut().lock);
            atomic::fence(4);
            let p2 = lf_try_push_batch(self.inner, items);
            if p2 > 0 {
                unsafe sync::raw_mutex_unlock(&mut (*self.inner).send_wait.get_mut().lock);
                sent = sent + p2 as usize;
                lf_wake_recv(self.inner, p2 as usize);
                continue;
            }
            if p2 < 0 {
                unsafe sync::raw_mutex_unlock(&mut (*self.inner).send_wait.get_mut().lock);
                open = false;
                break;
            }
            if runtime::tracing() {
                runtime::trace("channel: send_batch blocks (full)", runtime::current_id());
            }
            let sd = runtime::current_deadline();
            if sd != 0 && time::remaining_ns(sd) == 0 {
                unsafe sync::raw_mutex_unlock(&mut (*self.inner).send_wait.get_mut().lock);
                cancelled = true;
                break;
            }
            let n_senders = (unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1)) as u64;
            let n_receivers = (unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1)) as u64;
            let r = unsafe inner.send_wait.get().cv.wait_raw_ex_unlock(
                &mut (*self.inner).send_wait.get_mut().lock,
                sd,
                true,
                runtime::WK_CHANNEL_SEND,
                0,
                holder,
                n_senders,
                n_receivers,
            );
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                let _ = runtime::cancel_after_wait(true);
                cancelled = true;
                break;
            }
        }
        items.reverse();
        return sent;
    }

    /// Send every item in `items`, in order, amortizing synchronization per batch of free slots instead of
    /// once per item; returns how many were sent. `items` is left EMPTY when they all went; when the channel
    /// closes or loses its last receiver part-way, the ones not sent stay in it, in order, so ownership is
    /// never lost. A cancelled wait for room likewise leaves the remainder in `items`.
    pub fn send_batch(self: &Sender<T>, items: &mut Vector<T>) usize
        panics if true
        ensures |r| r <= old(items.len()) && items.len() as int + r as int == old(items.len()) as int
    {
        // Reversed, so the next item to send is a `pop` (O(1)) rather than a front removal that shifts
        // everything after it. Reversed back before returning, so a caller left holding a partial batch finds
        // its remainder in the order it passed in.
        items.reverse();
        let inner = self.get();
        if likely(inner.lf) {
            return self.send_batch_lf(items);
        }
        let mut sent: usize = 0;
        let mut open = true;
        let mut cancelled = false;
        while open && !cancelled && !items.is_empty()
            invariant items.len() as int + sent as int == old(items.len()) as int
        {
            let mut g = inner.state.lock();
            if unlikely(runtime::deadlock_detect_on()) {
                note_chan_owner(&mut g.get_mut().sole_sender);
            }
            loop {
                let mut ready = false;
                let mut n_senders: u64 = 0;
                let mut n_receivers: u64 = 0;
                let mut holder: u64 = 0;
                {
                    let s = g.get();
                    let closed = unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0;
                    let rcv = unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1);
                    open = !closed && rcv != 0;
                    ready = s.count < s.cap || s.unbounded;
                    if !ready && open {
                        n_senders = (unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1)) as u64;
                        n_receivers = rcv as u64;
                        holder = single_owner(s.sole_receiver, rcv);
                    }
                }
                if ready || !open {
                    break;
                }
                if runtime::tracing() {
                    runtime::trace("channel: send_batch blocks (full)", runtime::current_id());
                }
                let sd = runtime::current_deadline();
                if sd != 0 && time::remaining_ns(sd) == 0 {
                    cancelled = true;
                    break;
                }
                let r = unsafe inner.send_wait.get().cv.wait_raw_ex(
                    g.lock_handle(),
                    sd,
                    true,
                    runtime::WK_CHANNEL_SEND,
                    0,
                    holder,
                    n_senders,
                    n_receivers,
                );
                if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                    let _ = runtime::cancel_after_wait(true);
                    cancelled = true;
                    break;
                }
            }
            if open && !cancelled {
                let sm = g.get_mut();
                let mut n: usize = 0;
                while !items.is_empty() && (sm.count < sm.cap || sm.unbounded)
                    invariant items.len() as int + sent as int + n as int == old(items.len()) as int
                {
                    switch items.pop() {
                        Some(v) => {
                            if sm.count < sm.cap || sm.unbounded {
                                sm.push(v);
                                n = n + 1;
                            } else {
                                items.push(v);
                                break;
                            }
                        },
                        None => {},
                    }
                }
                sent = sent + n;
                inner.recv_wait.get().cv.notify_some(n);
            }
        }
        items.reverse();
        return sent;
    }
    /// Close the channel: no further sends succeed; buffered items stay readable until drained.
    pub fn close(self: &Sender<T>) {
        let inner = self.get();
        if inner.lf {
            unsafe atomic::store_i32(&mut (*self.inner).a_closed, 1, 2);
            atomic::fence(4);
            unsafe sync::raw_mutex_lock(&mut (*self.inner).recv_wait.get_mut().lock);
            inner.recv_wait.get().cv.notify_all();
            unsafe sync::raw_mutex_unlock(&mut (*self.inner).recv_wait.get_mut().lock);
            unsafe sync::raw_mutex_lock(&mut (*self.inner).send_wait.get_mut().lock);
            inner.send_wait.get().cv.notify_all();
            unsafe sync::raw_mutex_unlock(&mut (*self.inner).send_wait.get_mut().lock);
            return;
        }
        let _g = inner.state.lock();
        unsafe atomic::store_i32(&mut (*self.inner).a_closed, 1, 2);
        inner.recv_wait.get().cv.notify_all();
        inner.send_wait.get().cv.notify_all();
    }
}

extend<T> Sender<T> as Free {
    pub fn free(self: &mut Sender<T>) {
        let p = self.inner;
        if unsafe atomic::sub_i64(&mut (*p).a_senders, 1, 3) == 1 {
            // No producers left: wake blocked receivers under the lock so they cannot miss the transition.
            if unsafe (*p).lf {
                atomic::fence(4);
                unsafe sync::raw_mutex_lock(&mut (*p).recv_wait.get_mut().lock);
                (unsafe (*p).recv_wait.get()).cv.notify_all();
                unsafe sync::raw_mutex_unlock(&mut (*p).recv_wait.get_mut().lock);
            } else {
                let inner = self.get();
                let _g = inner.state.lock();
                inner.recv_wait.get().cv.notify_all();
            }
        }
        unsafe release(p);
    }
}

extend<T> Receiver<T> {
    /// The shared block. `pub` for linkage; not user-facing.
    pub fn get(self: &Receiver<T>) &ChannelInner<T> {
        return &unsafe self.inner[0];
    }
    /// Another consumer handle for the same channel.
    pub fn clone(self: &Receiver<T>) Receiver<T> {
        let _ = unsafe atomic::add_i64(&mut (*self.inner).a_receivers, 1, 0);
        return Receiver::<T> { inner: unsafe retain(self.inner) };
    }
    /// Wait for an item and take it, or return `None` once the channel is closed (or has no senders left)
    /// and the buffer is drained.
    pub fn recv(self: &Receiver<T>) Option<T> {
        return self.recv_deadline(0);
    }
    /// `recv`, giving up after `d`. `None` means "timed out", "closed and drained", or both.
    pub fn recv_timeout(self: &Receiver<T>, d: time::Duration) Option<T> {
        return self.recv_deadline(time::deadline_in(d));
    }
    /// `recv` with an explicit monotonic `deadline` (a `time::deadline_in` value; `0` waits forever). The
    /// body of `recv`/`recv_timeout`; also `pub` so one deadline can bound a whole sequence of operations.
    pub fn recv_deadline(self: &Receiver<T>, deadline: u64) Option<T> {
        let inner = self.get();
        if likely(inner.lf) {
            if unlikely(runtime::deadlock_detect_on()) {
                let mut g = inner.state.lock();
                note_chan_owner(&mut g.get_mut().sole_receiver);
            }
            loop {
                switch lf_try_pop(self.inner) {
                    Some(v) => {
                        lf_wake_send(self.inner, 1);
                        return Some(v);
                    },
                    None => {},
                }
                if !inner.recv_wait.get().cv.has_waiters() && runtime::worker_count() > 1 {
                    let mut spins: i32 = 0;
                    while spins < LF_WAIT_SPINS {
                        if unlikely(
                            unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0 || unsafe atomic::load_i64(
                                &mut (*self.inner).a_senders,
                                1,
                            ) == 0,
                        ) {
                            break;
                        }
                        sc_runtime::sc_rt_cpu_relax();
                        switch lf_try_pop(self.inner) {
                            Some(v) => {
                                lf_wake_send(self.inner, 1);
                                return Some(v);
                            },
                            None => {},
                        }
                        if inner.recv_wait.get().cv.has_waiters() {
                            break;
                        }
                        spins = spins + 1;
                    }
                }
                // Slow path: ring was empty; lock `recv_lock`, fence, re-check, and wait on `not_empty`.
                let mut holder: u64 = 0;
                if unlikely(runtime::deadlock_detect_on()) {
                    let g = inner.state.lock();
                    let n_snd = unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1);
                    holder = single_owner(g.get().sole_sender, n_snd);
                }
                unsafe sync::raw_mutex_lock(&mut (*self.inner).recv_wait.get_mut().lock);
                atomic::fence(4);
                switch lf_try_pop(self.inner) {
                    Some(v) => {
                        unsafe sync::raw_mutex_unlock(&mut (*self.inner).recv_wait.get_mut().lock);
                        lf_wake_send(self.inner, 1);
                        return Some(v);
                    },
                    None => {},
                }
                let closed = unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0;
                let snd = unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1);
                if closed || snd == 0 {
                    unsafe sync::raw_mutex_unlock(&mut (*self.inner).recv_wait.get_mut().lock);
                    // Drain any in-flight sender that claimed a slot before close() before reporting empty.
                    if unsafe atomic::load_usize((*self.inner).lf_head.as_mut_ptr(), 1) != unsafe atomic::load_usize(
                        (*self.inner).lf_tail.as_mut_ptr(),
                        1,
                    ) {
                        sc_runtime::sc_rt_cpu_relax();
                        continue;
                    }
                    return None;
                }
                if runtime::tracing() {
                    runtime::trace("channel: recv blocks (empty)", runtime::current_id());
                }
                let mut eff_dl = deadline;
                let sd = runtime::current_deadline();
                if sd != 0 && (eff_dl == 0 || sd < eff_dl) {
                    eff_dl = sd;
                }
                if eff_dl != 0 && time::remaining_ns(eff_dl) == 0 {
                    unsafe sync::raw_mutex_unlock(&mut (*self.inner).recv_wait.get_mut().lock);
                    return None;
                }
                let n_receivers = (unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1)) as u64;
                let r = unsafe inner.recv_wait.get().cv.wait_raw_ex_unlock(
                    &mut (*self.inner).recv_wait.get_mut().lock,
                    eff_dl,
                    true,
                    runtime::WK_CHANNEL_RECV,
                    0,
                    holder,
                    snd as u64,
                    n_receivers,
                );
                if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                    let _ = runtime::cancel_after_wait(true);
                    return None;
                }
            }
        }
        let mut g = inner.state.lock();
        if unlikely(runtime::deadlock_detect_on()) {
            note_chan_owner(&mut g.get_mut().sole_receiver);
        }
        loop {
            let mut n_senders: u64 = 0;
            let mut n_receivers: u64 = 0;
            let mut holder: u64 = 0;
            {
                let sm = g.get_mut();
                if likely(sm.count > 0) {
                    let v = sm.pop();
                    inner.send_wait.get().cv.notify_one();
                    return Some(v);
                }
                let closed = unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0;
                let snd = unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1);
                if closed || snd == 0 {
                    return None;
                }
                n_senders = snd as u64;
                n_receivers = (unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1)) as u64;
                holder = single_owner(sm.sole_sender, snd);
            }
            if runtime::tracing() {
                runtime::trace("channel: recv blocks (empty)", runtime::current_id());
            }
            let mut eff_dl = deadline;
            let sd = runtime::current_deadline();
            if sd != 0 && (eff_dl == 0 || sd < eff_dl) {
                eff_dl = sd;
            }
            if eff_dl != 0 && time::remaining_ns(eff_dl) == 0 {
                return None;
            }
            let r = unsafe inner.recv_wait.get().cv.wait_raw_ex(
                g.lock_handle(),
                eff_dl,
                true,
                runtime::WK_CHANNEL_RECV,
                0,
                holder,
                n_senders,
                n_receivers,
            );
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                let _ = runtime::cancel_after_wait(true);
                return None;
            }
        }
    }
    /// Take an item without blocking, or `None` if the buffer is empty (also `None` if closed and empty).
    pub fn try_recv(self: &Receiver<T>) Option<T> {
        let inner = self.get();
        if likely(inner.lf) {
            if unlikely(runtime::deadlock_detect_on()) {
                let mut g = inner.state.lock();
                note_chan_owner(&mut g.get_mut().sole_receiver);
            }
            switch lf_try_pop(self.inner) {
                Some(v) => {
                    lf_wake_send(self.inner, 1);
                    return Some(v);
                },
                None => {
                    return None;
                },
            }
        }
        let mut g = inner.state.lock();
        if unlikely(runtime::deadlock_detect_on()) {
            note_chan_owner(&mut g.get_mut().sole_receiver);
        }
        let s = g.get_mut();
        if s.count == 0 {
            return None;
        }
        let v = s.pop();
        inner.send_wait.get().cv.notify_one();
        return Some(v);
    }
    @inline
    fn recv_batch_lf(self: &Receiver<T>, out: &mut Vector<T>, max: usize) usize
        requires max > 0
        panics if true
        ensures |r| r <= max && out.len() as int == old(out.len()) as int + r as int
    {
        let inner = self.get();
        if unlikely(runtime::deadlock_detect_on()) {
            let mut g = inner.state.lock();
            note_chan_owner(&mut g.get_mut().sole_receiver);
        }
        loop
            invariant out.len() == old(out.len())
        {
            let got = lf_try_pop_batch(self.inner, out, max);
            if got > 0 {
                lf_wake_send(self.inner, got);
                return got;
            }
            if !inner.recv_wait.get().cv.has_waiters() && runtime::worker_count() > 1 {
                let mut spins: i32 = 0;
                while spins < LF_WAIT_SPINS
                    invariant out.len() == old(out.len())
                {
                    if unlikely(
                        unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0 || unsafe atomic::load_i64(
                            &mut (*self.inner).a_senders,
                            1,
                        ) == 0,
                    ) {
                        break;
                    }
                    sc_runtime::sc_rt_cpu_relax();
                    let g_spin = lf_try_pop_batch(self.inner, out, max);
                    if g_spin > 0 {
                        lf_wake_send(self.inner, g_spin);
                        return g_spin;
                    }
                    if inner.recv_wait.get().cv.has_waiters() {
                        break;
                    }
                    spins = spins + 1;
                }
            }
            let mut holder: u64 = 0;
            if unlikely(runtime::deadlock_detect_on()) {
                let g = inner.state.lock();
                let n_snd = unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1);
                holder = single_owner(g.get().sole_sender, n_snd);
            }
            unsafe sync::raw_mutex_lock(&mut (*self.inner).recv_wait.get_mut().lock);
            atomic::fence(4);
            let g2 = lf_try_pop_batch(self.inner, out, max);
            if g2 > 0 {
                unsafe sync::raw_mutex_unlock(&mut (*self.inner).recv_wait.get_mut().lock);
                lf_wake_send(self.inner, g2);
                return g2;
            }
            let closed = unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0;
            let snd = unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1);
            if closed || snd == 0 {
                unsafe sync::raw_mutex_unlock(&mut (*self.inner).recv_wait.get_mut().lock);
                if unsafe atomic::load_usize((*self.inner).lf_head.as_mut_ptr(), 1) != unsafe atomic::load_usize(
                    (*self.inner).lf_tail.as_mut_ptr(),
                    1,
                ) {
                    sc_runtime::sc_rt_cpu_relax();
                    continue;
                }
                return 0;
            }
            if runtime::tracing() {
                runtime::trace("channel: recv_batch blocks (empty)", runtime::current_id());
            }
            let sd = runtime::current_deadline();
            if sd != 0 && time::remaining_ns(sd) == 0 {
                unsafe sync::raw_mutex_unlock(&mut (*self.inner).recv_wait.get_mut().lock);
                return 0;
            }
            let n_receivers = (unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1)) as u64;
            let r = unsafe inner.recv_wait.get().cv.wait_raw_ex_unlock(
                &mut (*self.inner).recv_wait.get_mut().lock,
                sd,
                true,
                runtime::WK_CHANNEL_RECV,
                0,
                holder,
                snd as u64,
                n_receivers,
            );
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                let _ = runtime::cancel_after_wait(true);
                return 0;
            }
        }
    }

    /// Take up to `max` buffered items in one batch, appending them to `out` in order; returns how many
    /// were taken. Waits like `recv` until at least one is there, and returns 0 once the channel is closed
    /// and drained. `max` of 0 takes nothing and never waits. A cancelled wait takes nothing and reports 0.
    pub fn recv_batch(self: &Receiver<T>, out: &mut Vector<T>, max: usize) usize
        panics if true
        ensures |r| r <= max && out.len() as int == old(out.len()) as int + r as int
    {
        if max == 0 {
            return 0;
        }
        let inner = self.get();
        if likely(inner.lf) {
            return self.recv_batch_lf(out, max);
        }
        let mut g = inner.state.lock();
        if unlikely(runtime::deadlock_detect_on()) {
            note_chan_owner(&mut g.get_mut().sole_receiver);
        }
        loop {
            let mut ready = false;
            let mut done = false;
            let mut n_senders: u64 = 0;
            let mut n_receivers: u64 = 0;
            let mut holder: u64 = 0;
            {
                let s = g.get();
                ready = s.count > 0;
                let closed = unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0;
                let snd = unsafe atomic::load_i64(&mut (*self.inner).a_senders, 1);
                done = !ready && (closed || snd == 0);
                if !ready && !done {
                    n_senders = snd as u64;
                    n_receivers = (unsafe atomic::load_i64(&mut (*self.inner).a_receivers, 1)) as u64;
                    holder = single_owner(s.sole_sender, snd);
                }
            }
            if ready {
                break;
            }
            if done {
                return 0;
            }
            if runtime::tracing() {
                runtime::trace("channel: recv_batch blocks (empty)", runtime::current_id());
            }
            let sd = runtime::current_deadline();
            if sd != 0 && time::remaining_ns(sd) == 0 {
                return 0;
            }
            let r = unsafe inner.recv_wait.get().cv.wait_raw_ex(
                g.lock_handle(),
                sd,
                true,
                runtime::WK_CHANNEL_RECV,
                0,
                holder,
                n_senders,
                n_receivers,
            );
            if r == runtime::WR_CANCEL || r == runtime::WR_SHUTDOWN {
                let _ = runtime::cancel_after_wait(true);
                return 0;
            }
        }
        let sm = g.get_mut();
        let n = if max < sm.count {
            max
        } else {
            sm.count
        };
        out.reserve(n);
        let mut pulled: usize = 0;
        while pulled < n && sm.count > 0
            invariant pulled <= n && n <= max && out.len() == old(out.len()) + pulled
            decreases n - pulled
        {
            out.push(sm.pop());
            pulled = pulled + 1;
        }
        // Each slot freed can admit one sender.
        inner.send_wait.get().cv.notify_some(pulled);
        return pulled;
    }
}

extend<T> Receiver<T> as Free {
    pub fn free(self: &mut Receiver<T>) {
        let p = self.inner;
        if unsafe atomic::sub_i64(&mut (*p).a_receivers, 1, 3) == 1 {
            // No consumers left: wake blocked senders under the lock so they cannot miss the transition.
            if unsafe (*p).lf {
                atomic::fence(4);
                unsafe sync::raw_mutex_lock(&mut (*p).send_wait.get_mut().lock);
                (unsafe (*p).send_wait.get()).cv.notify_all();
                unsafe sync::raw_mutex_unlock(&mut (*p).send_wait.get_mut().lock);
            } else {
                let inner = self.get();
                let _g = inner.state.lock();
                inner.send_wait.get().cv.notify_all();
            }
        }
        unsafe release(p);
    }
}

// A channel endpoint is selectable: `select` waits on it through this and nothing else. Lock-free bounded
// channels pair `not_full` with `send_lock` and `not_empty` with `recv_lock`; unbounded/ZST channels share
// `state`.
extend<T> Sender<T> as sync::Selectable {
    /// The channel's send-wait lock (`send_lock` for lock-free bounded, `state` otherwise).
    pub unsafe fn select_lock(self: &Sender<T>) *mut sync::RawMutex {
        if self.get().lf {
            return &mut unsafe (*self.inner).send_wait.get_mut().lock;
        }
        return unsafe self.get().state.raw_handle();
    }
    /// The queue a blocked `send` waits on.
    pub unsafe fn select_queue(self: &Sender<T>) *const sync::Condvar {
        return &self.get().send_wait.get().cv;
    }
    /// Would `try_send` do something other than wait? A closed or receiver-less channel counts as ready:
    /// `try_send` hands the value straight back rather than blocking.
    pub unsafe fn select_ready(self: &Sender<T>) bool {
        // Store-load barrier after `select` acquired `select_lock` pairs with lock-free `lf_wake_send`.
        select_ready_fence();
        if unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0 || unsafe atomic::load_i64(
            &mut (*self.inner).a_receivers,
            1,
        ) == 0 {
            return true;
        }
        let inner = self.get();
        if inner.lf {
            let slots = inner.lf_slots;
            let cap = inner.lf_cap;
            let mask = inner.lf_mask;
            let pow2 = inner.lf_pow2;
            let sh = inner.lf_sh;
            let inv_sh = inner.lf_inv_sh;
            let mut pos = unsafe atomic::load_usize((*self.inner).lf_tail.as_mut_ptr(), 0);
            loop {
                let idx = if pow2 {
                    lf_pow2_idx(pos, mask, sh, inv_sh)
                } else {
                    pos % cap
                };
                let sl = unsafe (slots + idx);
                let seq = unsafe atomic::load_usize(&mut unsafe (*sl).seq, 1);
                let dif = seq as isize - (pos << 1) as isize;
                if dif == 0 {
                    return true;
                }
                if dif < 0 {
                    return false;
                }
                pos = unsafe atomic::load_usize((*self.inner).lf_tail.as_mut_ptr(), 0);
            }
        }
        let s = unsafe inner.state.locked_ref();
        return s.count < s.cap || s.unbounded;
    }
}

extend<T> Receiver<T> as sync::Selectable {
    /// The channel's recv-wait lock (`recv_lock` for lock-free bounded, `state` otherwise).
    pub unsafe fn select_lock(self: &Receiver<T>) *mut sync::RawMutex {
        if self.get().lf {
            return &mut unsafe (*self.inner).recv_wait.get_mut().lock;
        }
        return unsafe self.get().state.raw_handle();
    }
    /// The queue a blocked `recv` waits on.
    pub unsafe fn select_queue(self: &Receiver<T>) *const sync::Condvar {
        return &self.get().recv_wait.get().cv;
    }
    /// Would `try_recv` do something other than wait? A drained channel with no senders left counts as
    /// ready: `recv` returns `None` at once rather than blocking.
    pub unsafe fn select_ready(self: &Receiver<T>) bool {
        // Store-load barrier after `select` acquired `select_lock` pairs with lock-free `lf_wake_recv`.
        select_ready_fence();
        if unsafe atomic::load_i32(&mut (*self.inner).a_closed, 1) != 0 || unsafe atomic::load_i64(
            &mut (*self.inner).a_senders,
            1,
        ) == 0 {
            return true;
        }
        let inner = self.get();
        if inner.lf {
            let slots = inner.lf_slots;
            let cap = inner.lf_cap;
            let mask = inner.lf_mask;
            let pow2 = inner.lf_pow2;
            let sh = inner.lf_sh;
            let inv_sh = inner.lf_inv_sh;
            let mut pos = unsafe atomic::load_usize((*self.inner).lf_head.as_mut_ptr(), 0);
            loop {
                let idx = if pow2 {
                    lf_pow2_idx(pos, mask, sh, inv_sh)
                } else {
                    pos % cap
                };
                let sl = unsafe (slots + idx);
                let seq = unsafe atomic::load_usize(&mut unsafe (*sl).seq, 1);
                let dif = seq as isize - (pos << 1 | 1) as isize;
                if dif == 0 {
                    return true;
                }
                if dif < 0 {
                    return false;
                }
                pos = unsafe atomic::load_usize((*self.inner).lf_head.as_mut_ptr(), 0);
            }
        }
        let s = unsafe inner.state.locked_ref();
        return s.count > 0;
    }
}
