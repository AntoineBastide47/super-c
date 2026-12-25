// Double-ended ring-buffer queues: growable [`Deque`] and fixed-capacity inline [`RingBuffer`].
// Both use power-of-two capacities so logical index `i` maps to slot `(head + i) & (capacity - 1)`.
// Push/pop at both ends are O(1) (amortized for `Deque`); middle insert/remove are O(min(i, len - i)).
// Reallocating `Deque` operations (`reserve`, `reserve_exact`, `shrink_to_fit`, or growth) move the
// single backing block and invalidate raw pointers into it; `RingBuffer` never allocates.

import std::spec::seq as *;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
}

const USIZE_BITS: usize = sizeof(usize) * 8;
const MIN_CAP: usize = 8;
const ZST_CAP: usize = 1 as usize << USIZE_BITS - 1;

/// Growable double-ended queue backed by a single power-of-two ring buffer from allocator `A`.
///
/// Zero-sized `T` never allocates. Growth doubles capacity (minimum 8 slots) and moves the backing
/// block, invalidating any raw pointers into the deque.
///
/// ```superc
/// # import std::collections::deque as *;
/// # fn main() i32 {
/// let mut q = Deque::<i32>::new();
/// q.push_back(2);
/// q.push_front(1);
/// q.push_back(3);
/// assert(q.pop_front() == Some(1));
/// assert(q.pop_back() == Some(3));
/// assert(*q.front().unwrap() == 2);
/// # return 0;
/// # }
/// ```
pub struct Deque<T, A: Allocator = Global>
    invariant self.len <= self.cap && block(self.ptr).len() >= self.cap as int && self.head < self.cap.max(1)
    invariant self.cap == 0 || sizeof(T) == 0 || block(self.ptr).len() == self.cap as int
    invariant self.cap <= Deque::<T, A>::max_cap() && (sizeof(T) != 0 || self.cap == ZST_CAP) && (self.cap == 0 || (self.cap & self.cap - 1) == 0)
    invariant self.cap == 0 || sizeof(T) == 0 || A::owns(self.ptr, Deque::<T, A>::bytes(self.cap), alignof(T))
{
    @owned
    ptr: *mut T,
    head: usize,
    len: usize,
    cap: usize,
    alloc: A,
}

// Safety: `Deque` exclusively owns its elements and backing allocation through `alloc`, so moving
// it across threads is sound when both `T` and `A` are `Send`.
unsafe extend<T: Send, A: Allocator + Send> Deque<T, A> as Send {}

// Safety: shared `&Deque<T, A>` only permits shared reads of `T` and `A` with no interior mutation.
unsafe extend<T: Sync, A: Allocator + Sync> Deque<T, A> as Sync {}

/// Fixed-capacity double-ended queue storing up to `N` inline elements without heap allocation.
///
/// `N` must be a power of two (enforced at compile time).
///
/// ```superc
/// # import std::collections::deque as *;
/// # fn main() i32 {
/// let mut rb = RingBuffer::<i32, 4>::new();
/// assert(rb.push_back(10).is_ok());
/// assert(rb.push_front(5).is_ok());
/// assert(rb.pop_front() == Some(5));
/// assert(rb.pop_back() == Some(10));
/// # return 0;
/// # }
/// ```
pub struct RingBuffer<T, const N: usize>
    invariant N.is_power_of_two() && self.head < N && self.len <= N
{
    data: [T; N],
    head: usize,
    len: usize,
}

/// Two contiguous read-only slices representing a possibly wrapped range of a [`Deque`] or [`RingBuffer`].
pub type RingSlices<'a, T> = (Slice<'a, T>, Slice<'a, T>);

/// Two contiguous mutable slices representing a possibly wrapped range of a [`Deque`] or [`RingBuffer`].
pub type RingSlicesMut<'a, T> = (SliceMut<'a, T>, SliceMut<'a, T>);

/// Double-ended borrowing iterator over a [`Deque`] or [`RingBuffer`], front to back.
pub struct RingIter<'a, T>
    invariant self.rem == 0 || self.idx <= self.mask && self.rem as int <= self.mask as int + 1
{
    data: *const T,
    mask: usize,
    idx: usize,
    rem: usize,
}

/// Double-ended mutably borrowing iterator over a [`Deque`], front to back.
pub struct RingIterMut<'a, T>
    invariant self.rem == 0 || self.idx <= self.mask && self.rem as int <= self.mask as int + 1
{
    data: *mut T,
    mask: usize,
    idx: usize,
    rem: usize,
}

/// Draining double-ended iterator moving all elements out of a [`Deque`].
///
/// Ownership: the source deque becomes empty immediately while retaining its allocated buffer;
/// freeing the drain drops any unyielded elements.
pub struct DequeDrain<'a, T>
    invariant self.rem == 0 || self.idx <= self.mask && self.rem as int <= self.mask as int + 1
{
    data: *mut T,
    mask: usize,
    idx: usize,
    rem: usize,
}

const fn next_pow2(n: usize, limit: usize) usize
    requires limit >= 1 && (limit & limit - 1) == 0 && n <= limit
    ensures |r| r >= n && r >= 1 && (r & r - 1) == 0 && r <= limit
{
    if n <= 1 {
        return 1;
    }
    return 1 as usize << USIZE_BITS - (n - 1).leading_zeros();
}

spec fn ring<T>(b: Seq<T>, h: usize, m: usize, n: usize) Seq<T>
    requires m < ZST_CAP && h <= m && n <= m + 1 && b.len() > m as int
    decreases n
{
    return if n == 0 {
        Seq::<T>::empty()
    } else {
        ring(b, h, m, n - 1).push(b[(h + (n - 1) & m) as int])
    };
}

lemma ring_equiv<T: Eq>(b: Seq<T>, h: usize, m: usize, c: Seq<T>, g: usize, l: usize, n: usize)
    requires m < ZST_CAP && h <= m && n <= m + 1 && b.len() > m as int
    requires l < ZST_CAP && g <= l && n <= l + 1 && c.len() > l as int
    requires forall k in 0..n { T::equiv(&b[(h + k & m) as int], &c[(g + k & l) as int]) }
    ensures seq_equiv(ring(b, h, m, n), ring(c, g, l, n))
{
    ring_len(b, h, m, n);
    ring_len(c, g, l, n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n && forall k in 0..i as int { T::equiv(&ring(b, h, m, n)[k], &ring(c, g, l, n)[k]) }
        decreases n - i
    {
        ring_index(b, h, m, n, i);
        ring_index(c, g, l, n, i);
        i += 1;
    }
}

lemma ring_succ<T>(b: Seq<T>, h: usize, m: usize, n: usize)
    requires m < ZST_CAP && h <= m && 1 <= n && n <= m + 1 && b.len() > m as int
    ensures ring(b, h, m, n) == ring(b, h, m, n - 1).push(b[(h + (n - 1) & m) as int])
{}

lemma ring_len<T>(b: Seq<T>, h: usize, m: usize, n: usize)
    requires m < ZST_CAP && h <= m && n <= m + 1 && b.len() > m as int
    ensures ring(b, h, m, n).len() == n as int
    decreases n
{
    if n > 0 {
        ring_len(b, h, m, n - 1);
    }
}

lemma ring_index<T>(b: Seq<T>, h: usize, m: usize, n: usize, k: usize)
    requires m < ZST_CAP && h <= m && n <= m + 1 && b.len() > m as int && k < n
    ensures ring(b, h, m, n)[k as int] == b[(h + k & m) as int]
    decreases n
{
    ring_len(b, h, m, n - 1);
    if k < n - 1 {
        ring_index(b, h, m, n - 1, k);
    }
}

lemma slots_differ(h: usize, i: usize, j: usize, m: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && h <= m && i <= m && j <= m && i != j
    ensures (h + i & m) != (h + j & m)
{}

lemma mask_add(a: usize, c: usize, m: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && a <= m + 1 && c <= m
    ensures ((a & m) + c & m) == (a + c & m)
{}

lemma ring_upd_out<T>(b: Seq<T>, h: usize, m: usize, n: usize, j: usize, x: T)
    requires m < ZST_CAP && (m & m + 1) == 0 && h <= m && n <= j && j <= m && b.len() > m as int
    ensures ring(b.update((h + j & m) as int, x), h, m, n) == ring(b, h, m, n)
    decreases n
{
    if n > 0 {
        ring_upd_out(b, h, m, n - 1, j, x);
        slots_differ(h, n - 1, j, m);
    }
}

lemma ring_take<T>(b: Seq<T>, h: usize, m: usize, n: usize, k: usize)
    requires m < ZST_CAP && h <= m && n <= m + 1 && b.len() > m as int && k <= n
    ensures ring(b, h, m, n).take(k as int) == ring(b, h, m, k)
    decreases n
{
    ring_len(b, h, m, n);
    if k < n {
        ring_len(b, h, m, n - 1);
        ring_take(b, h, m, n - 1, k);
    }
}

lemma empty_of<T>(s: Seq<T>)
    requires s.len() == 0
    ensures s == Seq::<T>::empty()
{}

lemma skip_push<T>(s: Seq<T>, x: T)
    requires s.len() >= 1
    ensures s.push(x).skip(1) == s.skip(1).push(x)
{}

lemma head_skip<T>(s: Seq<T>)
    requires s.len() >= 1
    ensures s == Seq::<T>::empty().push(s[0]).concat(s.skip(1))
{}

lemma ring_skip_one<T>(b: Seq<T>, h: usize, m: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && h <= m && b.len() > m as int
    ensures ring(b, h, m, 1).skip(1) == ring(b, h + 1 & m, m, 0)
{
    ring_len(b, h, m, 1);
    empty_of(ring(b, h, m, 1).skip(1));
    assert ring(b, h + 1 & m, m, 0) == Seq::<T>::empty() by {};
}

lemma ring_skip_step<T>(b: Seq<T>, h: usize, m: usize, n: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && h <= m && 2 <= n && n <= m + 1 && b.len() > m as int
    requires ring(b, h, m, n - 1).skip(1) == ring(b, h + 1 & m, m, n - 2)
    ensures ring(b, h, m, n).skip(1) == ring(b, h + 1 & m, m, n - 1)
{
    ring_len(b, h, m, n - 1);
    mask_add(h + 1, n - 2, m);
    assert (h + (n - 1) & m) <= m by {};
    ring_succ(b, h, m, n);
    ring_succ(b, h + 1 & m, m, n - 1);
    skip_push(ring(b, h, m, n - 1), b[(h + (n - 1) & m) as int]);
}

lemma ring_skip<T>(b: Seq<T>, h: usize, m: usize, n: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && h <= m && 1 <= n && n <= m + 1 && b.len() > m as int
    ensures ring(b, h, m, n).skip(1) == ring(b, h + 1 & m, m, n - 1)
    decreases n
{
    if n == 1 {
        ring_skip_one(b, h, m);
    } else {
        ring_skip(b, h, m, n - 1);
        ring_skip_step(b, h, m, n);
    }
}

lemma pow2_mask(n: usize)
    requires n.is_power_of_two()
    ensures n >= 1 && (n - 1 & n) == 0
{}

lemma mask_lt(x: usize, c: usize)
    requires c > 0 && (c & c - 1) == 0
    ensures (x & c - 1) < c
{}

lemma low_mask(x: usize, m: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && x <= m
    ensures (x & m) == x
{}

lemma ring_same<T>(b: Seq<T>, c: Seq<T>, h: usize, m1: usize, m2: usize, n: usize, k: usize)
    requires m1 < ZST_CAP && m2 < ZST_CAP && (m1 & m1 + 1) == 0 && (m2 & m2 + 1) == 0 && h <= m1 && h <= m2
    requires k <= m1 + 1 && k <= m2 + 1 && h <= k && n <= k - h && b.len() > m1 as int && c.len() > m2 as int
    requires b.take(k as int) == c.take(k as int)
    ensures ring(b, h, m1, n) == ring(c, h, m2, n)
    decreases n
{
    if n > 0 {
        ring_same(b, c, h, m1, m2, n - 1, k);
        ring_succ(b, h, m1, n);
        ring_succ(c, h, m2, n);
        low_mask(h + (n - 1), m1);
        low_mask(h + (n - 1), m2);
        take_at(b, k as int, (h + (n - 1)) as int);
        take_at(c, k as int, (h + (n - 1)) as int);
    }
}

lemma wrap_slot(x: usize, m: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && m + 1 <= x && x <= 2 * m + 1
    ensures (x & m) == x - (m + 1)
{}

lemma wrap_slot_end(nh: usize, k: usize, hl: usize, m: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && hl <= m + 1 && nh == m + 1 - hl && hl <= k && k - hl <= m
    ensures (nh + k & m) == k - hl
{}

lemma pow2_double(a: usize, c: usize)
    requires 0 < a && a < c && c <= ZST_CAP && (a & a - 1) == 0 && (c & c - 1) == 0
    ensures a <= c / 2
{}

lemma ring_prefix<T>(b: Seq<T>, c: Seq<T>, h: usize, m: usize, n: usize)
    requires m < ZST_CAP && (m & m + 1) == 0 && h <= m && n <= m + 1 && b.len() > m as int && c.len() > m as int
    requires b.take(m as int + 1) == c.take(m as int + 1)
    ensures ring(b, h, m, n) == ring(c, h, m, n)
    decreases n
{
    if n > 0 {
        ring_prefix(b, c, h, m, n - 1);
        ring_succ(b, h, m, n);
        ring_succ(c, h, m, n);
        assert (h + (n - 1) & m) <= m by {};
        take_at(b, m as int + 1, (h + (n - 1) & m) as int);
        take_at(c, m as int + 1, (h + (n - 1) & m) as int);
    }
}

lemma splice_parts<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    ensures a.concat(b).concat(c).take(a.len()) == a
    ensures a.concat(b).concat(c).subrange(a.len(), a.len() + b.len()) == b
{}

lemma ring_wrap_tail<T>(b: Seq<T>, c: Seq<T>, h: usize, m: usize, mm: usize, n: usize, t: usize)
    requires m < ZST_CAP && mm < ZST_CAP && (m & m + 1) == 0 && (mm & mm + 1) == 0 && h <= m && t <= m
    requires m + 1 + t <= mm + 1 && n <= m + 1 && h + n <= m + 1 + t && b.len() > m as int && c.len() > mm as int
    requires c.take(m as int + 1) == b.take(m as int + 1)
    requires c.subrange(m as int + 1, m as int + 1 + t as int) == b.take(t as int)
    ensures ring(c, h, mm, n) == ring(b, h, m, n)
    decreases n
{
    if h + n <= m + 1 {
        ring_same(c, b, h, mm, m, n, m + 1);
        return;
    }
    ring_wrap_tail(b, c, h, m, mm, n - 1, t);
    ring_succ(c, h, mm, n);
    ring_succ(b, h, m, n);
    low_mask(h + (n - 1), mm);
    wrap_slot(h + (n - 1), m);
    sub_at(c, m as int + 1, m as int + 1 + t as int, (h + (n - 1) - (m + 1)) as int);
    take_at(b, t as int, (h + (n - 1) - (m + 1)) as int);
}

lemma ring_wrap_head<T>(b: Seq<T>, c: Seq<T>, h: usize, nh: usize, m: usize, mm: usize, n: usize, t: usize)
    requires m < ZST_CAP && mm < ZST_CAP && (m & m + 1) == 0 && (mm & mm + 1) == 0 && h <= m && m <= mm
    requires t <= m && nh == mm + 1 - (m + 1 - h) && n <= m + 1 && n <= m + 1 - h + t && t <= nh && b.len() > m as int
    requires c.len() > mm as int
    requires c.subrange(nh as int, mm as int + 1) == b.subrange(h as int, m as int + 1)
    requires c.take(t as int) == b.take(t as int)
    ensures ring(c, nh, mm, n) == ring(b, h, m, n)
    decreases n
{
    if n == 0 {
        return;
    }
    ring_wrap_head(b, c, h, nh, m, mm, n - 1, t);
    ring_succ(c, nh, mm, n);
    ring_succ(b, h, m, n);
    let hl = m + 1 - h;
    if n - 1 < hl {
        low_mask(nh + (n - 1), mm);
        low_mask(h + (n - 1), m);
        sub_at(c, nh as int, mm as int + 1, (n - 1) as int);
        sub_at(b, h as int, m as int + 1, (n - 1) as int);
    } else {
        wrap_slot_end(nh, n - 1, hl, mm);
        wrap_slot(h + (n - 1), m);
        take_at(c, t as int, (n - 1 - hl) as int);
        take_at(b, t as int, (n - 1 - hl) as int);
    }
}

lemma ring_cons<T>(b: Seq<T>, h: usize, m: usize, n: usize, x: T)
    requires m < ZST_CAP && (m & m + 1) == 0 && h <= m && n <= m && b.len() > m as int
    ensures ring(b.update((h + m & m) as int, x), h + m & m, m, n + 1) == Seq::<T>::empty().push(x).concat(
        ring(b, h, m, n),
    )
{
    ghost let h1 = h + m & m;
    ghost let u = b.update(h1 as int, x);
    ring_len(u, h1, m, n + 1);
    ring_index(u, h1, m, n + 1, 0);
    ring_skip(u, h1, m, n + 1);
    assert (h1 + 1 & m) == h by {};
    ring_upd_out(b, h, m, n, m, x);
    head_skip(ring(u, h1, m, n + 1));
    assert ring(u, h1, m, n + 1).skip(1) == ring(b, h, m, n) by {};
    assert (h1 + 0 & m) == h1 by {};
    assert ring(u, h1, m, n + 1)[0] == x by {};
}

const fn range_end(r: &Range<usize>, len: usize) usize {
    if r.inclusive && r.end >= len {
        panic("Deque: range out of bounds");
    }
    let hi = if r.inclusive {
        r.end + 1
    } else {
        r.end
    };
    if r.start > hi || hi > len {
        panic("Deque: range out of bounds");
    }
    return hi;
}

const fn ring_parts<'a, T>(data: *const T, cap: usize, head: usize, lo: usize, hi: usize) (Slice<'a, T>, Slice<'a, T>) {
    let start = head + lo & cap.wrapping_sub(1);
    let first = (hi - lo).min(cap - start);
    return (unsafe Slice::<T> { ptr: data + start, len: first }, unsafe Slice::<T> { ptr: data, len: hi - lo - first });
}

const fn ring_parts_mut<'a, T>(data: *mut T, cap: usize, head: usize, lo: usize, hi: usize) (
    SliceMut<'a, T>,
    SliceMut<'a, T>
) {
    let start = head + lo & cap.wrapping_sub(1);
    let first = (hi - lo).min(cap - start);
    return (
        unsafe SliceMut::<T> { ptr: data + start, len: first },
        unsafe SliceMut::<T> { ptr: data, len: hi - lo - first }
    );
}

const fn rotate_raw<T>(p: *mut T, n: usize, k: usize) {
    reverse_raw(p, k);
    reverse_raw(unsafe (p + k), n - k);
    reverse_raw(p, n);
}

const fn reverse_raw<T>(p: *mut T, n: usize) {
    if n < 2 {
        return;
    }
    let mut i: usize = 0;
    let mut j = n - 1;
    while i < j {
        let t = unsafe p[i];
        unsafe p[i] = unsafe p[j];
        unsafe p[j] = t;
        i += 1;
        j -= 1;
    }
}

fn ring_fmt<T: Format>(it: RingIter<T>) String {
    let mut s = String::from_str("[");
    let mut first = true;
    for e in it {
        if !first {
            s.push_str(", ");
        }
        first = false;
        let es = e.fmt();
        s.push_string(&es);
    }
    s.push_str("]");
    return s;
}

extend<T, A: Allocator> Deque<T, A> {
    const fn max_cap() usize
        ensures |r| r >= 1 && r <= ZST_CAP && (r & r - 1) == 0
        ensures |r| sizeof(T) == 0 && r == ZST_CAP || sizeof(T) != 0 && r as int <= isize::MAX as int / sizeof(T) as int
    {
        if sizeof(T) == 0 {
            return ZST_CAP;
        }
        let m = isize::MAX as usize / sizeof(T);
        return 1 as usize << USIZE_BITS - 1 - m.leading_zeros();
    }

    const fn bytes(n: usize) usize
        requires n <= Deque::<T, A>::max_cap()
        ensures |r| r as int == n as int * sizeof(T) as int && r as int <= isize::MAX as int
    {
        return n * sizeof(T);
    }
}

extend<T, A: Allocator> Deque<T, A> {
    /// Logical sequence of elements from front (`0`) to back (`len - 1`) for verification specs.
    pub spec fn view(self: &Deque<T, A>) Seq<T> {
        return if self.cap == 0 {
            Seq::<T>::empty()
        } else {
            ring(block(self.ptr), self.head, self.cap - 1, self.len)
        };
    }

    /// Creates an empty deque backed by `alloc` without allocating.
    pub const fn new_in(alloc: A) Deque<T, A>
        ensures |r| r.view() == Seq::<T>::empty()
    {
        return Deque::<T, A>::with_capacity_in(alloc, 0);
    }

    /// Creates an empty deque backed by `alloc` with room for at least `cap` elements, rounded up to a power of two.
    ///
    /// Panics: if `cap` exceeds the maximum representable capacity for `T`.
    pub const fn with_capacity_in(mut alloc: A, cap: usize) Deque<T, A>
        panics if cap > Deque::<T, A>::max_cap()
        ensures |r| r.len() == 0 && (sizeof(T) == 0 || r.capacity() >= cap) && cap <= Deque::<T, A>::max_cap()
        ensures |r| r.view() == Seq::<T>::empty()
    {
        if cap > Deque::<T, A>::max_cap() {
            panic("Deque: capacity overflow");
        }
        if sizeof(T) == 0 {
            return Deque::<T, A> { ptr: dangling::<T>(), head: 0, len: 0, cap: ZST_CAP, alloc: alloc };
        }
        if cap == 0 {
            return Deque::<T, A> { ptr: dangling::<T>(), head: 0, len: 0, cap: 0, alloc: alloc };
        }
        let c = next_pow2(cap, Deque::<T, A>::max_cap());
        let p = (unsafe alloc.alloc(c * sizeof(T), alignof(T))) as *mut T;
        return Deque::<T, A> { ptr: p, head: 0, len: 0, cap: c, alloc: alloc };
    }

    /// Returns `true` when the deque contains no elements.
    pub const fn is_empty(self: &Deque<T, A>) bool
        ensures |r| r == (self.view().len() == 0)
    {
        return self.len() == 0;
    }

    /// Returns the number of elements the current buffer can hold without reallocating (`0` or a power of two).
    pub const fn capacity(self: &Deque<T, A>) usize
        ensures |r| r == self.cap
    {
        return self.cap;
    }

    lemma view_at(d: &Deque<T, A>, i: usize)
        requires i < d.len
        ensures d.view()[i as int] == block(d.ptr)[(d.head + i & d.cap - 1) as int]
    {
        ring_index(block(d.ptr), d.head, d.cap - 1, d.len, i);
    }

    const fn slot(self: &Deque<T, A>, i: usize) usize
        requires self.cap > 0 && i <= self.cap
        ensures |r| r < self.cap && r == (self.head + i & self.cap - 1)
    {
        return self.wrap(self.head + i);
    }

    const fn wrap(self: &Deque<T, A>, x: usize) usize
        requires self.cap > 0
        ensures |r| r < self.cap && r == (x & self.cap - 1)
    {
        return x & self.cap - 1;
    }

    /// Reserves space for at least `additional` more elements, growing to the next power of two (minimum 8).
    ///
    /// Panics: if the required capacity exceeds the maximum representable capacity for `T`.
    /// Complexity: O(len) if reallocation occurs, O(1) otherwise.
    pub fn reserve(self: &mut Deque<T, A>, additional: usize)
        panics if self.len as int + additional as int > Deque::<T, A>::max_cap() as int
        ensures self.len == old(self.len) && self.len as int + additional as int <= self.cap as int
        ensures self.view() == old(self.view())
    {
        if unlikely(additional > self.cap - self.len) {
            self.grow_for(additional);
        }
    }

    @noinline
    fn grow_for(self: &mut Deque<T, A>, additional: usize)
        requires additional > self.cap - self.len
        panics if self.len as int + additional as int > Deque::<T, A>::max_cap() as int
        ensures self.len == old(self.len) && self.len as int + additional as int <= self.cap as int
        ensures self.view() == old(self.view())
    {
        let max_cap = Deque::<T, A>::max_cap();
        if additional > max_cap - self.len {
            panic("Deque: capacity overflow");
        }
        let mut new_cap = next_pow2(self.len + additional, max_cap);
        if new_cap < MIN_CAP && MIN_CAP <= max_cap {
            new_cap = MIN_CAP;
        }
        self.grow_to(new_cap);
    }

    /// Reserves space for at least `additional` more elements using the smallest power-of-two capacity that fits.
    ///
    /// Panics: if the required capacity exceeds the maximum representable capacity for `T`.
    /// Complexity: O(len) if reallocation occurs, O(1) otherwise.
    pub fn reserve_exact(self: &mut Deque<T, A>, additional: usize)
        panics if additional > self.cap - self.len && self.len as int + additional as int > Deque::<T, A>::max_cap() as int
        ensures self.len == old(self.len) && self.len as int + additional as int <= self.cap as int
    {
        if additional <= self.cap - self.len {
            return;
        }
        if additional > Deque::<T, A>::max_cap() - self.len {
            panic("Deque: capacity overflow");
        }
        self.grow_to(next_pow2(self.len + additional, Deque::<T, A>::max_cap()));
    }

    fn grow_to(self: &mut Deque<T, A>, new_cap: usize)
        requires sizeof(T) != 0 && new_cap > self.cap && new_cap <= Deque::<T, A>::max_cap() && (new_cap & new_cap - 1) == 0
        ensures self.len == old(self.len) && self.cap == new_cap
        ensures self.view() == old(self.view())
    {
        let old_cap = self.cap;
        ghost let b0 = block(self.ptr);
        self.grow_block(new_cap);
        if old_cap == 0 {
            return;
        }
        if self.head + self.len <= old_cap {
            ring_same(b0, block(self.ptr), self.head, old_cap - 1, new_cap - 1, self.len, old_cap);
            return;
        }
        ring_prefix(b0, block(self.ptr), self.head, old_cap - 1, self.len);
        pow2_double(old_cap, new_cap);
        self.unwrap_grown(old_cap);
    }

    fn unwrap_grown(self: &mut Deque<T, A>, oc: usize)
        requires sizeof(T) != 0 && 0 < oc && oc <= self.cap / 2 && (oc & oc - 1) == 0 && self.len <= oc
        requires self.head < oc && self.head + self.len > oc
        ensures self.len == old(self.len) && self.cap == old(self.cap)
        ensures self.view() == ring(old(block(self.ptr)), old(self.head), oc - 1, self.len)
    {
        if self.len - (oc - self.head) < oc - self.head {
            self.move_tail(oc);
        } else {
            self.move_head(oc);
        }
    }

    fn move_tail(self: &mut Deque<T, A>, oc: usize)
        requires sizeof(T) != 0 && 0 < oc && oc <= self.cap / 2 && (oc & oc - 1) == 0 && self.len <= oc
        requires self.head < oc && self.head + self.len > oc
        ensures self.len == old(self.len) && self.cap == old(self.cap) && self.head == old(self.head)
        ensures self.view() == ring(old(block(self.ptr)), old(self.head), oc - 1, self.len)
    {
        ghost let b1 = block(self.ptr);
        let t = self.head + self.len - oc;
        assert t as int * sizeof(T) as int <= isize::MAX as int by {
            let _ = Deque::<T, A>::bytes(t);
        };
        unsafe memcpy(self.ptr + oc, self.ptr, t * sizeof(T));
        splice_parts(b1.subrange(0, oc as int), b1.subrange(0, t as int), b1.subrange(oc as int + t as int, b1.len()));
        ring_wrap_tail(b1, block(self.ptr), self.head, oc - 1, self.cap - 1, self.len, t);
    }

    fn move_head(self: &mut Deque<T, A>, oc: usize)
        requires sizeof(T) != 0 && 0 < oc && oc <= self.cap / 2 && (oc & oc - 1) == 0 && self.len <= oc
        requires self.head < oc && self.head + self.len > oc
        ensures self.len == old(self.len) && self.cap == old(self.cap)
        ensures self.view() == ring(old(block(self.ptr)), old(self.head), oc - 1, self.len)
    {
        ghost let b1 = block(self.ptr);
        let h = self.head;
        let hl = oc - h;
        let nh = self.cap - hl;
        assert hl as int * sizeof(T) as int <= isize::MAX as int by {
            let _ = Deque::<T, A>::bytes(hl);
        };
        unsafe memcpy(self.ptr + nh, self.ptr + h, hl * sizeof(T));
        splice_parts(
            b1.subrange(0, nh as int),
            b1.subrange(h as int, h as int + hl as int),
            b1.subrange(nh as int + hl as int, b1.len()),
        );
        let t = self.len - hl;
        take_take(block(self.ptr), nh as int, t as int);
        take_take(b1, nh as int, t as int);
        self.head = nh;
        ring_wrap_head(b1, block(self.ptr), h, nh, oc - 1, self.cap - 1, self.len, t);
    }

    /// Shrinks the backing buffer to the smallest power of two that holds all elements, freeing it if empty.
    ///
    /// Complexity: O(len) if reallocation occurs, O(1) otherwise.
    pub fn shrink_to_fit(self: &mut Deque<T, A>)
        ensures self.len == old(self.len) && self.len <= self.cap
    {
        if sizeof(T) == 0 || self.cap == 0 {
            return;
        }
        if self.len == 0 {
            unsafe self.alloc.dealloc(self.ptr, Deque::<T, A>::bytes(self.cap), alignof(T));
            self.ptr = dangling::<T>();
            self.cap = 0;
            self.head = 0;
            return;
        }
        let target = next_pow2(self.len, Deque::<T, A>::max_cap());
        if target >= self.cap {
            return;
        }
        if self.head + self.len > self.cap {
            let head_len = self.cap - self.head;
            unsafe memcpy(self.ptr + (target - head_len), self.ptr + self.head, Deque::<T, A>::bytes(head_len));
            self.head = target - head_len;
        } else if self.head + self.len > target {
            unsafe memmove(self.ptr, self.ptr + self.head, Deque::<T, A>::bytes(self.len));
            self.head = 0;
        }
        self.shrink_block(target);
    }

    fn shrink_block(self: &mut Deque<T, A>, new_cap: usize)
        requires sizeof(T) != 0 && self.cap > 0 && new_cap > 0 && new_cap <= Deque::<T, A>::max_cap() && self.head < new_cap && self.len <= new_cap
        requires (new_cap & new_cap - 1) == 0
        ensures self.head == old(self.head) && self.len == old(self.len) && self.cap == new_cap
    {
        let p = (unsafe self.alloc.realloc(
            self.ptr,
            Deque::<T, A>::bytes(self.cap),
            Deque::<T, A>::bytes(new_cap),
            alignof(T),
        )) as *mut T;
        self.ptr = p;
        self.cap = new_cap;
    }

    const fn grow_block(self: &mut Deque<T, A>, new_cap: usize)
        requires sizeof(T) != 0 && new_cap > self.cap && new_cap <= Deque::<T, A>::max_cap() && (new_cap & new_cap - 1) == 0
        ensures self.head == old(self.head) && self.len == old(self.len) && self.cap == new_cap
        ensures old(self.cap) > 0 ==> block(self.ptr).take(old(self.cap) as int) == old(block(self.ptr)).take(
            old(self.cap) as int,
        )
    {
        if self.cap == 0 {
            self.ptr = (unsafe self.alloc.alloc(Deque::<T, A>::bytes(new_cap), alignof(T))) as *mut T;
            self.cap = new_cap;
            return;
        }
        let p = (unsafe self.alloc.realloc(
            self.ptr,
            Deque::<T, A>::bytes(self.cap),
            Deque::<T, A>::bytes(new_cap),
            alignof(T),
        )) as *mut T;
        self.ptr = p;
        self.cap = new_cap;
    }

    /// Appends `value` to the back of the deque.
    ///
    /// Panics: if growing exceeds the maximum representable capacity for `T`.
    /// Complexity: amortized O(1).
    pub fn push_back(self: &mut Deque<T, A>, value: T)
        panics if self.len as int + 1 > Deque::<T, A>::max_cap() as int
        ensures self.view() == old(self.view()).push(value) && self.len == old(self.len) + 1
    {
        if unlikely(self.len() == self.cap) {
            self.grow_for(1);
        }
        let n = self.len;
        let s = self.slot(n);
        ghost let b = block(self.ptr);
        ring_upd_out(b, self.head, self.cap - 1, n, n, value);
        ring_succ(b.update(s as int, value), self.head, self.cap - 1, n + 1);
        unsafe self.ptr[s] = value;
        self.len = n + 1;
    }

    /// Prepends `value` to the front of the deque.
    ///
    /// Panics: if growing exceeds the maximum representable capacity for `T`.
    /// Complexity: amortized O(1).
    pub fn push_front(self: &mut Deque<T, A>, value: T)
        panics if self.len as int + 1 > Deque::<T, A>::max_cap() as int
        ensures self.view() == Seq::<T>::empty().push(value).concat(old(self.view())) && self.len == old(self.len) + 1
    {
        if unlikely(self.len() == self.cap) {
            self.grow_for(1);
        }
        let n = self.len;
        let h = self.head;
        ghost let b = block(self.ptr);
        ring_cons(b, h, self.cap - 1, n, value);
        assert (h.wrapping_sub(1) & self.cap - 1) == (h + (self.cap - 1) & self.cap - 1) by {};
        self.head = self.wrap(h.wrapping_sub(1));
        unsafe self.ptr[self.head] = value;
        self.len = n + 1;
    }

    /// Removes and returns the back element, or `None` if empty.
    ///
    /// Complexity: O(1).
    pub const fn pop_back(self: &mut Deque<T, A>) Option<T>
        ensures |r| old(self.view()).len() == 0 ==> r == Option::<T>::None && self.view() == old(self.view())
        ensures |r| old(self.view()).len() > 0 ==> r == Some(old(self.view())[old(self.view()).len() - 1])
        ensures old(self.view()).len() > 0 ==> self.view() == old(self.view()).take(old(self.view()).len() - 1)
    {
        if self.len == 0 {
            return None;
        }
        let n = self.len;
        ghost let b = block(self.ptr);
        ring_len(b, self.head, self.cap - 1, n);
        ring_index(b, self.head, self.cap - 1, n, n - 1);
        ring_take(b, self.head, self.cap - 1, n, n - 1);
        self.len = n - 1;
        return Some(unsafe self.ptr[self.slot(self.len)]);
    }

    /// Removes and returns the front element, or `None` if empty.
    ///
    /// Complexity: O(1).
    pub const fn pop_front(self: &mut Deque<T, A>) Option<T>
        ensures |r| old(self.view()).len() == 0 ==> r == Option::<T>::None && self.view() == old(self.view())
        ensures |r| old(self.view()).len() > 0 ==> r == Some(old(self.view())[0])
        ensures old(self.view()).len() > 0 ==> self.view() == old(self.view()).skip(1)
    {
        if self.len == 0 {
            return None;
        }
        let n = self.len;
        ghost let b = block(self.ptr);
        ring_len(b, self.head, self.cap - 1, n);
        ring_index(b, self.head, self.cap - 1, n, 0);
        ring_skip(b, self.head, self.cap - 1, n);
        assert (self.head + 0 & self.cap - 1) == self.head by {};
        let v = unsafe self.ptr[self.head];
        self.head = self.wrap(self.head + 1);
        self.len = n - 1;
        return Some(v);
    }

    /// Returns a reference to the front element, or `None` if empty.
    pub const fn front(self: &Deque<T, A>) Option<&T> {
        return self.get(0);
    }

    /// Returns a reference to the back element, or `None` if empty.
    pub const fn back(self: &Deque<T, A>) Option<&T> {
        if self.len == 0 {
            return None;
        }
        return Some(&unsafe self.ptr[self.slot(self.len - 1)]);
    }

    /// Returns a mutable reference to the front element, or `None` if empty.
    pub const fn front_mut(self: &mut Deque<T, A>) Option<&mut T> {
        return self.get_mut(0);
    }

    /// Returns a mutable reference to the back element, or `None` if empty.
    pub const fn back_mut(self: &mut Deque<T, A>) Option<&mut T> {
        if self.len == 0 {
            return None;
        }
        return Some(&mut unsafe self.ptr[self.slot(self.len - 1)]);
    }

    /// Returns a reference to the element at logical index `i`, or `None` if `i >= len`.
    pub const fn get(self: &Deque<T, A>, i: usize) Option<&T> {
        if i >= self.len {
            return None;
        }
        return Some(&unsafe self.ptr[self.slot(i)]);
    }

    /// Returns a mutable reference to the element at logical index `i`, or `None` if `i >= len`.
    pub const fn get_mut(self: &mut Deque<T, A>, i: usize) Option<&mut T> {
        if i >= self.len {
            return None;
        }
        return Some(&mut unsafe self.ptr[self.slot(i)]);
    }

    /// Returns a reference to the element at logical index `i`.
    ///
    /// Panics: if `i >= len`.
    pub const fn at(self: &Deque<T, A>, i: usize) &T {
        if i >= self.len {
            panic("Deque::at: index out of bounds");
        }
        return &unsafe self.ptr[self.slot(i)];
    }

    /// Swaps the elements at logical indices `i` and `j`.
    ///
    /// Panics: if `i >= len` or `j >= len`.
    pub const fn swap(self: &mut Deque<T, A>, i: usize, j: usize) {
        if i >= self.len || j >= self.len {
            panic("Deque::swap: index out of bounds");
        }
        let a = self.slot(i);
        let b = self.slot(j);
        let t = unsafe self.ptr[a];
        unsafe self.ptr[a] = unsafe self.ptr[b];
        unsafe self.ptr[b] = t;
    }

    const fn copy_ring(self: &mut Deque<T, A>, src: usize, dst: usize, n: usize)
        requires n == 0 || self.cap > 0 && src < self.cap && dst < self.cap && n <= self.cap
        ensures self.head == old(self.head) && self.len == old(self.len) && self.cap == old(self.cap)
    {
        if sizeof(T) == 0 || n == 0 || src == dst {
            return;
        }
        let cap = self.cap;
        let mask = cap - 1;
        let mut left = n;
        if (dst.wrapping_sub(src) & mask) >= n {
            let mut s = src;
            let mut t = dst;
            while left > 0
                invariant s < cap && t < cap && cap <= Deque::<T, A>::max_cap()
            {
                let c = left.min(cap - s.max(t));
                unsafe memmove(self.ptr + t, self.ptr + s, Deque::<T, A>::bytes(c));
                s = s + c & mask;
                t = t + c & mask;
                left -= c;
            }
        } else {
            let mut s = self.wrap(src + n - 1) + 1;
            let mut t = self.wrap(dst + n - 1) + 1;
            while left > 0
                invariant 0 < s && s <= cap && 0 < t && t <= cap && cap <= Deque::<T, A>::max_cap()
            {
                let c = left.min(s).min(t);
                unsafe memmove(self.ptr + (t - c), self.ptr + (s - c), Deque::<T, A>::bytes(c));
                s = self.wrap((s - c).wrapping_sub(1)) + 1;
                t = self.wrap((t - c).wrapping_sub(1)) + 1;
                left -= c;
            }
        }
    }

    /// Inserts `value` at logical index `i`, shifting the shorter side by one slot.
    ///
    /// Panics: if `i > len`, or if growing exceeds the maximum representable capacity for `T`.
    /// Complexity: O(min(i, len - i)) amortized.
    pub fn insert(self: &mut Deque<T, A>, i: usize, value: T) {
        if i > self.len {
            panic("Deque::insert: index out of bounds");
        }
        if unlikely(self.len == self.cap) {
            self.grow_for(1);
        }
        if i < self.len - i {
            self.head = self.wrap(self.head.wrapping_sub(1));
            self.copy_ring(self.wrap(self.head + 1), self.head, i);
        } else {
            let at = self.slot(i);
            self.copy_ring(at, self.wrap(at + 1), self.len - i);
        }
        unsafe self.ptr[self.slot(i)] = value;
        self.len += 1;
    }

    /// Removes and returns the element at logical index `i`, shifting the shorter side to close the gap.
    ///
    /// Returns `None` if `i >= len`.
    /// Complexity: O(min(i, len - i)).
    pub const fn remove(self: &mut Deque<T, A>, i: usize) Option<T> {
        if i >= self.len {
            return None;
        }
        let at = self.slot(i);
        let v = unsafe self.ptr[at];
        let after = self.len - 1 - i;
        if i < after {
            self.copy_ring(self.head, self.wrap(self.head + 1), i);
            self.head = self.wrap(self.head + 1);
        } else {
            self.copy_ring(self.wrap(at + 1), at, after);
        }
        self.len -= 1;
        return Some(v);
    }

    /// Removes and returns the element at logical index `i` by moving the back element into its slot.
    ///
    /// Does not preserve order. Returns `None` if `i >= len`.
    /// Complexity: O(1).
    pub const fn swap_remove_back(self: &mut Deque<T, A>, i: usize) Option<T> {
        if i >= self.len {
            return None;
        }
        let at = self.slot(i);
        let v = unsafe self.ptr[at];
        self.len -= 1;
        if i != self.len {
            unsafe self.ptr[at] = unsafe self.ptr[self.slot(self.len)];
        }
        return Some(v);
    }

    /// Removes and returns the element at logical index `i` by moving the front element into its slot.
    ///
    /// Does not preserve order. Returns `None` if `i >= len`.
    /// Complexity: O(1).
    pub const fn swap_remove_front(self: &mut Deque<T, A>, i: usize) Option<T> {
        if i >= self.len {
            return None;
        }
        let at = self.slot(i);
        let v = unsafe self.ptr[at];
        if i != 0 {
            unsafe self.ptr[at] = unsafe self.ptr[self.head];
        }
        self.head = self.wrap(self.head + 1);
        self.len -= 1;
        return Some(v);
    }

    /// Shortens the deque to keep only the first `n` elements, freeing the rest without changing capacity.
    ///
    /// No-op if `n >= len`.
    pub const fn truncate(self: &mut Deque<T, A>, n: usize)
        ensures self.len == old(self.len).min(n) && self.cap == old(self.cap) && self.head == old(self.head)
        ensures n as int >= old(self.view()).len() ==> self.view() == old(self.view())
        ensures n as int < old(self.view()).len() ==> self.view() == old(self.view()).take(n as int)
    {
        let len = self.len();
        if n >= len {
            return;
        }
        ghost let b0 = block(self.ptr);
        ring_len(b0, self.head, self.cap - 1, len);
        ring_take(b0, self.head, self.cap - 1, len, n);
        self.len = n;
        let mut i = n;
        while i < len
            invariant self.invariant() && self.len == n && n <= i && i <= len && len <= self.cap
            invariant self.cap == old(self.cap) && self.head == old(self.head) && block(self.ptr).len() == b0.len()
            invariant ring(block(self.ptr), self.head, self.cap - 1, n) == ring(b0, self.head, self.cap - 1, n)
        {
            ghost let bi = block(self.ptr);
            let s = self.slot(i);
            unsafe self.ptr[s].free();
            ring_upd_out(bi, self.head, self.cap - 1, n, i, block(self.ptr)[s as int]);
            i += 1;
        }
    }

    /// Removes and frees all elements while retaining allocated capacity.
    pub const fn clear(self: &mut Deque<T, A>)
        ensures self.len == 0 && self.cap == old(self.cap)
        ensures self.view() == Seq::<T>::empty()
    {
        self.truncate(0);
        self.head = 0;
    }

    /// Retains only elements for which `pred` returns `true`, preserving order and freeing rejected elements.
    ///
    /// Complexity: O(len).
    pub fn retain<F: fn(&T) bool>(self: &mut Deque<T, A>, pred: F)
        ensures self.view().len() <= old(self.view()).len()
    {
        let n = self.len;
        if self.cap > 0 {
            ring_len(block(self.ptr), self.head, self.cap - 1, n);
        }
        self.len = 0;
        let mut w: usize = 0;
        for r in 0..n
            invariant self.invariant() && self.len == 0 && w <= r && w <= n && r <= n && n <= self.cap
        {
            let at = self.slot(r);
            if pred(&unsafe self.ptr[at]) {
                if w != r {
                    unsafe self.ptr[self.slot(w)] = unsafe self.ptr[at];
                }
                w += 1;
            } else {
                unsafe self.ptr[at].free();
            }
        }
        self.len = w;
        if self.cap > 0 {
            ring_len(block(self.ptr), self.head, self.cap - 1, w);
        }
    }

    /// Rotates elements left in place by `k` positions, moving the first `k` elements to the back.
    ///
    /// Panics: if `k > len`.
    /// Complexity: O(min(k, len - k)).
    pub const fn rotate_left(self: &mut Deque<T, A>, k: usize) {
        if k > self.len {
            panic("Deque::rotate_left: count out of bounds");
        }
        if k == 0 || k == self.len {
            return;
        }
        if k <= self.len - k {
            self.copy_ring(self.head, self.slot(self.len), k);
            self.head = self.slot(k);
        } else {
            self.rotate_back(self.len - k);
        }
    }

    /// Rotates elements right in place by `k` positions, moving the last `k` elements to the front.
    ///
    /// Panics: if `k > len`.
    /// Complexity: O(min(k, len - k)).
    pub const fn rotate_right(self: &mut Deque<T, A>, k: usize) {
        if k > self.len {
            panic("Deque::rotate_right: count out of bounds");
        }
        if k == 0 || k == self.len {
            return;
        }
        if k <= self.len - k {
            self.rotate_back(k);
        } else {
            self.copy_ring(self.head, self.slot(self.len), self.len - k);
            self.head = self.slot(self.len - k);
        }
    }

    const fn rotate_back(self: &mut Deque<T, A>, k: usize)
        requires 0 < k && k < self.len
    {
        self.head = self.wrap(self.head.wrapping_sub(k));
        self.copy_ring(self.slot(self.len), self.head, k);
    }

    /// Moves all elements from `other` to the back of `self`, leaving `other` empty with its buffer kept.
    ///
    /// Panics: if the combined length exceeds the maximum representable capacity for `T`.
    /// Complexity: O(other.len) amortized.
    pub fn append(self: &mut Deque<T, A>, other: &mut Deque<T, A>) {
        let n = other.len;
        if n == 0 {
            return;
        }
        self.reserve(n);
        let first = n.min(other.cap - other.head);
        self.copy_in(self.len, unsafe (other.ptr + other.head), first);
        self.copy_in(self.len + first, other.ptr, n - first);
        self.len += n;
        other.len = 0;
        other.head = 0;
    }

    const fn copy_in(self: &mut Deque<T, A>, at: usize, src: *const T, n: usize)
        requires n == 0 || self.cap > 0 && at <= self.cap && n <= self.cap
        ensures self.head == old(self.head) && self.len == old(self.len) && self.cap == old(self.cap)
    {
        if sizeof(T) == 0 || n == 0 {
            return;
        }
        let start = self.slot(at);
        let first = n.min(self.cap - start);
        unsafe memcpy(self.ptr + start, src, Deque::<T, A>::bytes(first));
        unsafe memcpy(self.ptr, src + first, Deque::<T, A>::bytes(n - first));
    }

    /// Returns the deque's contents as two contiguous slices in front-to-back order.
    ///
    /// The second slice is empty when the ring does not wrap.
    pub const fn as_slices(self: &Deque<T, A>) ([]T, []T) {
        return ring_parts(self.ptr, self.cap, self.head, 0, self.len);
    }

    /// Returns the deque's contents as two contiguous mutable slices in front-to-back order.
    pub const fn as_mut_slices(self: &mut Deque<T, A>) ([]mut T, []mut T) {
        return ring_parts_mut(self.ptr, self.cap, self.head, 0, self.len);
    }

    /// Rearranges elements in place into a single contiguous slice without reallocating and returns it.
    ///
    /// Complexity: O(len); O(1) with no moves when the ring does not wrap.
    pub const fn make_contiguous(self: &mut Deque<T, A>) []mut T {
        if self.head + self.len > self.cap {
            let p = self.ptr;
            let head_len = self.cap - self.head;
            let tail_len = self.len - head_len;
            let free = self.cap - self.len;
            if free >= head_len {
                unsafe memmove(p + head_len, p, Deque::<T, A>::bytes(tail_len));
                unsafe memcpy(p, p + self.head, Deque::<T, A>::bytes(head_len));
                self.head = 0;
            } else if free >= tail_len {
                unsafe memmove(p + tail_len, p + self.head, Deque::<T, A>::bytes(head_len));
                unsafe memcpy(p + self.len, p, Deque::<T, A>::bytes(tail_len));
                self.head = tail_len;
            } else if head_len > tail_len {
                unsafe memmove(p + free, p, Deque::<T, A>::bytes(tail_len));
                rotate_raw(unsafe (p + free), self.len, tail_len);
                self.head = free;
            } else {
                unsafe memmove(p + tail_len, p + self.head, Deque::<T, A>::bytes(head_len));
                rotate_raw(p, self.len, tail_len);
                self.head = 0;
            }
        }
        return unsafe SliceMut::<T> { ptr: self.ptr + self.head, len: self.len };
    }

    /// Returns a double-ended borrowing iterator from front to back.
    pub const fn iter(self: &Deque<T, A>) RingIter<T>
        ensures |r| r.rem == self.len
    {
        return RingIter::<T>::new(self.ptr, self.cap.wrapping_sub(1), self.head, self.len);
    }

    /// Returns a double-ended mutably borrowing iterator from front to back.
    pub const fn iter_mut(self: &mut Deque<T, A>) RingIterMut<T>
        ensures |r| r.rem == self.len
    {
        return RingIterMut::<T>::new(self.ptr, self.cap.wrapping_sub(1), self.head, self.len);
    }

    /// Empties the deque and returns a double-ended iterator yielding its elements by value.
    ///
    /// Ownership: the deque retains its buffer; freeing the returned [`DequeDrain`] drops unyielded elements.
    pub const fn drain(self: &mut Deque<T, A>) DequeDrain<T>
        ensures |r| self.len == 0 && self.head == 0 && r.rem == old(self.len)
    {
        let d = DequeDrain::<T>::new(self.ptr, self.cap.wrapping_sub(1), self.head, self.len);
        self.len = 0;
        self.head = 0;
        return d;
    }
}

extend<T, A: Allocator + Default> Deque<T, A> {
    /// Creates an empty deque using the default allocator without allocating.
    pub const fn new() Deque<T, A>
        ensures |r| r.view() == Seq::<T>::empty()
    {
        return Deque::<T, A>::with_capacity_in(A::default(), 0);
    }

    /// Creates an empty deque using the default allocator with room for at least `cap` elements.
    ///
    /// Panics: if `cap` exceeds the maximum representable capacity for `T`.
    pub const fn with_capacity(cap: usize) Deque<T, A>
        panics if cap > Deque::<T, A>::max_cap()
        ensures |r| r.view() == Seq::<T>::empty() && cap <= Deque::<T, A>::max_cap()
    {
        return Deque::<T, A>::with_capacity_in(A::default(), cap);
    }
}

extend<T: Eq, A: Allocator> Deque<T, A> {
    /// Returns `true` if any element equals `x`.
    ///
    /// Complexity: O(len).
    pub fn contains(self: &Deque<T, A>, x: &T) bool {
        for e in self.iter() {
            if e.eq(x) {
                return true;
            }
        }
        return false;
    }
}

extend<T: Ord, A: Allocator> Deque<T, A> {
    /// Binary-searches a deque sorted in non-decreasing order for `x`.
    ///
    /// Returns `Ok(i)` with an index of a matching element, or `Err(i)` with the insertion index
    /// preserving sorted order. Result is unspecified if the deque is not sorted.
    /// Complexity: O(log len).
    pub fn binary_search(self: &Deque<T, A>, x: &T) Result<usize, usize> {
        let mut lo: usize = 0;
        let mut hi = self.len;
        while lo < hi
            invariant hi <= self.len
        {
            let mid = lo + (hi - lo) / 2;
            let c = (&unsafe self.ptr[self.slot(mid)]).cmp(x);
            if c == 0 {
                return Ok(mid);
            }
            if c < 0 {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return Err(lo);
    }
}

extend<T, const N: usize> RingBuffer<T, N> {
    /// Creates an empty ring buffer; fails to compile if `N` is not a power of two.
    pub const fn new() RingBuffer<T, N> {
        static_assert(N.is_power_of_two(), "RingBuffer capacity N must be a power of two");
        return unsafe zeroed::<RingBuffer<T, N>>();
    }

    /// Returns `true` when the ring contains no elements.
    pub const fn is_empty(self: &RingBuffer<T, N>) bool {
        return self.len == 0;
    }

    /// Returns `true` when the ring holds `N` elements.
    pub const fn is_full(self: &RingBuffer<T, N>) bool {
        return self.len == N;
    }

    /// Returns the fixed inline capacity `N`.
    pub const fn capacity(self: &RingBuffer<T, N>) usize {
        return N;
    }

    const fn ptr(self: &RingBuffer<T, N>) *const T {
        return &unsafe self.data[0];
    }

    const fn ptr_mut(self: &mut RingBuffer<T, N>) *mut T
        ensures |r| r as *const T == (&self.data[0]) as *const T
        ensures self.head == old(self.head) && self.len == old(self.len)
    {
        return &mut unsafe self.data[0];
    }

    /// Appends `value` to the back; returns `Err(value)` without modifying the ring if full.
    pub const fn push_back(self: &mut RingBuffer<T, N>, value: T) Result<Unit, T> {
        if self.len == N {
            return Err(value);
        }
        let p = self.ptr_mut();
        unsafe p[self.head + self.len & N - 1] = value;
        self.len += 1;
        return Ok(Unit {});
    }

    /// Appends `value` to the back, evicting and returning the front element if the ring is full.
    pub const fn push_back_overwrite(self: &mut RingBuffer<T, N>, value: T) Option<T> {
        let p = self.ptr_mut();
        if self.len == N {
            let old = unsafe p[self.head];
            unsafe p[self.head] = value;
            self.head = self.head + 1 & N - 1;
            return Some(old);
        }
        unsafe p[self.head + self.len & N - 1] = value;
        self.len += 1;
        return None;
    }

    /// Prepends `value` to the front; returns `Err(value)` without modifying the ring if full.
    pub const fn push_front(self: &mut RingBuffer<T, N>, value: T) Result<Unit, T> {
        if self.len == N {
            return Err(value);
        }
        self.head = self.head.wrapping_sub(1) & N - 1;
        let p = self.ptr_mut();
        unsafe p[self.head] = value;
        self.len += 1;
        return Ok(Unit {});
    }

    /// Removes and returns the front element, or `None` if empty.
    pub const fn pop_front(self: &mut RingBuffer<T, N>) Option<T> {
        if self.len == 0 {
            return None;
        }
        let p = self.ptr_mut();
        let v = unsafe p[self.head];
        self.head = self.head + 1 & N - 1;
        self.len -= 1;
        return Some(v);
    }

    /// Removes and returns the back element, or `None` if empty.
    pub const fn pop_back(self: &mut RingBuffer<T, N>) Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let p = self.ptr_mut();
        return Some(unsafe p[self.head + self.len & N - 1]);
    }

    /// Returns a reference to the front element, or `None` if empty.
    pub const fn front(self: &RingBuffer<T, N>) Option<&T> {
        return self.get(0);
    }

    /// Returns a reference to the back element, or `None` if empty.
    pub const fn back(self: &RingBuffer<T, N>) Option<&T> {
        if self.len == 0 {
            return None;
        }
        return self.get(self.len - 1);
    }

    /// Returns a reference to the element at logical index `i`, or `None` if `i >= len`.
    pub const fn get(self: &RingBuffer<T, N>, i: usize) Option<&T> {
        if i >= self.len {
            return None;
        }
        return Some(&unsafe self.ptr()[self.head + i & N - 1]);
    }

    /// Removes and frees all live elements in the ring.
    pub const fn clear(self: &mut RingBuffer<T, N>) {
        let p = self.ptr_mut();
        for i in 0..self.len {
            unsafe p[self.head + i & N - 1].free();
        }
        self.len = 0;
        self.head = 0;
    }

    /// Returns a double-ended borrowing iterator from front to back.
    pub const fn iter(self: &RingBuffer<T, N>) RingIter<T>
        ensures |r| r.rem == self.len
    {
        return RingIter::<T>::new(self.ptr(), N - 1, self.head, self.len);
    }
}

extend<'a, T> RingIter<'a, T> {
    const fn new(data: *const T, mask: usize, idx: usize, rem: usize) RingIter<'a, T>
        requires rem == 0 || idx <= mask && rem as int <= mask as int + 1
        ensures |r| r.rem == rem && r.idx == idx && r.mask == mask
    {
        return RingIter::<'a, T> { data: data, mask: mask, idx: idx, rem: rem };
    }
}

extend<'a, T> RingIter<'a, T> as Iterator<&'a T> {
    /// Advances from the front and returns a reference to the next element, or `None` when exhausted.
    pub const fn next(self: &mut RingIter<'a, T>) Option<&'a T>
        ensures |r| old(self.rem) == 0 ==> r.is_none() && self.rem == 0
        ensures |r| old(self.rem) > 0 ==> r.is_some() && self.rem == old(self.rem) - 1
    {
        if self.rem == 0 {
            return None;
        }
        let r: &'a T = unsafe &*(self.data + self.idx);
        self.idx = self.idx.wrapping_add(1) & self.mask;
        self.rem -= 1;
        return Some(r);
    }

    /// Returns the exact remaining element count as `(rem, Some(rem))`.
    pub const fn size_hint(self: &RingIter<'a, T>) (usize, Option<usize>)
        ensures |r| r.0 == self.rem && r.1 == Option::<usize>::Some(self.rem)
    {
        return (self.rem, Option::<usize>::Some(self.rem));
    }
}

extend<'a, T> RingIter<'a, T> as DoubleEndedIterator<&'a T> {
    /// Advances from the back and returns a reference to the last unyielded element, or `None` when exhausted.
    pub const fn next_back(self: &mut RingIter<'a, T>) Option<&'a T>
        ensures |r| old(self.rem) == 0 ==> r.is_none() && self.rem == 0
        ensures |r| old(self.rem) > 0 ==> r.is_some() && self.rem == old(self.rem) - 1
    {
        if self.rem == 0 {
            return None;
        }
        self.rem -= 1;
        return Some(unsafe &*(self.data + (self.idx.wrapping_add(self.rem) & self.mask)));
    }
}

extend<'a, T> RingIterMut<'a, T> {
    const fn new(data: *mut T, mask: usize, idx: usize, rem: usize) RingIterMut<'a, T>
        requires rem == 0 || idx <= mask && rem as int <= mask as int + 1
        ensures |r| r.rem == rem && r.idx == idx && r.mask == mask
    {
        return RingIterMut::<'a, T> { data: data, mask: mask, idx: idx, rem: rem };
    }
}

extend<'a, T> RingIterMut<'a, T> as Iterator<&'a mut T> {
    /// Advances from the front and returns a mutable reference to the next element, or `None` when exhausted.
    pub const fn next(self: &mut RingIterMut<'a, T>) Option<&'a mut T>
        ensures |r| old(self.rem) == 0 ==> r.is_none() && self.rem == 0
        ensures |r| old(self.rem) > 0 ==> r.is_some() && self.rem == old(self.rem) - 1
    {
        if self.rem == 0 {
            return None;
        }
        let r: &'a mut T = unsafe &mut *(self.data + self.idx);
        self.idx = self.idx.wrapping_add(1) & self.mask;
        self.rem -= 1;
        return Some(r);
    }

    /// Returns the exact remaining element count as `(rem, Some(rem))`.
    pub const fn size_hint(self: &RingIterMut<'a, T>) (usize, Option<usize>)
        ensures |r| r.0 == self.rem && r.1 == Option::<usize>::Some(self.rem)
    {
        return (self.rem, Option::<usize>::Some(self.rem));
    }
}

extend<'a, T> RingIterMut<'a, T> as DoubleEndedIterator<&'a mut T> {
    /// Advances from the back and returns a mutable reference to the last unyielded element, or `None` when exhausted.
    pub const fn next_back(self: &mut RingIterMut<'a, T>) Option<&'a mut T>
        ensures |r| old(self.rem) == 0 ==> r.is_none() && self.rem == 0
        ensures |r| old(self.rem) > 0 ==> r.is_some() && self.rem == old(self.rem) - 1
    {
        if self.rem == 0 {
            return None;
        }
        self.rem -= 1;
        return Some(unsafe &mut *(self.data + (self.idx.wrapping_add(self.rem) & self.mask)));
    }
}

extend<'a, T> DequeDrain<'a, T> {
    const fn new(data: *mut T, mask: usize, idx: usize, rem: usize) DequeDrain<'a, T>
        requires rem == 0 || idx <= mask && rem as int <= mask as int + 1
        ensures |r| r.rem == rem && r.idx == idx && r.mask == mask
    {
        return DequeDrain::<'a, T> { data: data, mask: mask, idx: idx, rem: rem };
    }
}

extend<T> DequeDrain<T> as Iterator<T> {
    /// Moves and returns the next element from the front, or `None` when exhausted.
    pub const fn next(self: &mut DequeDrain<T>) Option<T>
        ensures |r| old(self.rem) == 0 ==> r.is_none() && self.rem == 0
        ensures |r| old(self.rem) > 0 ==> r.is_some() && self.rem == old(self.rem) - 1
    {
        if self.rem == 0 {
            return None;
        }
        let v = unsafe self.data[self.idx];
        self.idx = self.idx.wrapping_add(1) & self.mask;
        self.rem -= 1;
        return Some(v);
    }

    /// Returns the exact remaining element count as `(rem, Some(rem))`.
    pub const fn size_hint(self: &DequeDrain<T>) (usize, Option<usize>)
        ensures |r| r.0 == self.rem && r.1 == Option::<usize>::Some(self.rem)
    {
        return (self.rem, Option::<usize>::Some(self.rem));
    }
}

extend<T> DequeDrain<T> as DoubleEndedIterator<T> {
    /// Moves and returns the last unyielded element from the back, or `None` when exhausted.
    pub const fn next_back(self: &mut DequeDrain<T>) Option<T>
        ensures |r| old(self.rem) == 0 ==> r.is_none() && self.rem == 0
        ensures |r| old(self.rem) > 0 ==> r.is_some() && self.rem == old(self.rem) - 1
    {
        if self.rem == 0 {
            return None;
        }
        self.rem -= 1;
        return Some(unsafe self.data[self.idx.wrapping_add(self.rem) & self.mask]);
    }
}

extend<T> DequeDrain<T> as Free {
    /// Frees all remaining unyielded elements in the drained range.
    pub fn free(self: &mut DequeDrain<T>)
        ensures self.rem == 0
    {
        while self.rem > 0
            invariant self.rem == 0 || self.idx <= self.mask && self.rem as int <= self.mask as int + 1
        {
            unsafe self.data[self.idx].free();
            self.idx = self.idx.wrapping_add(1) & self.mask;
            self.rem -= 1;
        }
    }
}

extend<T, A: Allocator> Deque<T, A> as Free {
    /// Frees all elements and deallocates the backing buffer.
    pub fn free(self: &mut Deque<T, A>) {
        self.clear();
        if sizeof(T) != 0 && self.cap > 0 {
            unsafe self.alloc.dealloc(self.ptr, Deque::<T, A>::bytes(self.cap), alignof(T));
        }
        self.ptr = dangling::<T>();
        self.cap = 0;
    }
}

extend<T, A: Allocator + Default> Deque<T, A> as Default {
    /// Creates an empty deque on the default allocator.
    pub const fn default() Deque<T, A> {
        return Deque::<T, A>::new();
    }
}

extend<T: Clone, A: Allocator + Default> Deque<T, A> as From<[]T> {
    /// Creates a deque by cloning all elements of `value` in order.
    pub fn from(value: []T) Deque<T, A> {
        let mut out = Deque::<T, A>::with_capacity(value.len);
        for i in 0..value.len {
            out.push_back(value.at(i).clone());
        }
        return out;
    }
}

extend<T: Clone, A: Allocator> Deque<T, A> as Clone {
    /// Deep-clones all elements in order into a new deque using the same allocator handle.
    pub fn clone(self: &Deque<T, A>) Deque<T, A> {
        let n = self.len();
        let mut out = Deque::<T, A>::with_capacity_in(self.alloc, n);
        for i in 0..n
            invariant out.invariant() && out.len == i && n <= Deque::<T, A>::max_cap()
            invariant out.view().len() == i as int && forall k in 0..out.view().len() {
                clone_keeps(&self.view()[k], &out.view()[k])
            }
        {
            Deque::<T, A>::view_at(self, i);
            let e = (unsafe self.ptr[self.slot(i)]).clone();
            out.push_back(e);
        }
        assert n as int == self.view().len() by {};
        assert out.view().len() == n as int by {};
        return out;
    }
}

extend<T: Eq, A: Allocator> Deque<T, A> as Eq {
    spec fn equiv(self: &Deque<T, A>, other: &Deque<T, A>) bool {
        return seq_equiv(self.view(), other.view());
    }

    /// Returns `true` when both deques have the same length and equal elements in logical order.
    pub fn eq(self: &Deque<T, A>, other: &Deque<T, A>) bool {
        if self.cap != 0 {
            ring_len(block(self.ptr), self.head, self.cap - 1, self.len);
        }
        if other.cap != 0 {
            ring_len(block(other.ptr), other.head, other.cap - 1, other.len);
        }
        if self.len != other.len {
            return false;
        }
        if self.len == 0 {
            return true;
        }
        let mut i: usize = 0;
        while i < self.len
            invariant i <= self.len && self.len == other.len
            invariant forall k in 0..i {
                T::equiv(
                    &block(self.ptr)[(self.head + k & self.cap - 1) as int],
                    &block(other.ptr)[(other.head + k & other.cap - 1) as int],
                )
            }
        {
            let x = self.head + i & self.cap - 1;
            let y = other.head + i & other.cap - 1;
            mask_lt(self.head + i, self.cap);
            mask_lt(other.head + i, other.cap);
            if unsafe self.ptr[x] != unsafe other.ptr[y] {
                ring_index(block(self.ptr), self.head, self.cap - 1, self.len, i);
                ring_index(block(other.ptr), other.head, other.cap - 1, other.len, i);
                assert !T::equiv(&self.view()[i as int], &other.view()[i as int]) by {};
                return false;
            }
            i += 1;
        }
        ring_equiv(block(self.ptr), self.head, self.cap - 1, block(other.ptr), other.head, other.cap - 1, self.len);
        return true;
    }

    lemma equiv_refl(a: &Deque<T, A>) {
        seq_equiv_refl(a.view());
    }

    lemma equiv_sym(a: &Deque<T, A>, b: &Deque<T, A>) {
        seq_equiv_sym(a.view(), b.view());
    }

    lemma equiv_trans(a: &Deque<T, A>, b: &Deque<T, A>, c: &Deque<T, A>) {
        seq_equiv_trans(a.view(), b.view(), c.view());
    }
}

extend<T: Hash, A: Allocator> Deque<T, A> as Hash {
    spec fn hash_chunks(self: &Deque<T, A>) Seq<Seq<u8>> {
        return chunks_of(chunk_u64(self.len as u64), self.view(), self.view().len());
    }

    lemma hash_equiv(a: &Deque<T, A>, b: &Deque<T, A>) {
        if a.cap != 0 {
            ring_len(block(a.ptr), a.head, a.cap - 1, a.len);
        }
        if b.cap != 0 {
            ring_len(block(b.ptr), b.head, b.cap - 1, b.len);
        }
        chunks_of_equiv(chunk_u64(a.len as u64), a.view(), b.view(), a.view().len());
    }

    /// Hashes the length followed by each element in front-to-back order.
    pub fn hash_into<H: Hasher>(self: &Deque<T, A>, h: &mut H) {
        if self.cap != 0 {
            ring_len(block(self.ptr), self.head, self.cap - 1, self.len);
        }
        ghost let h0 = &old(*h);
        after_one(h0, le_u64(self.len as u64));
        h.write_u64(self.len as u64);
        for i in 0..self.len
            invariant *h == after_all(h0, chunks_of(chunk_u64(self.len as u64), self.view(), i as int))
        {
            ring_index(block(self.ptr), self.head, self.cap - 1, self.len, i);
            ghost let m = &*h;
            let x = self.slot(i);
            (unsafe self.ptr[x]).hash_into(h);
            after_all_concat(
                h0,
                m,
                chunks_of(chunk_u64(self.len as u64), self.view(), i as int),
                self.view()[i as int].hash_chunks(),
            );
        }
    }
}

extend<T: Format, A: Allocator> Deque<T, A> as Format {
    /// Formats elements in front-to-back order as `[front, ..., back]`.
    pub fn fmt(self: &Deque<T, A>) String {
        return ring_fmt(self.iter());
    }
}

extend<T, A: Allocator> Deque<T, A> as Len {
    /// Returns the number of elements in the deque.
    pub const fn len(self: &Deque<T, A>) usize
        ensures |r| r == self.len && r as int == self.view().len()
    {
        assert self.len as int == self.view().len() by {
            if self.cap > 0 {
                ring_len(block(self.ptr), self.head, self.cap - 1, self.len);
            }
        };
        return self.len;
    }
}

extend<T, A: Allocator> Deque<T, A> as Index<T, RingSlices<T>> {
    /// Returns a reference to the element at logical index `i`.
    ///
    /// Panics: if `i >= len`.
    pub const fn index(self: &Deque<T, A>, i: usize) &T {
        return self.at(i);
    }

    /// Returns logical range `r` as two contiguous slices.
    ///
    /// Panics: if `r` is out of bounds or inverted.
    pub fn index_range(self: &Deque<T, A>, r: Range<usize>) RingSlices<T> {
        let hi = range_end(&r, self.len);
        let (a, b) = ring_parts(self.ptr, self.cap, self.head, r.start, hi);
        return (a, b);
    }
}

extend<T, A: Allocator> Deque<T, A> as IndexMut<T, RingSlicesMut<T>> {
    /// Returns a mutable reference to the element at logical index `i`.
    ///
    /// Panics: if `i >= len`.
    pub const fn index_mut(self: &mut Deque<T, A>, i: usize) &mut T {
        if i >= self.len {
            panic("Deque::at: index out of bounds");
        }
        return &mut unsafe self.ptr[self.slot(i)];
    }

    /// Returns logical range `r` as two contiguous mutable slices.
    ///
    /// Panics: if `r` is out of bounds or inverted.
    pub fn index_range_mut(self: &mut Deque<T, A>, r: Range<usize>) RingSlicesMut<T> {
        let hi = range_end(&r, self.len);
        let (a, b) = ring_parts_mut(self.ptr, self.cap, self.head, r.start, hi);
        return (a, b);
    }
}

extend<T: Free, const N: usize> RingBuffer<T, N> as Free {
    /// Frees all live elements in the ring buffer.
    pub fn free(self: &mut RingBuffer<T, N>) {
        self.clear();
    }
}

extend<T, const N: usize> RingBuffer<T, N> as Default {
    /// Creates an empty ring buffer.
    pub const fn default() RingBuffer<T, N> {
        return RingBuffer::<T, N>::new();
    }
}

extend<T: Clone, const N: usize> RingBuffer<T, N> as From<[]T> {
    /// Creates a ring buffer by cloning all elements of `value` in order.
    ///
    /// Panics: if `value.len > N`.
    pub fn from(value: []T) RingBuffer<T, N> {
        if value.len > N {
            panic("RingBuffer::from: more than N elements");
        }
        let mut out = RingBuffer::<T, N>::new();
        let p = out.ptr_mut();
        for i in 0..value.len {
            unsafe p[i] = value.at(i).clone();
        }
        out.len = value.len;
        return out;
    }
}

extend<T: Clone, const N: usize> RingBuffer<T, N> as Clone {
    /// Deep-clones all live elements into a new ring buffer.
    pub fn clone(self: &RingBuffer<T, N>) RingBuffer<T, N> {
        let mut out = Uninit::<RingBuffer<T, N>> { none: 0 };
        let p = (&mut unsafe out.value.data[0]) as *mut T;
        pow2_mask(N);
        for i in 0..self.len
            invariant forall k in 0..i {
                clone_keeps(&self.data[self.head + k & N - 1], &unsafe out.value.data[self.head + k & N - 1])
            }
        {
            let s = self.head + i & N - 1;
            assert s < N by {};
            unsafe p[s] = (unsafe self.data[s]).clone();
        }
        out.value.head = self.head;
        out.value.len = self.len;
        return unsafe out.value;
    }
}

extend<T: Eq, const N: usize> RingBuffer<T, N> as Eq {
    spec fn equiv(self: &RingBuffer<T, N>, other: &RingBuffer<T, N>) bool {
        return self.len == other.len && forall k in 0..self.len {
            T::equiv(&self.data[self.head + k & N - 1], &other.data[other.head + k & N - 1])
        };
    }

    /// Returns `true` when both ring buffers have the same length and equal elements in logical order.
    pub fn eq(self: &RingBuffer<T, N>, other: &RingBuffer<T, N>) bool {
        if self.len != other.len {
            return false;
        }
        let mut i: usize = 0;
        while i < self.len
            invariant i <= self.len && self.len == other.len
            invariant forall k in 0..i {
                T::equiv(&self.data[self.head + k & N - 1], &other.data[other.head + k & N - 1])
            }
        {
            if self.data[self.head + i & N - 1] != other.data[other.head + i & N - 1] {
                return false;
            }
            i += 1;
        }
        return true;
    }

    lemma equiv_refl(a: &RingBuffer<T, N>) {
        let mut i: usize = 0;
        while i < a.len
            invariant i <= a.len && forall k in 0..i {
                T::equiv(&a.data[a.head + k & N - 1], &a.data[a.head + k & N - 1])
            }
            decreases a.len - i
        {
            T::equiv_refl(&a.data[a.head + i & N - 1]);
            i += 1;
        }
    }

    lemma equiv_sym(a: &RingBuffer<T, N>, b: &RingBuffer<T, N>) {
        let mut i: usize = 0;
        while i < a.len
            invariant i <= a.len && forall k in 0..i {
                T::equiv(&b.data[b.head + k & N - 1], &a.data[a.head + k & N - 1])
            }
            decreases a.len - i
        {
            T::equiv_sym(&a.data[a.head + i & N - 1], &b.data[b.head + i & N - 1]);
            i += 1;
        }
    }

    lemma equiv_trans(a: &RingBuffer<T, N>, b: &RingBuffer<T, N>, c: &RingBuffer<T, N>) {
        let mut i: usize = 0;
        while i < a.len
            invariant i <= a.len && forall k in 0..i {
                T::equiv(&a.data[a.head + k & N - 1], &c.data[c.head + k & N - 1])
            }
            decreases a.len - i
        {
            T::equiv_trans(&a.data[a.head + i & N - 1], &b.data[b.head + i & N - 1], &c.data[c.head + i & N - 1]);
            i += 1;
        }
    }
}

spec fn rb_chunks<T: Hash, const N: usize>(r: &RingBuffer<T, N>, n: usize) Seq<Seq<u8>>
    requires n <= r.len
    decreases n
{
    return if n == 0 {
        chunk_u64(r.len as u64)
    } else {
        rb_chunks(r, n - 1).concat(r.data[r.head + (n - 1) & N - 1].hash_chunks())
    };
}

lemma rb_chunks_equiv<T: Hash, const N: usize>(a: &RingBuffer<T, N>, b: &RingBuffer<T, N>, n: usize)
    requires n <= a.len && a.len == b.len
    requires forall k in 0..a.len { T::equiv(&a.data[a.head + k & N - 1], &b.data[b.head + k & N - 1]) }
    ensures rb_chunks(a, n) == rb_chunks(b, n)
    decreases n
{
    if n > 0 {
        rb_chunks_equiv(a, b, n - 1);
        T::hash_equiv(&a.data[a.head + (n - 1) & N - 1], &b.data[b.head + (n - 1) & N - 1]);
    }
}

extend<T: Hash, const N: usize> RingBuffer<T, N> as Hash {
    spec fn hash_chunks(self: &RingBuffer<T, N>) Seq<Seq<u8>> {
        return rb_chunks(self, self.len);
    }

    lemma hash_equiv(a: &RingBuffer<T, N>, b: &RingBuffer<T, N>) {
        rb_chunks_equiv(a, b, a.len);
    }

    /// Hashes the length followed by each element in front-to-back order.
    pub fn hash_into<H: Hasher>(self: &RingBuffer<T, N>, h: &mut H) {
        ghost let h0 = &old(*h);
        after_one(h0, le_u64(self.len as u64));
        h.write_u64(self.len as u64);
        for i in 0..self.len
            invariant *h == after_all(h0, rb_chunks(self, i))
        {
            ghost let m = &*h;
            self.data[self.head + i & N - 1].hash_into(h);
            after_all_concat(h0, m, rb_chunks(self, i), self.data[self.head + i & N - 1].hash_chunks());
        }
    }
}

extend<T: Format, const N: usize> RingBuffer<T, N> as Format {
    /// Formats elements in front-to-back order as `[front, ..., back]`.
    pub fn fmt(self: &RingBuffer<T, N>) String {
        return ring_fmt(self.iter());
    }
}

extend<T, const N: usize> RingBuffer<T, N> as Len {
    /// Returns the number of live elements in the ring buffer.
    pub const fn len(self: &RingBuffer<T, N>) usize {
        return self.len;
    }
}

extend<T, const N: usize> RingBuffer<T, N> as Index<T, RingSlices<T>> {
    /// Returns a reference to the element at logical index `i`.
    ///
    /// Panics: if `i >= len`.
    pub const fn index(self: &RingBuffer<T, N>, i: usize) &T {
        if i >= self.len {
            panic("RingBuffer[i]: index out of bounds");
        }
        return &unsafe self.ptr()[self.head + i & N - 1];
    }

    /// Returns logical range `r` as two contiguous slices.
    ///
    /// Panics: if `r` is out of bounds or inverted.
    pub fn index_range(self: &RingBuffer<T, N>, r: Range<usize>) RingSlices<T> {
        let hi = range_end(&r, self.len);
        let (a, b) = ring_parts(self.ptr(), N, self.head, r.start, hi);
        return (a, b);
    }
}

extend<T, const N: usize> RingBuffer<T, N> as IndexMut<T, RingSlicesMut<T>> {
    /// Returns a mutable reference to the element at logical index `i`.
    ///
    /// Panics: if `i >= len`.
    pub const fn index_mut(self: &mut RingBuffer<T, N>, i: usize) &mut T {
        if i >= self.len {
            panic("RingBuffer[i]: index out of bounds");
        }
        let p = self.ptr_mut();
        return &mut unsafe p[self.head + i & N - 1];
    }

    /// Returns logical range `r` as two contiguous mutable slices.
    ///
    /// Panics: if `r` is out of bounds or inverted.
    pub fn index_range_mut(self: &mut RingBuffer<T, N>, r: Range<usize>) RingSlicesMut<T> {
        let hi = range_end(&r, self.len);
        let (a, b) = ring_parts_mut(self.ptr_mut(), N, self.head, r.start, hi);
        return (a, b);
    }
}
