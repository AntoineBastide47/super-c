// Bit containers over 64-bit words: `BitSet<N>`, a fixed set of N bits stored inline (C++ `std::bitset`);
// `BitVec<A>`, a growable bit array whose words come from allocator A; and `BitField<LO, WIDTH>`, a
// zero-sized descriptor of a bit range inside an unsigned integer word (hardware registers, wire formats).
// Bit i lives in word i / 64 at bit i % 64. Invariant: the bits of the last word past the length are zero;
// every operation keeps it, so counts, comparisons and hashes read whole words.
//
// Complexity: bit access (`get`, `set`, `insert`, `remove`, `toggle`) and `pop` are O(1); `push` is
// amortized O(1) (geometric growth); whole-container operations (`count_ones`, `any`, `all`, `set_all`,
// `clear_all`, `toggle_all`, the set operations, the subset tests, shifts, `==`, `hash_into`, `clone`) are
// O(N / 64) word operations, branch-free so that the C compiler vectorizes them; `first_one`, `last_one`
// and `next_one` are O(words scanned); a full `ones()` iteration is O(words + set bits); `to_string` and
// `parse` are O(N). `resize` is O(added bits / 64 + 1); `truncate` and `clear` are O(1).
// Set operations by value are the operators: union `a | b`, intersection `a & b`, difference `a & ~b`,
// symmetric difference `a ^ b` (BitSet only); in place they are the `*_with` methods. `s[i]` reads bit i and
// `s[a..b]` packs at most 64 bits into a u64, bit a at bit 0.
// Invalidation: a BitSet is a value and never invalidates. A BitVec operation that grows (`push`, `reserve`,
// `resize`) may move the words: it invalidates every pointer taken from `words()` or `words_mut()`; the
// borrow rules already keep views and `Ones` iterators from living across a mutation.
// Allocation: BitSet never allocates. BitVec holds one block of `capacity() / 64` words from its allocator,
// frees it on drop, and `clone` allocates through a copy of the allocator handle.
// Thread safety: no internal synchronization. BitSet is `Send` and `Sync`; BitVec is when its allocator is.
// Shared reads may run concurrently; a mutation needs exclusive access, as the borrow rules require.

import std::spec::seq as *;

// The most words of a BitVec: its capacity in bits is a `usize` (and the bytes fit a block).
const BITVEC_WORDS_MAX: usize = usize::MAX / 64;

static_assert(BITVEC_WORDS_MAX <= isize::MAX as usize / sizeof(u64), "the words of a BitVec fit a block");

// The referents of `index`: a bit is not addressable, so `s[i]` borrows one of these.
const BOOLS: [bool; 2] = [false, true];

/// N bits stored inline in `(N + 63) / 64` words; a plain `Copy` value with no allocation. The default
/// value has every bit clear.
pub struct BitSet<const N: usize> {
    words: [u64; (N + 63) / 64], // bits past N in the last word stay zero
}

/// A growable array of bits in words from allocator A. The default value is empty and allocates nothing.
pub struct BitVec<A: Allocator = Global>
    invariant words_for(self.len) <= self.cap && block(self.words).len() == self.cap as int && self.cap <= BITVEC_WORDS_MAX
    invariant owns_array::<u64, A>(self.words, self.cap)
{
    @owned
    words: *mut u64, // owned block of `cap` words; null while cap == 0
    len: usize, // bits in use; the bits past len in word (len - 1) / 64 stay zero
    cap: usize, // words allocated
    alloc: A,
}

// A BitVec owns its words, so it may cross threads when its allocator may.
unsafe extend<A: Allocator + Send> BitVec<A> as Send {}

unsafe extend<A: Allocator + Sync> BitVec<A> as Sync {}

/// The indices of the set bits of a `BitSet` or `BitVec`, in increasing order from `next` and in
/// decreasing order from `next_back`. A clear word costs one test; a set bit costs one count-zeros.
pub struct Ones<'a>
    invariant self.front <= self.back && self.back <= usize::MAX / 64 && (self.front == self.back ==> self.back_bits == 0)
{
    words: *const u64,
    front: usize, // the word `front_bits` comes from
    back: usize, // the word `back_bits` comes from; equal to `front` once the two ends meet
    front_bits: u64, // set bits of word `front` not yet returned
    back_bits: u64, // set bits of word `back` not yet returned; zero once the ends meet
}

/// Why `BitSet::parse` rejected its text.
@derive(Eq, Format)
pub enum ParseBitsError {
    /// The byte at this offset is not '0' or '1'.
    InvalidDigit(usize),
    /// The text holds more than N digits.
    TooLong,
}

/// An unsigned integer type that holds a `BitField`: u8, u16, u32, u64 or usize. Only this module
/// implements it.
pub interface BitWord: Copy {
    /// The width of the type in bits.
    fn word_bits() u32;
    /// The value, zero-extended.
    fn word_to_u64(self: Self) u64;
    /// The low `word_bits()` bits of `v`.
    fn word_from_u64(v: u64) Self;
}

/// The bits LO .. LO + WIDTH of an unsigned word, as a zero-sized descriptor: `type Mode = BitField<4, 3>;`
/// then `Mode::get(reg)` and `Mode::set(reg, 5)`. WIDTH 0, a field past bit 63, and a word type narrower
/// than LO + WIDTH fail the build.
@derive(Copy)
pub struct BitField<const LO: u32, const WIDTH: u32> {}

// Word kernels shared by BitSet and BitVec. Every slice pair has one length. The loops do not branch on the
// data, and a `[]mut u64` parameter is `restrict` in C, so the C compiler vectorizes them.

const fn words_count(w: []u64) usize {
    let mut c: usize = 0;
    for i in 0..w.len {
        c += (unsafe w.ptr[i]).count_ones();
    }
    return c;
}

const fn words_any(w: []u64) bool {
    let mut acc: u64 = 0;
    for i in 0..w.len {
        acc = acc | unsafe w.ptr[i];
    }
    return acc != 0;
}

// Every bit set: each word but the last is all ones and the last equals `last`, the mask of its used bits.
const fn words_all(w: []u64, last: u64) bool {
    if w.len == 0 {
        return true;
    }
    let mut acc = u64::MAX;
    for i in 0..w.len - 1 {
        acc = acc & unsafe w.ptr[i];
    }
    return acc == u64::MAX && unsafe w.ptr[w.len - 1] == last;
}

const fn words_eq(a: []u64, b: []u64) bool
    requires a.len() == b.len()
    ensures |r| r == forall k in 0..a.len() { a[k] == b[k] }
{
    let mut acc: u64 = 0;
    for i in 0..a.len
        invariant acc == 0 == forall k in 0..i { a[k] == b[k] }
    {
        let x = unsafe a.ptr[i] ^ unsafe b.ptr[i];
        assert x == 0 == (a[i] == b[i]) by {};
        assert (acc | x) == 0 == (acc == 0 && x == 0) by {};
        acc = acc | x;
    }
    return acc == 0;
}

const fn words_is_subset(a: []u64, b: []u64) bool {
    let mut acc: u64 = 0;
    for i in 0..a.len {
        acc = acc | unsafe a.ptr[i] & ~unsafe b.ptr[i];
    }
    return acc == 0;
}

const fn words_is_disjoint(a: []u64, b: []u64) bool {
    let mut acc: u64 = 0;
    for i in 0..a.len {
        acc = acc | unsafe a.ptr[i] & unsafe b.ptr[i];
    }
    return acc == 0;
}

const fn words_or(d: []mut u64, s: []u64) {
    for i in 0..d.len {
        unsafe {
            d.ptr[i] = d.ptr[i] | s.ptr[i];
        }
    }
}

const fn words_and(d: []mut u64, s: []u64) {
    for i in 0..d.len {
        unsafe {
            d.ptr[i] = d.ptr[i] & s.ptr[i];
        }
    }
}

const fn words_and_not(d: []mut u64, s: []u64) {
    for i in 0..d.len {
        unsafe {
            d.ptr[i] = d.ptr[i] & ~s.ptr[i];
        }
    }
}

const fn words_xor(d: []mut u64, s: []u64) {
    for i in 0..d.len {
        unsafe {
            d.ptr[i] = d.ptr[i] ^ s.ptr[i];
        }
    }
}

const fn words_not(d: []mut u64) {
    for i in 0..d.len {
        unsafe {
            d.ptr[i] = ~d.ptr[i];
        }
    }
}

const fn words_fill(d: []mut u64, v: u64) {
    for i in 0..d.len {
        unsafe d.ptr[i] = v;
    }
}

// The mask of the used bits of the last word of `nbits` bits: all ones when nbits is a multiple of 64.
const fn last_mask(nbits: usize) u64 {
    return u64::MAX >> ((64 - nbits % 64) % 64) as u64;
}

// Clears the bits past `nbits` in the last word of `d`.
const fn words_trim(d: []mut u64, nbits: usize)
    panics if false
{
    if d.len > 0 {
        unsafe {
            d.ptr[d.len - 1] = d.ptr[d.len - 1] & last_mask(nbits);
        }
    }
}

// The largest value of a field of `width` bits at bit `lo`. Evaluated in a constant initializer, so a field
// that is empty or passes bit 63 fails the build.
const fn field_max(lo: u32, width: u32) u64 {
    if width == 0 || width > 64 || lo > 64 - width {
        panic("a BitField needs 1 to 64 bits that end at or below bit 64");
    }
    return u64::MAX >> (64 - width) as u64;
}

// The words that hold `nbits` bits, without the overflow of `(nbits + 63) / 64`.
const fn words_for(nbits: usize) usize
    ensures |r| r as int == (nbits as int + 63) / 64
    ensures |r| nbits as int <= r as int * 64
{
    return nbits / 64 + (nbits % 64 + 63) / 64;
}

// `d` = `s` moved toward higher indices by k bits, low words zero. The caller trims the last word.
const fn words_shl(d: []mut u64, s: []u64, k: usize) {
    let n = d.len;
    let ws = k / 64;
    if ws >= n {
        words_fill(d, 0);
        return;
    }
    let bs = (k % 64) as u64;
    if bs == 0 {
        for i in ws..n {
            unsafe {
                d.ptr[i] = s.ptr[i - ws];
            }
        }
    } else {
        unsafe {
            d.ptr[ws] = s.ptr[0] << bs;
        }
        for i in ws + 1..n {
            unsafe {
                d.ptr[i] = s.ptr[i - ws] << bs | s.ptr[i - ws - 1] >> 64 - bs;
            }
        }
    }
    for i in 0..ws {
        unsafe d.ptr[i] = 0;
    }
}

// `d` = `s` moved toward lower indices by k bits, high words zero.
const fn words_shr(d: []mut u64, s: []u64, k: usize) {
    let n = d.len;
    let ws = k / 64;
    if ws >= n {
        words_fill(d, 0);
        return;
    }
    let bs = (k % 64) as u64;
    let keep = n - ws;
    if bs == 0 {
        for i in 0..keep {
            unsafe {
                d.ptr[i] = s.ptr[i + ws];
            }
        }
    } else {
        for i in 0..keep - 1 {
            unsafe {
                d.ptr[i] = s.ptr[i + ws] >> bs | s.ptr[i + ws + 1] << 64 - bs;
            }
        }
        unsafe {
            d.ptr[keep - 1] = s.ptr[n - 1] >> bs;
        }
    }
    for i in keep..n {
        unsafe d.ptr[i] = 0;
    }
}

const fn words_get(w: []u64, i: usize) bool
    requires i / 64 < w.len()
    ensures |r| r == ((w[i / 64] >> (i % 64) as u64 & 1) != 0)
{
    return (unsafe w.ptr[i / 64] >> (i % 64) as u64 & 1) != 0;
}

const fn words_set(d: []mut u64, i: usize, value: bool)
    requires i / 64 < d.len()
    ensures d.view() == old(d.view()).update(
        (i / 64) as int,
        old(d[i / 64]) & ~(1u64 << (i % 64) as u64) | value as u64 << (i % 64) as u64,
    )
{
    let b = (i % 64) as u64;
    unsafe {
        d.ptr[i / 64] = d.ptr[i / 64] & ~(1u64 << b) | value as u64 << b;
    }
}

// Whether bit `i` of word sequence `ws` is 1.
pub spec fn bit_at(ws: Seq<u64>, i: usize) bool
    requires (i / 64) as int < ws.len()
{
    return (ws[(i / 64) as int] >> (i % 64) as u64 & 1) != 0;
}

// Setting bit `b` of a 64-bit word leaves every other bit `c` unchanged.
lemma word_set_other(w: u64, b: u64, c: u64, v: bool)
    requires b < 64 && c < 64 && b != c
    ensures ((w & ~(1u64 << b) | v as u64 << b) >> c & 1) == (w >> c & 1)
{}

// Setting bit `b` of a 64-bit word sets bit `b` to `v`.
lemma word_set_self(w: u64, b: u64, v: bool)
    requires b < 64
    ensures ((w & ~(1u64 << b) | v as u64 << b) >> b & 1) != 0 == v
{}

// Toggling bit `b` of a 64-bit word inverts bit `b` and leaves every other bit `c` unchanged.
lemma word_toggle_self(w: u64, b: u64)
    requires b < 64
    ensures ((w ^ 1u64 << b) >> b & 1) != 0 == !((w >> b & 1) != 0)
{}

lemma word_toggle_other(w: u64, b: u64, c: u64)
    requires b < 64 && c < 64 && b != c
    ensures ((w ^ 1u64 << b) >> c & 1) == (w >> c & 1)
{}

// Clearing bit `b` of a 64-bit word leaves every other bit `c` unchanged.
lemma word_clear_other(w: u64, b: u64, c: u64)
    requires b < 64 && c < 64 && b != c
    ensures ((w & ~(1u64 << b)) >> c & 1) == (w >> c & 1)
{}

// Pushing a bit at `n0` leaves any single earlier bit `j < n0` unchanged.
lemma words_push_bit(
    b0: Seq<u64>,
    b1: Seq<u64>,
    b2: Seq<u64>,
    c0: usize,
    n0: usize,
    j: usize,
    prev: u64,
    nw: u64,
    value: bool,
)
    requires (n0 as int + 64) / 64 <= BITVEC_WORDS_MAX as int && j < n0
    requires words_for(n0) <= c0 && c0 as int == b0.len()
    requires b1.len() >= words_for(n0 + 1) as int && b1.len() >= c0 as int && b1.take(c0 as int) == b0
    requires b2 == b1.update((n0 / 64) as int, nw)
    requires n0 % 64 != 0 ==> prev == b1[(n0 / 64) as int]
    requires nw == (prev & ~(1u64 << (n0 % 64) as u64) | value as u64 << (n0 % 64) as u64)
    ensures bit_at(b2.take(words_for(n0 + 1) as int), j) == bit_at(b0.take(words_for(n0) as int), j)
{
    let wv0 = b0.take(words_for(n0) as int);
    let wv1 = b2.take(words_for(n0 + 1) as int);
    let i = n0 / 64;
    let b = (n0 % 64) as u64;
    let wj = j / 64;
    assert wj as int < words_for(n0) as int && b1[wj as int] == b1.take(c0 as int)[wj as int] by {};
    assert wv0[wj as int] == b0[wj as int] && wv1[wj as int] == b2[wj as int] by {};
    if wj == i {
        assert b != 0 && prev == wv0[i as int] && wv1[wj as int] == nw by {};
        word_set_other(prev, b, (j % 64) as u64, value);
    } else {
        assert b2[wj as int] == b1[wj as int] && wv1[wj as int] == wv0[wj as int] by {};
    }
}

// Pushing a bit at `n0` sets `bit_at` at `n0` to `value` and preserves all bits below `n0`.
lemma words_push_frame(b0: Seq<u64>, b1: Seq<u64>, b2: Seq<u64>, c0: usize, n0: usize, prev: u64, nw: u64, value: bool)
    requires (n0 as int + 64) / 64 <= BITVEC_WORDS_MAX as int
    requires words_for(n0) <= c0 && c0 as int == b0.len()
    requires b1.len() >= words_for(n0 + 1) as int && b1.len() >= c0 as int && b1.take(c0 as int) == b0
    requires b2 == b1.update((n0 / 64) as int, nw)
    requires n0 % 64 != 0 ==> prev == b1[(n0 / 64) as int]
    requires nw == (prev & ~(1u64 << (n0 % 64) as u64) | value as u64 << (n0 % 64) as u64)
    ensures bit_at(b2.take(words_for(n0 + 1) as int), n0) == value
    ensures forall j in 0..n0 {
        bit_at(b2.take(words_for(n0 + 1) as int), j) == bit_at(b0.take(words_for(n0) as int), j)
    }
{
    let wv0 = b0.take(words_for(n0) as int);
    let wv1 = b2.take(words_for(n0 + 1) as int);
    assert bit_at(wv1, n0) == value by {
        assert wv1[(n0 / 64) as int] == nw by {};
        word_set_self(prev, (n0 % 64) as u64, value);
    };
    for j in 0..n0
        invariant forall k in 0..j { bit_at(wv1, k) == bit_at(wv0, k) }
    {
        words_push_bit(b0, b1, b2, c0, n0, j, prev, nw, value);
    }
}

const fn words_toggle(d: []mut u64, i: usize)
    requires i / 64 < d.len()
    ensures d.view() == old(d.view()).update((i / 64) as int, old(d[i / 64]) ^ 1u64 << (i % 64) as u64)
{
    unsafe {
        d.ptr[i / 64] = d.ptr[i / 64] ^ 1u64 << (i % 64) as u64;
    }
}

const fn words_next_one(w: []u64, from: usize) Option<usize> {
    let mut i = from / 64;
    if i >= w.len {
        return None;
    }
    let mut bits = unsafe w.ptr[i] & u64::MAX << (from % 64) as u64;
    while bits == 0 {
        i += 1;
        if i == w.len {
            return None;
        }
        bits = unsafe w.ptr[i];
    }
    return Some(i * 64 + bits.trailing_zeros());
}

const fn words_last_one(w: []u64) Option<usize> {
    let mut i = w.len;
    while i > 0 {
        i -= 1;
        let bits = unsafe w.ptr[i];
        if bits != 0 {
            return Some(i * 64 + 63 - bits.leading_zeros());
        }
    }
    return None;
}

// Bits r of a container of `nbits` bits, bit r.start at bit 0. Panics outside 0..nbits or above 64 bits.
const fn words_range(w: []u64, nbits: usize, r: Range<usize>) u64 {
    if r.inclusive && r.end >= nbits {
        panic("bits[a..b]: range out of bounds");
    }
    let hi = if r.inclusive {
        r.end + 1
    } else {
        r.end
    };
    if r.start > hi || hi > nbits || hi - r.start > 64 {
        panic("bits[a..b]: range out of bounds or wider than 64 bits");
    }
    let width = hi - r.start;
    if width == 0 {
        return 0;
    }
    let i = r.start / 64;
    let off = (r.start % 64) as u64;
    let mut v = unsafe w.ptr[i] >> off;
    if off != 0 && i + 1 < w.len {
        v = v | unsafe w.ptr[i + 1] << 64 - off;
    }
    return v & u64::MAX >> (64 - width) as u64;
}

// The chunks `words_hash_into` writes: the bit count, then words `0..n` of `w`.
spec fn words_chunks(w: Seq<u64>, nbits: usize, n: int) Seq<Seq<u8>>
    requires 0 <= n && n <= w.len()
    decreases n
{
    return if n == 0 {
        chunk_u64(nbits as u64)
    } else {
        words_chunks(w, nbits, n - 1).push(le_u64(w[n - 1]))
    };
}

// Word sequences equal below `n` write equal chunks there.
lemma words_chunks_eq(a: Seq<u64>, b: Seq<u64>, nbits: usize, n: int)
    requires 0 <= n && n <= a.len() && n <= b.len() && forall k in 0..n { a[k] == b[k] }
    ensures words_chunks(a, nbits, n) == words_chunks(b, nbits, n)
    decreases n
{
    if n > 0 {
        words_chunks_eq(a, b, nbits, n - 1);
    }
}

// The words below `nbits` of two equivalent bit vectors write equal chunks.
lemma bitvec_chunks_eq(wa: Seq<u64>, wb: Seq<u64>, nbits: usize)
    requires words_for(nbits) as int <= wa.len() && words_for(nbits) as int <= wb.len()
    requires forall k in 0..words_for(nbits) { wa[k as int] == wb[k as int] }
    ensures words_chunks(wa, nbits, words_for(nbits) as int) == words_chunks(wb, nbits, words_for(nbits) as int)
{
    let n = words_for(nbits) as int;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n && forall j in 0..k { wa[j] == wb[j] }
        decreases n - k
    {
        assert (k as usize) as int == k by {};
        assert wa[(k as usize) as int] == wb[(k as usize) as int] by {};
        assert wa[k] == wb[k] by {};
        k += 1;
    }
    words_chunks_eq(wa, wb, nbits, n);
}

fn words_hash_into<H: Hasher>(w: []u64, nbits: usize, h: &mut H)
    ensures *h == after_all(&old(*h), words_chunks(w.view(), nbits, w.len() as int))
{
    ghost let h0 = &old(*h);
    after_one(h0, le_u64(nbits as u64));
    h.write_u64(nbits as u64);
    for i in 0..w.len
        invariant *h == after_all(h0, words_chunks(w.view(), nbits, i as int))
    {
        after_push(h0, words_chunks(w.view(), nbits, i as int), le_u64(w.view()[i as int]));
        h.write_u64(unsafe w.ptr[i]);
    }
}

// `{i, j, ..}`: the set bits in increasing order.
fn words_fmt(w: []u64) String
    requires w.len <= usize::MAX / 64 + 1
    panics if true
{
    let mut s = String::from_str("{");
    let mut it = Ones::of(w);
    let mut first = true;
    while let Some(i) = it.next() {
        if !first {
            s.push_str(", ");
        }
        s.push_u64(i as u64);
        first = false;
    }
    s.push_str("}");
    return s;
}

extend<const N: usize> BitSet<N> {
    /// Every bit clear.
    pub const fn new() BitSet<N> {
        return unsafe zeroed::<BitSet<N>>();
    }

    /// Every bit set.
    pub fn full() BitSet<N> {
        let mut s = unsafe zeroed::<BitSet<N>>();
        s.set_all();
        return s;
    }

    /// The set whose bit i is bit i of `v`; `None` when `v` has a bit at or above N. Fails the build for
    /// N above 64.
    pub const fn from_u64(v: u64) Option<BitSet<N>>
        ensures |r| r.is_some() == (N >= 64 || v >> N as u64 == 0)
        ensures |r| switch r {
            Some(s) => s.to_u64() == v,
            None => true,
        }
    {
        static_assert(N <= 64, "BitSet::from_u64 needs N <= 64");
        if N < 64 && v >> N as u64 != 0 {
            return None;
        }
        let mut s = unsafe zeroed::<BitSet<N>>();
        if N > 0 {
            unsafe s.words[0] = v;
        }
        return Some(s);
    }

    /// The bits as an integer, bit i at bit i; never loses a bit. Fails the build for N above 64.
    pub const fn to_u64(self: &BitSet<N>) u64
        ensures |r| N == 0 && r == 0 || N > 0 && r == self.words[0]
    {
        static_assert(N <= 64, "BitSet::to_u64 needs N <= 64");
        if N == 0 {
            return 0;
        }
        return unsafe self.words[0];
    }

    /// Whether bit `i` of the set is 1: bit `i % 64` of word `i / 64`.
    pub spec fn has(self: &BitSet<N>, i: usize) bool
        requires i < N
    {
        return (self.words[i / 64] >> (i % 64) as u64 & 1) != 0;
    }

    /// Whether bit i is set. Panics when i >= N.
    pub const fn get(self: &BitSet<N>, i: usize) bool
        panics if i >= N
        ensures |r| r == self.has(i)
    {
        if i >= N {
            panic("BitSet: bit index out of range");
        }
        return words_get(self.words, i);
    }

    /// Writes `value` to bit i without a branch. Panics when i >= N.
    pub const fn set(self: &mut BitSet<N>, i: usize, value: bool)
        panics if i >= N
        ensures self.has(i) == value
        ensures forall j in 0..N { j == i || self.has(j) == old(*self).has(j) }
    {
        if i >= N {
            panic("BitSet: bit index out of range");
        }
        ghost let w0 = self.words[i / 64];
        words_set(self.words, i, value);
        assert forall j in 0..N { j == i || self.has(j) == old(*self).has(j) } by {
            for j in 0..N
                invariant forall k in 0..j { k == i || self.has(k) == old(*self).has(k) }
            {
                if j != i && j / 64 == i / 64 {
                    word_set_other(w0, (i % 64) as u64, (j % 64) as u64, value);
                }
            }
        };
    }

    /// Sets bit i. Panics when i >= N.
    pub const fn insert(self: &mut BitSet<N>, i: usize)
        panics if i >= N
        ensures self.has(i) == true
        ensures forall j in 0..N { j == i || self.has(j) == old(*self).has(j) }
    {
        self.set(i, true);
    }

    /// Clears bit i. Panics when i >= N.
    pub const fn remove(self: &mut BitSet<N>, i: usize)
        panics if i >= N
        ensures self.has(i) == false
        ensures forall j in 0..N { j == i || self.has(j) == old(*self).has(j) }
    {
        self.set(i, false);
    }

    /// Inverts bit i. Panics when i >= N.
    pub const fn toggle(self: &mut BitSet<N>, i: usize)
        panics if i >= N
        ensures self.has(i) == !old(*self).has(i)
        ensures forall j in 0..N { j == i || self.has(j) == old(*self).has(j) }
    {
        if i >= N {
            panic("BitSet: bit index out of range");
        }
        ghost let w0 = self.words[i / 64];
        words_toggle(self.words, i);
        word_toggle_self(w0, (i % 64) as u64);
        assert forall j in 0..N { j == i || self.has(j) == old(*self).has(j) } by {
            for j in 0..N
                invariant forall k in 0..j { k == i || self.has(k) == old(*self).has(k) }
            {
                if j != i && j / 64 == i / 64 {
                    word_toggle_other(w0, (i % 64) as u64, (j % 64) as u64);
                }
            }
        };
    }

    /// Sets every bit.
    pub const fn set_all(self: &mut BitSet<N>) {
        words_fill(self.words, u64::MAX);
        words_trim(self.words, N);
    }

    /// Clears every bit.
    pub const fn clear_all(self: &mut BitSet<N>) {
        words_fill(self.words, 0);
    }

    /// Inverts every bit (`~s` by value).
    pub const fn toggle_all(self: &mut BitSet<N>) {
        words_not(self.words);
        words_trim(self.words, N);
    }

    /// The number of set bits.
    pub const fn count_ones(self: &BitSet<N>) usize {
        return words_count(self.words);
    }

    /// Whether some bit is set.
    pub const fn any(self: &BitSet<N>) bool {
        return words_any(self.words);
    }

    /// Whether every bit is set; true for N = 0.
    pub const fn all(self: &BitSet<N>) bool {
        return words_all(self.words, last_mask(N));
    }

    /// The lowest set bit.
    pub const fn first_one(self: &BitSet<N>) Option<usize> {
        return words_next_one(self.words, 0);
    }

    /// The highest set bit.
    pub const fn last_one(self: &BitSet<N>) Option<usize> {
        return words_last_one(self.words);
    }

    /// The lowest set bit at or after `from`; `None` when there is none or `from >= N`.
    pub const fn next_one(self: &BitSet<N>, from: usize) Option<usize> {
        return words_next_one(self.words, from);
    }

    /// The set bits in increasing order (decreasing from `next_back`).
    pub const fn ones(self: &BitSet<N>) Ones {
        return Ones::of(self.words);
    }

    /// Adds the bits of `other` (`s |= other`).
    pub const fn union_with(self: &mut BitSet<N>, other: &BitSet<N>) {
        words_or(self.words, other.words);
    }

    /// Keeps the bits also in `other` (`s &= other`).
    pub const fn intersect_with(self: &mut BitSet<N>, other: &BitSet<N>) {
        words_and(self.words, other.words);
    }

    /// Clears the bits set in `other` (`s &= ~other`).
    pub const fn difference_with(self: &mut BitSet<N>, other: &BitSet<N>) {
        words_and_not(self.words, other.words);
    }

    /// Inverts the bits set in `other` (`s ^= other`).
    pub const fn symmetric_difference_with(self: &mut BitSet<N>, other: &BitSet<N>) {
        words_xor(self.words, other.words);
    }

    /// Whether every bit of `self` is set in `other`.
    pub const fn is_subset(self: &BitSet<N>, other: &BitSet<N>) bool {
        return words_is_subset(self.words, other.words);
    }

    /// Whether every bit of `other` is set in `self`.
    pub const fn is_superset(self: &BitSet<N>, other: &BitSet<N>) bool {
        return words_is_subset(other.words, self.words);
    }

    /// Whether no bit is set in both.
    pub const fn is_disjoint(self: &BitSet<N>, other: &BitSet<N>) bool {
        return words_is_disjoint(self.words, other.words);
    }

    /// N characters '0' and '1', bit N - 1 first (C++ `to_string`).
    pub fn to_string(self: &BitSet<N>) String {
        let mut s = String::with_capacity(N);
        for k in 0..N {
            s.push_byte(b'0' + words_get(self.words, N - 1 - k) as u8);
        }
        return s;
    }

    /// The set that `to_string` renders as `text`: at most N digits '0' or '1', the last one bit 0; the
    /// bits past the text's length are clear (C++ `bitset(string)`).
    pub fn parse(text: str) Result<BitSet<N>, ParseBitsError> {
        let n = text.len();
        if n > N {
            return Err(TooLong);
        }
        let mut s = unsafe zeroed::<BitSet<N>>();
        for k in 0..n {
            let c = text.byte_at(k);
            if c != b'0' && c != b'1' {
                return Err(InvalidDigit(k));
            }
            words_set(s.words, n - 1 - k, c == b'1');
        }
        return Ok(s);
    }
}

extend<A: Allocator> BitVec<A> {
    /// The used words of the bit vector (`words_for(len)` words).
    pub spec fn words_view(self: &BitVec<A>) Seq<u64> {
        return block(self.words).take(words_for(self.len) as int);
    }

    /// Whether bit `i` is 1: bit `i % 64` of word `i / 64`.
    pub spec fn has(self: &BitVec<A>, i: usize) bool
        requires i < self.len
    {
        return bit_at(self.words_view(), i);
    }

    /// Empty, with no allocation, through allocator `alloc`.
    pub const fn new_in(alloc: A) BitVec<A>
        ensures |r| r.len() == 0 && r.capacity() == 0
        panics if false
    {
        return BitVec::<A> { words: null, len: 0, cap: 0, alloc: alloc };
    }

    /// `n` bits of `value`, in one allocation through `alloc` (none when n is 0). Panics when the words
    /// of n bits overflow the address space.
    pub fn with_len_in(alloc: A, n: usize, value: bool) BitVec<A>
        panics if (n as int + 63) / 64 > BITVEC_WORDS_MAX as int
        ensures |r| r.len() == n
    {
        let mut v = BitVec::<A>::new_in(alloc);
        v.resize(n, value);
        return v;
    }

    /// Whether the length is 0.
    pub const fn is_empty(self: &BitVec<A>) bool
        ensures |r| r == (self.len == 0)
        panics if false
    {
        return self.len == 0;
    }

    /// The bits the allocation holds without growing: a multiple of 64.
    pub const fn capacity(self: &BitVec<A>) usize
        ensures |r| r as int == self.cap as int * 64 && r >= self.len
        panics if false
    {
        return self.cap * 64;
    }

    /// Room for `additional` more bits, growing the words geometrically. Panics on size overflow.
    pub fn reserve(self: &mut BitVec<A>, additional: usize)
        panics if (self.len as int + additional as int + 63) / 64 > BITVEC_WORDS_MAX as int
        ensures self.len == old(self.len) && (self.len as int + additional as int + 63) / 64 <= self.cap as int
        ensures self.cap >= old(self.cap) && block(self.words).take(old(self.cap) as int) == old(block(self.words))
    {
        if additional > BITVEC_WORDS_MAX * 64 - self.len {
            panic("BitVec: capacity overflow");
        }
        let need = words_for(self.len + additional);
        if need > self.cap {
            self.grow(need);
        }
    }

    // Grows to at least `need` words, doubling up to BITVEC_WORDS_MAX.
    @noinline
    fn grow(self: &mut BitVec<A>, need: usize)
        requires need > self.cap && need <= BITVEC_WORDS_MAX
        ensures self.len == old(self.len) && self.cap >= need
        ensures block(self.words).take(old(self.cap) as int) == old(block(self.words))
    {
        let cap = need.max((self.cap * 2).min(BITVEC_WORDS_MAX));
        let p = unsafe self.alloc.realloc(
            self.words,
            array_bytes::<u64>(self.cap),
            array_bytes::<u64>(cap),
            alignof(u64),
        );
        self.words = p as *mut u64;
        self.cap = cap;
    }

    /// The used words, bit i in word i / 64; the bits past `len()` in the last word are zero.
    pub const fn words(self: &BitVec<A>) []u64
        ensures |r| r.len() == words_for(self.len) && r.view() == block(self.words).take(words_for(self.len) as int)
    {
        return unsafe Slice::<u64> { ptr: self.words, len: words_for(self.len) };
    }

    /// The used words, writable. The caller keeps the bits past `len()` in the last word zero.
    pub const fn words_mut(self: &mut BitVec<A>) []mut u64
        ensures |r| r.len() == words_for(self.len)
        ensures self.len == old(self.len)
    {
        return unsafe SliceMut::<u64> { ptr: self.words, len: words_for(self.len) };
    }

    /// Appends `value`; amortized O(1).
    pub fn push(self: &mut BitVec<A>, value: bool)
        panics if (self.len as int + 64) / 64 > BITVEC_WORDS_MAX as int
        ensures self.len == old(self.len) + 1
        ensures self.has(old(self.len)) == value
        ensures forall j in 0..old(self.len) { self.has(j) == bit_at(old(self.words_view()), j) }
    {
        ghost let b0 = block(self.words);
        ghost let c0 = self.cap;
        ghost let n0 = self.len;
        self.reserve(1);
        ghost let b1 = block(self.words);
        let i = self.len / 64;
        let b = (self.len % 64) as u64;
        // A word becomes used at its bit 0, so its old contents do not count.
        let prev = if b == 0 {
            0u64
        } else {
            unsafe self.words[i]
        };
        let nw = prev & ~(1u64 << b) | value as u64 << b;
        unsafe self.words[i] = nw;
        self.len += 1;
        words_push_frame(b0, b1, block(self.words), c0, n0, prev, nw, value);
    }

    /// Removes and returns the last bit; `None` when empty.
    pub const fn pop(self: &mut BitVec<A>) Option<bool>
        panics if false
        ensures |r| old(self.len) == 0 ==> r.is_none() && self.len == 0
        ensures |r| old(self.len) > 0 ==> self.len == old(self.len) - 1 && r == Some(
            bit_at(old(self.words_view()), self.len),
        )
        ensures forall j in 0..self.len { self.has(j) == bit_at(old(self.words_view()), j) }
    {
        if self.len == 0 {
            return None;
        }
        ghost let wv0 = self.words_view();
        self.len -= 1;
        let n1 = self.len;
        let i = n1 / 64;
        let b = (n1 % 64) as u64;
        let w = unsafe self.words[i];
        unsafe self.words[i] = w & ~(1u64 << b);
        assert forall j in 0..n1 { self.has(j) == bit_at(wv0, j) } by {
            for j in 0..n1
                invariant forall k in 0..j { self.has(k) == bit_at(wv0, k) }
            {
                let wj = j / 64;
                assert self.words_view()[wj as int] == block(self.words)[wj as int] by {};
                if wj == i {
                    word_clear_other(w, b, (j % 64) as u64);
                } else {
                    assert block(self.words)[wj as int] == wv0[wj as int] by {};
                }
            }
        };
        return Some((w >> b & 1) != 0);
    }

    /// Whether bit i is set. Panics when i >= len.
    pub const fn get(self: &BitVec<A>, i: usize) bool
        panics if i >= self.len
        ensures |r| r == self.has(i)
    {
        if i >= self.len {
            panic("BitVec: bit index out of range");
        }
        return words_get(self.words(), i);
    }

    /// Writes `value` to bit i without a branch. Panics when i >= len.
    pub const fn set(self: &mut BitVec<A>, i: usize, value: bool)
        panics if i >= self.len
        ensures self.len == old(self.len)
        ensures self.has(i) == value
        ensures forall j in 0..self.len { j == i || self.has(j) == bit_at(old(self.words_view()), j) }
    {
        if i >= self.len {
            panic("BitVec: bit index out of range");
        }
        ghost let wv0 = self.words_view();
        let wi = i / 64;
        let b = (i % 64) as u64;
        let w0 = unsafe self.words[wi];
        unsafe self.words[wi] = w0 & ~(1u64 << b) | value as u64 << b;
        word_set_self(w0, b, value);
        assert forall j in 0..self.len { j == i || self.has(j) == bit_at(wv0, j) } by {
            for j in 0..self.len
                invariant forall k in 0..j { k == i || self.has(k) == bit_at(wv0, k) }
            {
                if j != i {
                    let wj = j / 64;
                    assert self.words_view()[wj as int] == block(self.words)[wj as int] by {};
                    if wj == wi {
                        word_set_other(w0, b, (j % 64) as u64, value);
                    } else {
                        assert block(self.words)[wj as int] == wv0[wj as int] by {};
                    }
                }
            }
        };
    }

    /// Inverts bit i. Panics when i >= len.
    pub const fn toggle(self: &mut BitVec<A>, i: usize)
        panics if i >= self.len
        ensures self.len == old(self.len)
        ensures self.has(i) == !bit_at(old(self.words_view()), i)
        ensures forall j in 0..self.len { j == i || self.has(j) == bit_at(old(self.words_view()), j) }
    {
        if i >= self.len {
            panic("BitVec: bit index out of range");
        }
        ghost let wv0 = self.words_view();
        let wi = i / 64;
        let b = (i % 64) as u64;
        let w0 = unsafe self.words[wi];
        unsafe self.words[wi] = w0 ^ 1u64 << b;
        word_toggle_self(w0, b);
        assert forall j in 0..self.len { j == i || self.has(j) == bit_at(wv0, j) } by {
            for j in 0..self.len
                invariant forall k in 0..j { k == i || self.has(k) == bit_at(wv0, k) }
            {
                if j != i {
                    let wj = j / 64;
                    assert self.words_view()[wj as int] == block(self.words)[wj as int] by {};
                    if wj == wi {
                        word_toggle_other(w0, b, (j % 64) as u64);
                    } else {
                        assert block(self.words)[wj as int] == wv0[wj as int] by {};
                    }
                }
            }
        };
    }

    /// Makes the length `n`: drops the bits past n, or appends bits of `value`. Panics on size overflow.
    pub fn resize(self: &mut BitVec<A>, n: usize, value: bool)
        panics if n > self.len && (n as int + 63) / 64 > BITVEC_WORDS_MAX as int
        ensures self.len == n
    {
        if n <= self.len {
            self.truncate(n);
            return;
        }
        self.reserve(n - self.len);
        let fill = 0u64.wrapping_sub(value as u64);
        let mut i = self.len / 64;
        let b = (self.len % 64) as u64;
        if b != 0 {
            unsafe {
                self.words[i] = self.words[i] | fill << b;
            }
            i += 1;
        }
        let used = words_for(n);
        let m = self.len;
        for k in i..used
            invariant self.invariant() && self.len == m && used <= self.cap
        {
            unsafe self.words[k] = fill;
        }
        self.len = n;
        if used > 0 {
            unsafe {
                self.words[used - 1] = self.words[used - 1] & last_mask(n);
            }
        }
    }

    /// Drops the bits past `n`; no effect when n >= len. Keeps the allocation.
    pub const fn truncate(self: &mut BitVec<A>, n: usize)
        ensures self.len == if n < old(self.len) {
            n
        } else {
            old(self.len)
        }
        ensures self.cap == old(self.cap)
        panics if false
    {
        if n < self.len {
            self.len = n;
            let used = words_for(n);
            if used > 0 {
                unsafe {
                    self.words[used - 1] = self.words[used - 1] & last_mask(n);
                }
            }
        }
    }

    /// Drops every bit. Keeps the allocation.
    pub const fn clear(self: &mut BitVec<A>)
        ensures self.len == 0 && self.cap == old(self.cap)
        panics if false
    {
        self.len = 0;
    }

    /// Sets every bit.
    pub const fn set_all(self: &mut BitVec<A>) {
        words_fill(self.words_mut(), u64::MAX);
        let n = self.len;
        words_trim(self.words_mut(), n);
    }

    /// Clears every bit.
    pub const fn clear_all(self: &mut BitVec<A>) {
        words_fill(self.words_mut(), 0);
    }

    /// Inverts every bit.
    pub const fn toggle_all(self: &mut BitVec<A>) {
        words_not(self.words_mut());
        let n = self.len;
        words_trim(self.words_mut(), n);
    }

    /// The number of set bits.
    pub const fn count_ones(self: &BitVec<A>) usize {
        return words_count(self.words());
    }

    /// Whether some bit is set.
    pub const fn any(self: &BitVec<A>) bool {
        return words_any(self.words());
    }

    /// Whether every bit is set; true when empty.
    pub const fn all(self: &BitVec<A>) bool {
        return words_all(self.words(), last_mask(self.len));
    }

    /// The lowest set bit.
    pub const fn first_one(self: &BitVec<A>) Option<usize> {
        return words_next_one(self.words(), 0);
    }

    /// The highest set bit.
    pub const fn last_one(self: &BitVec<A>) Option<usize> {
        return words_last_one(self.words());
    }

    /// The lowest set bit at or after `from`; `None` when there is none or `from >= len`.
    pub const fn next_one(self: &BitVec<A>, from: usize) Option<usize> {
        return words_next_one(self.words(), from);
    }

    /// The set bits in increasing order (decreasing from `next_back`).
    pub const fn ones(self: &BitVec<A>) Ones {
        return Ones::of(self.words());
    }

    // Panics unless both have one length: the set operations pair bits by index.
    const fn check_len(self: &BitVec<A>, other: &BitVec<A>) {
        if self.len != other.len {
            panic("BitVec: length mismatch");
        }
    }

    /// Adds the bits of `other`. Panics when the lengths differ.
    pub const fn union_with(self: &mut BitVec<A>, other: &BitVec<A>) {
        self.check_len(other);
        words_or(self.words_mut(), other.words());
    }

    /// Keeps the bits also in `other`. Panics when the lengths differ.
    pub const fn intersect_with(self: &mut BitVec<A>, other: &BitVec<A>) {
        self.check_len(other);
        words_and(self.words_mut(), other.words());
    }

    /// Clears the bits set in `other`. Panics when the lengths differ.
    pub const fn difference_with(self: &mut BitVec<A>, other: &BitVec<A>) {
        self.check_len(other);
        words_and_not(self.words_mut(), other.words());
    }

    /// Inverts the bits set in `other`. Panics when the lengths differ.
    pub const fn symmetric_difference_with(self: &mut BitVec<A>, other: &BitVec<A>) {
        self.check_len(other);
        words_xor(self.words_mut(), other.words());
    }

    /// Whether every bit of `self` is set in `other`. Panics when the lengths differ.
    pub const fn is_subset(self: &BitVec<A>, other: &BitVec<A>) bool {
        self.check_len(other);
        return words_is_subset(self.words(), other.words());
    }

    /// Whether every bit of `other` is set in `self`. Panics when the lengths differ.
    pub const fn is_superset(self: &BitVec<A>, other: &BitVec<A>) bool {
        self.check_len(other);
        return words_is_subset(other.words(), self.words());
    }

    /// Whether no bit is set in both. Panics when the lengths differ.
    pub const fn is_disjoint(self: &BitVec<A>, other: &BitVec<A>) bool {
        self.check_len(other);
        return words_is_disjoint(self.words(), other.words());
    }
}

extend<A: Allocator + Default> BitVec<A> {
    /// Empty, with no allocation, through the default allocator.
    pub const fn new() BitVec<A>
        ensures |r| r.len() == 0 && r.capacity() == 0
        panics if false
    {
        return BitVec::<A>::new_in(A::default());
    }

    /// `n` bits of `value` through the default allocator. Panics on size overflow.
    pub fn with_len(n: usize, value: bool) BitVec<A>
        panics if (n as int + 63) / 64 > BITVEC_WORDS_MAX as int
        ensures |r| r.len() == n
    {
        return BitVec::<A>::with_len_in(A::default(), n, value);
    }
}

extend<const LO: u32, const WIDTH: u32> BitField<LO, WIDTH> {
    const VALUE_MAX: u64 = field_max(LO, WIDTH);

    /// The field's bits in place: ones at LO .. LO + WIDTH.
    pub const MASK: u64 = BitField::<LO, WIDTH>::VALUE_MAX << LO as u64;

    /// The field of `word`, shifted down to bit 0.
    pub fn get<T: BitWord>(word: T) T {
        static_assert(LO + WIDTH <= T::word_bits(), "the BitField does not fit the word type");
        return T::word_from_u64(word.word_to_u64() >> LO as u64 & BitField::<LO, WIDTH>::VALUE_MAX);
    }

    /// `word` with the field replaced by `value`; the other bits are unchanged. Panics when `value` does
    /// not fit WIDTH bits.
    pub fn set<T: BitWord>(word: T, value: T) T {
        static_assert(LO + WIDTH <= T::word_bits(), "the BitField does not fit the word type");
        let v = value.word_to_u64();
        if v > BitField::<LO, WIDTH>::VALUE_MAX {
            panic("BitField::set: value wider than the field");
        }
        return T::word_from_u64(word.word_to_u64() & ~BitField::<LO, WIDTH>::MASK | v << LO as u64);
    }
}

extend Ones {
    const fn of<'a>(w: []'a u64) Ones<'a>
        requires w.len <= usize::MAX / 64 + 1
        ensures |r| r.front == 0 && (w.len == 0 ==> r.back == 0 && r.front_bits == 0 && r.back_bits == 0)
    {
        if w.len == 0 {
            return Ones { words: w.ptr, front: 0, back: 0, front_bits: 0, back_bits: 0 };
        }
        let back_bits = if w.len > 1 {
            unsafe w.ptr[w.len - 1]
        } else {
            0u64
        };
        return Ones { words: w.ptr, front: 0, back: w.len - 1, front_bits: unsafe w.ptr[0], back_bits: back_bits };
    }
}

extend Ones as Iterator<usize> {
    pub fn next(self: &mut Ones) Option<usize>
        ensures |r| self.front >= old(self.front) && self.back == old(self.back)
        ensures |r| r.is_none() ==> self.front == self.back && self.front_bits == 0 && self.back_bits == 0
    {
        // Each pass moves `front` one word toward `back`.
        while self.front_bits == 0
            invariant self.front <= self.back && self.back <= usize::MAX / 64 && self.front >= old(self.front) && self.back == old(self.back)
            invariant self.front == self.back ==> self.back_bits == 0
        {
            if self.front == self.back {
                return None;
            }
            self.front += 1;
            if self.front == self.back {
                self.front_bits = self.back_bits;
                self.back_bits = 0;
            } else {
                self.front_bits = unsafe self.words[self.front];
            }
        }
        let t = self.front_bits.trailing_zeros();
        assert t < 64 by {};
        self.front_bits = self.front_bits & self.front_bits - 1;
        return Some(self.front * 64 + t);
    }

    /// Exact for the words already loaded; each word between the ends adds up to 64 to the upper bound.
    pub fn size_hint(self: &Ones) (usize, Option<usize>)
        ensures |r| r.1.is_none() || r.0 <= r.1.unwrap()
    {
        let known = self.front_bits.count_ones() + self.back_bits.count_ones();
        let between = if self.back - self.front > 1 {
            self.back - self.front - 1
        } else {
            0
        };
        if between <= (usize::MAX - known) / 64 {
            return (known, Option::<usize>::Some(known + between * 64));
        }
        return (known, Option::<usize>::None);
    }
}

extend Ones as DoubleEndedIterator<usize> {
    pub fn next_back(self: &mut Ones) Option<usize>
        ensures |r| self.back <= old(self.back) && self.front == old(self.front)
        ensures |r| r.is_none() ==> self.front == self.back && self.front_bits == 0 && self.back_bits == 0
    {
        // Each pass moves `back` one word toward `front`; once they meet, `front_bits` holds the word.
        while self.front != self.back
            invariant self.front <= self.back && self.back <= old(self.back) && self.front == old(self.front) && self.back <= usize::MAX / 64
        {
            if self.back_bits != 0 {
                let lz = self.back_bits.leading_zeros();
                assert lz < 64 by {};
                let t = 63 - lz;
                self.back_bits = self.back_bits ^ 1u64 << t as u64;
                return Some(self.back * 64 + t);
            }
            self.back -= 1;
            if self.back == self.front {
                self.back_bits = 0;
            } else {
                self.back_bits = unsafe self.words[self.back];
            }
        }
        if self.front_bits == 0 {
            return None;
        }
        let lz = self.front_bits.leading_zeros();
        assert lz < 64 by {};
        let t = 63 - lz;
        self.front_bits = self.front_bits ^ 1u64 << t as u64;
        return Some(self.front * 64 + t);
    }
}

extend<const N: usize> BitSet<N> as BitAnd {
    type Output = BitSet<N>;
    /// Intersection.
    pub fn bit_and(self: &BitSet<N>, other: &BitSet<N>) BitSet<N> {
        let mut r = *self;
        words_and(r.words, other.words);
        return r;
    }
}

extend<const N: usize> BitSet<N> as BitOr {
    type Output = BitSet<N>;
    /// Union.
    pub fn bit_or(self: &BitSet<N>, other: &BitSet<N>) BitSet<N> {
        let mut r = *self;
        words_or(r.words, other.words);
        return r;
    }
}

extend<const N: usize> BitSet<N> as BitXor {
    type Output = BitSet<N>;
    /// Symmetric difference.
    pub fn bit_xor(self: &BitSet<N>, other: &BitSet<N>) BitSet<N> {
        let mut r = *self;
        words_xor(r.words, other.words);
        return r;
    }
}

extend<const N: usize> BitSet<N> as BitNot {
    type Output = BitSet<N>;
    /// Complement within the N bits.
    pub fn bit_not(self: &BitSet<N>) BitSet<N> {
        let mut r = *self;
        r.toggle_all();
        return r;
    }
}

extend<const N: usize> BitSet<N> as Shl {
    type Output = BitSet<N>;
    /// Bit i moves to i + k; bits that pass N - 1 are lost; k >= N gives the empty set.
    pub fn shl(self: &BitSet<N>, k: usize) BitSet<N> {
        let mut r = unsafe zeroed::<BitSet<N>>();
        words_shl(r.words, self.words, k);
        words_trim(r.words, N);
        return r;
    }
}

extend<const N: usize> BitSet<N> as Shr {
    type Output = BitSet<N>;
    /// Bit i moves to i - k; bits below k are lost; k >= N gives the empty set.
    pub fn shr(self: &BitSet<N>, k: usize) BitSet<N> {
        let mut r = unsafe zeroed::<BitSet<N>>();
        words_shr(r.words, self.words, k);
        return r;
    }
}

extend<const N: usize> BitSet<N> as Clone {
    pub fn clone(self: &BitSet<N>) BitSet<N> {
        return *self;
    }
}

// `==`: the same words.
extend<const N: usize> BitSet<N> as Eq {
    spec fn equiv(self: &BitSet<N>, other: &BitSet<N>) bool {
        return forall k in 0..words_for(N) { self.words[k] == other.words[k] };
    }

    pub fn eq(self: &BitSet<N>, other: &BitSet<N>) bool {
        return words_eq(self.words, other.words);
    }

    lemma equiv_refl(a: &BitSet<N>) {}

    lemma equiv_sym(a: &BitSet<N>, b: &BitSet<N>) {}

    lemma equiv_trans(a: &BitSet<N>, b: &BitSet<N>, c: &BitSet<N>) {}
}

extend<const N: usize> BitSet<N> as Hash {
    spec fn hash_chunks(self: &BitSet<N>) Seq<Seq<u8>> {
        let w: []u64 = self.words;
        return words_chunks(w.view(), N, w.len() as int);
    }

    lemma hash_equiv(a: &BitSet<N>, b: &BitSet<N>) {
        let wa: []u64 = a.words;
        let wb: []u64 = b.words;
        let n = wa.len() as int;
        let mut k: int = 0;
        while k < n
            invariant 0 <= k && k <= n && forall j in 0..k { wa.view()[j] == wb.view()[j] }
            decreases n - k
        {
            assert a.words[k as usize] == b.words[k as usize] by {};
            assert wa.view()[k] == wb.view()[k] by {};
            k += 1;
        }
        words_chunks_eq(wa.view(), wb.view(), N, n);
    }

    /// N as a u64, then each word as a u64: a BitVec with the same bits feeds the same stream.
    pub fn hash_into<H: Hasher>(self: &BitSet<N>, h: &mut H) {
        words_hash_into(self.words, N, h);
    }
}

extend<const N: usize> BitSet<N> as Format {
    /// The set bits in increasing order: `{1, 5, 9}`.
    pub fn fmt(self: &BitSet<N>) String {
        return words_fmt(self.words);
    }
}

extend<const N: usize> BitSet<N> as Default {
    pub fn default() BitSet<N> {
        return BitSet::<N>::new();
    }
}

extend<const N: usize> BitSet<N> as Len {
    /// Number of bits (`N`).
    pub const fn len(self: &BitSet<N>) usize {
        return N;
    }
}

// `s[i]` reads bit i (panics when i >= N); `s[a..b]` packs bits a .. b into an integer, bit a at bit 0
// (panics outside 0..N or above 64 bits).
extend<const N: usize> BitSet<N> as Index<bool, u64> {
    pub fn index(self: &BitSet<N>, i: usize) &bool {
        return unsafe &BOOLS[self.get(i) as usize];
    }

    pub fn index_range(self: &BitSet<N>, r: Range<usize>) u64 {
        return words_range(self.words, N, r);
    }
}

extend<A: Allocator> BitVec<A> as Free {
    pub fn free(self: &mut BitVec<A>) {
        if self.cap > 0 {
            unsafe self.alloc.dealloc(self.words, array_bytes::<u64>(self.cap), alignof(u64));
        }
        self.words = null;
        self.len = 0;
        self.cap = 0;
    }
}

extend<A: Allocator> BitVec<A> as Clone {
    /// A copy of the used words in one exact allocation through a copy of the allocator handle.
    pub fn clone(self: &BitVec<A>) BitVec<A> {
        let mut out = BitVec::<A>::new_in(self.alloc);
        let n = words_for(self.len);
        if n > 0 {
            out.grow(n);
            unsafe memcpy(out.words, self.words, n * sizeof(u64));
        }
        out.len = self.len;
        return out;
    }
}

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

// `==`: the same length and the same used words.
extend<A: Allocator> BitVec<A> as Eq {
    spec fn equiv(self: &BitVec<A>, other: &BitVec<A>) bool {
        return self.len == other.len && forall k in 0..words_for(self.len) {
            block(self.words)[k as int] == block(other.words)[k as int]
        };
    }

    pub fn eq(self: &BitVec<A>, other: &BitVec<A>) bool {
        if self.len != other.len {
            return false;
        }
        let a = self.words();
        let b = other.words();
        let r = words_eq(a, b);

        assert forall k in 0..words_for(self.len) {
            a[k] == b[k] == (block(self.words)[k as int] == block(other.words)[k as int])
        } by {};
        return r;
    }

    lemma equiv_refl(a: &BitVec<A>) {}

    lemma equiv_sym(a: &BitVec<A>, b: &BitVec<A>) {}

    lemma equiv_trans(a: &BitVec<A>, b: &BitVec<A>, c: &BitVec<A>) {}
}

extend<A: Allocator> BitVec<A> as Hash {
    spec fn hash_chunks(self: &BitVec<A>) Seq<Seq<u8>> {
        return words_chunks(block(self.words), self.len, words_for(self.len) as int);
    }

    lemma hash_equiv(a: &BitVec<A>, b: &BitVec<A>) {
        bitvec_chunks_eq(block(a.words), block(b.words), a.len);
    }

    /// The length as a u64, then each word as a u64: a BitSet with the same bits feeds the same stream.
    pub fn hash_into<H: Hasher>(self: &BitVec<A>, h: &mut H) {
        let w = self.words();
        words_chunks_eq(w.view(), block(self.words), self.len, words_for(self.len) as int);
        words_hash_into(w, self.len, h);
    }
}

extend<A: Allocator> BitVec<A> as Format {
    /// The set bits in increasing order: `{1, 5, 9}`. The length is not shown.
    pub fn fmt(self: &BitVec<A>) String {
        return words_fmt(self.words());
    }
}

extend<A: Allocator + Default> BitVec<A> as Default {
    pub const fn default() BitVec<A> {
        return BitVec::<A>::new();
    }
}

// `v[i]` reads bit i (panics when i >= len); `v[a..b]` packs bits a .. b into an integer, bit a at bit 0
// (panics outside 0..len or above 64 bits).
extend<A: Allocator> BitVec<A> as Len {
    /// The number of bits.
    pub const fn len(self: &BitVec<A>) usize
        ensures |r| r == self.len
        panics if false
    {
        return self.len;
    }
}

extend<A: Allocator> BitVec<A> as Index<bool, u64> {
    pub fn index(self: &BitVec<A>, i: usize) &bool {
        return unsafe &BOOLS[self.get(i) as usize];
    }

    pub fn index_range(self: &BitVec<A>, r: Range<usize>) u64 {
        return words_range(self.words(), self.len, r);
    }
}

// One allocation of the exact words: `let v: BitVec = [true, false].into();`.
extend<A: Allocator + Default> BitVec<A> as From<[]bool> {
    pub fn from(value: []bool) BitVec<A> {
        let mut v = BitVec::<A>::new();
        v.reserve(value.len);
        for i in 0..value.len
            invariant v.invariant() && v.len == i
        {
            v.push(unsafe value.ptr[i]);
        }
        return v;
    }
}

extend u8 as BitWord {
    pub fn word_bits() u32 {
        return 8;
    }

    pub fn word_to_u64(self: u8) u64 {
        return self;
    }

    pub fn word_from_u64(v: u64) u8 {
        return v as u8;
    }
}

extend u16 as BitWord {
    pub fn word_bits() u32 {
        return 16;
    }

    pub fn word_to_u64(self: u16) u64 {
        return self;
    }

    pub fn word_from_u64(v: u64) u16 {
        return v as u16;
    }
}

extend u32 as BitWord {
    pub fn word_bits() u32 {
        return 32;
    }

    pub fn word_to_u64(self: u32) u64 {
        return self;
    }

    pub fn word_from_u64(v: u64) u32 {
        return v as u32;
    }
}

extend u64 as BitWord {
    pub fn word_bits() u32 {
        return 64;
    }

    pub fn word_to_u64(self: u64) u64 {
        return self;
    }

    pub fn word_from_u64(v: u64) u64 {
        return v;
    }
}

extend usize as BitWord {
    pub fn word_bits() u32 {
        return POINTER_WIDTH;
    }

    pub fn word_to_u64(self: usize) u64 {
        return self as u64;
    }

    pub fn word_from_u64(v: u64) usize {
        return v as usize;
    }
}
