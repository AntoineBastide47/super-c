// Mathematical sequences for proofs: `Seq<T>`, and `view()`, the sequence a collection holds. Only ghost
// code calls these functions; no build runs them. The functions without a body are axioms, which the
// prover gives their meaning (`prove::prove`): each states it in its documentation, and nothing else holds
// of it.

/// A finite sequence of values of `T`, indexed from 0. Two sequences are equal when they have the same
/// length and the same element at each index.
@derive(Copy)
pub struct Seq<T> {
    _e: *const T,
}

extend<T> Seq<T> {
    /// The sequence with no element: its length is 0.
    @trusted
    pub spec fn empty() Seq<T>;

    /// The number of elements.
    @trusted
    pub spec fn len(self: Seq<T>) nat;

    /// The element at index `i`: `s[i]`.
    @trusted
    pub spec fn index(self: &Seq<T>, i: int) &T
        requires 0 <= i && i < self.len();

    /// The sequence with `x` after the last element: its length is one more, its element at the old length
    /// is `x`, and the other elements are the elements of `self`.
    @trusted
    pub spec fn push(self: Seq<T>, x: T) Seq<T>;

    /// The sequence with the element at index `i` replaced by `x`.
    @trusted
    pub spec fn update(self: Seq<T>, i: int, x: T) Seq<T>
        requires 0 <= i && i < self.len();

    /// The elements from index `lo` to before index `hi`: its length is `hi - lo`, its element at `i` the
    /// element of `self` at `lo + i`.
    @trusted
    pub spec fn subrange(self: Seq<T>, lo: int, hi: int) Seq<T>
        requires 0 <= lo && lo <= hi && hi <= self.len();

    /// The elements of `self`, then the elements of `t`.
    @trusted
    pub spec fn concat(self: Seq<T>, t: Seq<T>) Seq<T>;

    /// The first `n` elements.
    pub spec fn take(self: Seq<T>, n: int) Seq<T>
        requires 0 <= n && n <= self.len()
    {
        return self.subrange(0, n);
    }

    /// The elements after the first `n`.
    pub spec fn skip(self: Seq<T>, n: int) Seq<T>
        requires 0 <= n && n <= self.len()
    {
        return self.subrange(n, self.len());
    }
}

/// The elements of the block an `@owned` field points to, in order: `block(self.ptr)[i]` is
/// `self.ptr[i]`, and an index into the field below `block(self.ptr).len()` is inside the block. A write
/// through the field changes it; a write through another pointer, or a call that receives one, may.
/// The argument is the field itself: of another pointer the sequence is unknown.
@trusted
pub spec fn block<T>(p: *mut T) Seq<T>;

/// The 8 bytes of `v`, least significant first: what `Hasher::write_u64` writes.
pub spec fn le_u64(v: u64) Seq<u8> {
    return Seq::<u8>::empty().push(v as u8).push((v >> 8) as u8).push((v >> 16) as u8).push((v >> 24) as u8).push(
        (v >> 32) as u8,
    ).push((v >> 40) as u8).push((v >> 48) as u8).push((v >> 56) as u8);
}

/// The little-endian word of bytes `b[i..i + n]` (`n` at most 8).
pub spec fn le_word(b: Seq<u8>, i: int, n: int) u64
    requires 0 <= n && n <= 8 && 0 <= i && i + n <= b.len()
    decreases n
{
    return if n == 0 {
        0
    } else {
        le_word(b, i, n - 1) | b[i + n - 1] as u64 << (8 * (n - 1)) as u64
    };
}

/// The word of the one byte `v` is `v`.
pub lemma le_word_u8(v: u8)
    ensures Seq::<u8>::empty().push(v).len() == 1 && le_word(Seq::<u8>::empty().push(v), 0, 1) == v as u64
{
    assert le_word(Seq::<u8>::empty().push(v), 0, 0) == 0 by {};
}

/// The word of the 8 bytes of `v` is `v`.
pub lemma le_word_u64(v: u64)
    ensures le_u64(v).len() == 8 && le_word(le_u64(v), 0, 8) == v
{
    assert le_u64(v).len() == 8 by {};
    assert le_u64(v)[0] == v as u8 by {};
    assert le_word(le_u64(v), 0, 0) == 0 by {};
    assert le_word(le_u64(v), 0, 1) == (v as u8) as u64 by {};
    assert le_word(le_u64(v), 0, 1) == (v & 0xFF) by {};
    assert le_word(le_u64(v), 0, 2) == (v & 0xFFFF) by {};
    assert le_word(le_u64(v), 0, 3) == (v & 0xFFFFFF) by {};
    assert le_word(le_u64(v), 0, 4) == (v & 0xFFFFFFFF) by {};
    assert le_word(le_u64(v), 0, 5) == (v & 0xFFFFFFFFFF) by {};
    assert le_word(le_u64(v), 0, 6) == (v & 0xFFFFFFFFFFFF) by {};
    assert le_word(le_u64(v), 0, 7) == (v & 0xFFFFFFFFFFFFFF) by {};
}

/// The UTF-8 encoding of scalar value `c`, the bytes `String::push` appends: one byte below 0x80, two
/// below 0x800, three below 0x10000, four else.
pub spec fn utf8(c: u32) Seq<u8> {
    let e = Seq::<u8>::empty();
    return if c < 0x80 {
        e.push(c as u8)
    } else if c < 0x800 {
        e.push((0xC0 | c >> 6) as u8).push((0x80 | c & 0x3F) as u8)
    } else if c < 0x10000 {
        e.push((0xE0 | c >> 12) as u8).push((0x80 | c >> 6 & 0x3F) as u8).push((0x80 | c & 0x3F) as u8)
    } else {
        e.push((0xF0 | c >> 18) as u8).push((0x80 | c >> 12 & 0x3F) as u8).push((0x80 | c >> 6 & 0x3F) as u8).push(
            (0x80 | c & 0x3F) as u8,
        )
    };
}

/// The view after a push of `x` at index `n` of block `b1`, of length `m`: the elements before (`b0`), then `x`.
pub lemma push_view<T>(b0: Seq<T>, b1: Seq<T>, n: int, m: int, x: T)
    requires 0 <= n && n < b1.len() && m == n + 1 && b1.take(n) == b0
    ensures b1.update(n, x).take(m) == b0.push(x)
{}

/// An update of an element among the first `n`, then the first `n`: the first `n`, then the update.
pub lemma upd_take<T>(b: Seq<T>, n: int, i: int, x: T)
    requires 0 <= i && i < n && n <= b.len()
    ensures b.update(i, x).take(n) == b.take(n).update(i, x)
{}

/// An update of an element past the first `n`, then the first `n`: the first `n`.
pub lemma upd_take_out<T>(b: Seq<T>, n: int, i: int, x: T)
    requires 0 <= n && n <= i && i < b.len()
    ensures b.update(i, x).take(n) == b.take(n)
{}

/// The elements from `lo` to before `hi`: element `lo`, then the elements after it.
pub lemma sub_head<T>(b: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo < hi && hi <= b.len()
    ensures b.subrange(lo, hi) == Seq::<T>::empty().push(b[lo]).concat(b.subrange(lo + 1, hi))
{}

/// An update of element `i` that a subrange leaves out: the subrange.
pub lemma upd_sub_out<T>(b: Seq<T>, i: int, lo: int, hi: int, x: T)
    requires 0 <= i && i < b.len() && 0 <= lo && lo <= hi && hi <= b.len() && (i < lo || hi <= i)
    ensures b.update(i, x).subrange(lo, hi) == b.subrange(lo, hi)
{}

/// A subrange of the first `n` elements: the subrange.
pub lemma take_sub<T>(b: Seq<T>, n: int, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= n && n <= b.len()
    ensures b.take(n).subrange(lo, hi) == b.subrange(lo, hi)
{}

/// The first `n + 1` elements, element `i` among them: the ones before it, it, then the ones after it.
pub lemma take_split<T>(f: Seq<T>, i: int, n: int)
    requires 0 <= i && i <= n && n < f.len()
    ensures f.take(n + 1) == f.take(i).push(f[i]).concat(f.subrange(i + 1, n + 1))
{}

/// Element `j` of the first `n`: element `j`.
pub lemma take_at<T>(b: Seq<T>, n: int, j: int)
    requires 0 <= j && j < n && n <= b.len()
    ensures b.take(n)[j] == b[j]
{}

/// A sequence and one element after it: the sequence with the element pushed.
pub lemma concat_one<T>(s: Seq<T>, x: T)
    ensures s.concat(Seq::<T>::empty().push(x)) == s.push(x)
{}

/// The first `m` elements of the first `n`: the first `m`.
pub lemma take_take<T>(b: Seq<T>, n: int, m: int)
    requires 0 <= m && m <= n && n <= b.len()
    ensures b.take(n).take(m) == b.take(m)
{}

/// The first `n` elements: the first `i`, then the ones from `i` to before `n`.
pub lemma take_cat<T>(b: Seq<T>, i: int, n: int)
    requires 0 <= i && i <= n && n <= b.len()
    ensures b.take(n) == b.take(i).concat(b.subrange(i, n))
{}

/// The elements from `lo` to `hi`: the ones before `hi`, then element `hi`.
pub lemma sub_tail<T>(b: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi < b.len()
    ensures b.subrange(lo, hi + 1) == b.subrange(lo, hi).push(b[hi])
{}

/// Element `j` of the elements from `lo` to before `hi`: element `lo + j`.
pub lemma sub_at<T>(b: Seq<T>, lo: int, hi: int, j: int)
    requires 0 <= lo && lo <= hi && hi <= b.len() && 0 <= j && j < hi - lo
    ensures b.subrange(lo, hi)[j] == b[lo + j]
{}

/// A subrange of a subrange: the subrange of the shifted bounds.
pub lemma sub_sub<T>(b: Seq<T>, lo: int, hi: int, lo2: int, hi2: int)
    requires 0 <= lo && lo <= hi && hi <= b.len() && 0 <= lo2 && lo2 <= hi2 && hi2 <= hi - lo
    ensures b.subrange(lo, hi).subrange(lo2, hi2) == b.subrange(lo + lo2, lo + hi2)
{}

/// Two equal subranges from `lo`: equal first elements, and equal subranges from `lo + 1`.
pub lemma sub_eq_head<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo < hi && hi <= a.len() && hi <= b.len() && a.subrange(lo, hi) == b.subrange(lo, hi)
    ensures a[lo] == b[lo] && a.subrange(lo + 1, hi) == b.subrange(lo + 1, hi)
{
    sub_at(a, lo, hi, 0);
    sub_at(b, lo, hi, 0);
    sub_sub(a, lo, hi, 1, hi - lo);
    sub_sub(b, lo, hi, 1, hi - lo);
}

extend str {
    /// Its bytes in order.
    @trusted
    pub spec fn view(self: str) Seq<u8>;
}

extend<T> Slice<T> {
    /// Its elements in order: `s[i]` is `s.view()[i]`, `s.len()` its length.
    @trusted
    pub spec fn view(self: &Slice<T>) Seq<T>;
}

extend<T> SliceMut<T> {
    /// Its elements in order: `s[i]` is `s.view()[i]`, `s.len()` its length; a write `s[i] = x` changes it.
    @trusted
    pub spec fn view(self: &SliceMut<T>) Seq<T>;
}

/// Element-wise equivalence of sequences (`Eq::equiv` of each pair): the `equiv` of a collection whose `eq`
/// compares its elements in order. An equivalence, as each element's is (`seq_equiv_refl`, `seq_equiv_sym`,
/// `seq_equiv_trans`).
pub spec fn seq_equiv<T: Eq>(a: Seq<T>, b: Seq<T>) bool {
    return a.len() == b.len() && forall i in 0..a.len() as int { T::equiv(&a[i], &b[i]) };
}

pub lemma seq_equiv_refl<T: Eq>(a: Seq<T>)
    ensures seq_equiv(a, a)
{
    let n = a.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall k in 0..i { T::equiv(&a[k], &a[k]) }
        decreases n - i
    {
        T::equiv_refl(&a[i]);
        i += 1;
    }
}

pub lemma seq_equiv_sym<T: Eq>(a: Seq<T>, b: Seq<T>)
    requires seq_equiv(a, b)
    ensures seq_equiv(b, a)
{
    let n = a.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall k in 0..i { T::equiv(&b[k], &a[k]) }
        decreases n - i
    {
        T::equiv_sym(&a[i], &b[i]);
        i += 1;
    }
}

pub lemma seq_equiv_trans<T: Eq>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_equiv(a, b) && seq_equiv(b, c)
    ensures seq_equiv(a, c)
{
    seq_prefix_trans(a, b, c, a.len());
}

/// The first position from `i` whose elements of `a` and `b` are not equivalent, or the shorter length
/// where there is none (`seq_diff_facts`).
pub spec fn seq_diff<T: Eq>(a: Seq<T>, b: Seq<T>, i: int) int
    decreases a.len() - i
{
    if i < 0 || i >= a.len() || i >= b.len() || !T::equiv(&a[i], &b[i]) {
        return i;
    }
    return seq_diff(a, b, i + 1);
}

/// Lexicographic order of sequences: the elements' `Ord::less` at their first pair that is not
/// equivalent (`seq_diff`), and where there is none, the shorter sequence first. A strict order whose
/// incomparable sequences are the `seq_equiv` ones, as each element's is (`seq_less_irrefl`,
/// `seq_less_trans`, `seq_less_total`, `seq_less_equiv`).
pub spec fn seq_less<T: Ord>(a: Seq<T>, b: Seq<T>) bool {
    let k = seq_diff(a, b, 0);
    return if 0 <= k && k < a.len() && k < b.len() {
        T::less(&a[k], &b[k])
    } else {
        a.len() < b.len()
    };
}

/// `seq_diff(a, b, i)` is at least `i` and at most both lengths, the pairs before it are equivalent, and the
/// pair at it, where both have one, is not.
pub lemma seq_diff_facts<T: Eq>(a: Seq<T>, b: Seq<T>, i: int)
    requires 0 <= i && i <= a.len() && i <= b.len()
    ensures i <= seq_diff(a, b, i) && seq_diff(a, b, i) <= a.len() && seq_diff(a, b, i) <= b.len()
    ensures forall j in i..seq_diff(a, b, i) { T::equiv(&a[j], &b[j]) }
    ensures seq_diff(a, b, i) < a.len() && seq_diff(a, b, i) < b.len() ==> !T::equiv(
        &a[seq_diff(a, b, i)],
        &b[seq_diff(a, b, i)],
    )
    decreases a.len() - i
{
    if i < a.len() && i < b.len() && T::equiv(&a[i], &b[i]) {
        seq_diff_facts(a, b, i + 1);
    }
}

/// The position `d` whose pairs before are equivalent and whose own, where both have one, is not:
/// `seq_diff(a, b, 0)`.
pub lemma seq_diff_is<T: Eq>(a: Seq<T>, b: Seq<T>, d: int)
    requires 0 <= d && d <= a.len() && d <= b.len() && forall j in 0..d { T::equiv(&a[j], &b[j]) }
    requires d < a.len() && d < b.len() ==> !T::equiv(&a[d], &b[d])
    ensures seq_diff(a, b, 0) == d
{
    seq_diff_facts(a, b, 0);
}

/// The first pair that is not equivalent is the same both ways.
pub lemma seq_diff_sym<T: Eq>(a: Seq<T>, b: Seq<T>)
    ensures seq_diff(b, a, 0) == seq_diff(a, b, 0)
{
    seq_diff_facts(a, b, 0);
    let d = seq_diff(a, b, 0);
    let mut i: int = 0;
    while i < d
        invariant 0 <= i && i <= d && forall k in 0..i { T::equiv(&b[k], &a[k]) }
        decreases d - i
    {
        T::equiv_sym(&a[i], &b[i]);
        i += 1;
    }
    if d < a.len() && d < b.len() && T::equiv(&b[d], &a[d]) {
        T::equiv_sym(&b[d], &a[d]);
    }
    seq_diff_is(b, a, d);
}

pub lemma seq_less_irrefl<T: Ord>(a: Seq<T>)
    ensures !seq_less(a, a)
{
    seq_diff_facts(a, a, 0);
    let d = seq_diff(a, a, 0);
    if d < a.len() {
        T::equiv_refl(&a[d]);
    }
}

pub lemma seq_less_total<T: Ord>(a: Seq<T>, b: Seq<T>)
    ensures seq_less(a, b) || seq_equiv(a, b) || seq_less(b, a)
{
    seq_diff_facts(a, b, 0);
    seq_diff_sym(a, b);
    let d = seq_diff(a, b, 0);
    if d < a.len() && d < b.len() {
        T::less_total(&a[d], &b[d]);
        if T::equiv(&b[d], &a[d]) {
            T::equiv_sym(&b[d], &a[d]);
        }
    }
}

/// Pairs `0..n` of `a` and `b`, and of `b` and `c`, equivalent: so are those of `a` and `c`.
pub lemma seq_prefix_trans<T: Eq>(a: Seq<T>, b: Seq<T>, c: Seq<T>, n: int)
    requires 0 <= n && n <= a.len() && n <= b.len() && n <= c.len()
    requires forall j in 0..n { T::equiv(&a[j], &b[j]) } && forall j in 0..n { T::equiv(&b[j], &c[j]) }
    ensures forall j in 0..n { T::equiv(&a[j], &c[j]) }
{
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n && forall k in 0..i { T::equiv(&a[k], &c[k]) }
        decreases n - i
    {
        T::equiv_trans(&a[i], &b[i], &c[i]);
        i += 1;
    }
}

pub lemma seq_less_trans<T: Ord>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_less(a, b) && seq_less(b, c)
    ensures seq_less(a, c)
{
    seq_diff_facts(a, b, 0);
    seq_diff_facts(b, c, 0);
    let d1 = seq_diff(a, b, 0);
    let d2 = seq_diff(b, c, 0);
    let m = if d1 < d2 {
        d1
    } else {
        d2
    };
    seq_prefix_trans(a, b, c, m);
    if m < a.len() && m < c.len() {
        if d1 < d2 {
            // `b`, `c` agree at `m`: `a` is less than `c` there as than `b`.
            T::less_equiv(&b[m], &c[m], &a[m]);
            if T::equiv(&a[m], &c[m]) {
                T::equiv_sym(&b[m], &c[m]);
                T::equiv_trans(&a[m], &c[m], &b[m]);
            }
        } else if d2 < d1 {
            T::less_equiv(&a[m], &b[m], &c[m]);
            if T::equiv(&a[m], &c[m]) {
                T::equiv_sym(&a[m], &b[m]);
                T::equiv_trans(&b[m], &a[m], &c[m]);
            }
        } else {
            T::less_trans(&a[m], &b[m], &c[m]);
            if T::equiv(&a[m], &c[m]) {
                T::less_equiv(&a[m], &c[m], &b[m]);
                T::less_trans(&a[m], &b[m], &a[m]);
                T::less_irrefl(&a[m]);
            }
        }
    }
    seq_diff_is(a, c, m);
}

pub lemma seq_less_equiv<T: Ord>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_equiv(a, b)
    ensures seq_less(a, c) == seq_less(b, c) && seq_less(c, a) == seq_less(c, b)
{
    seq_diff_facts(a, c, 0);
    seq_diff_facts(b, c, 0);
    let d = seq_diff(a, c, 0);
    let e = seq_diff(b, c, 0);
    // At the earlier of the two, `a`'s and `b`'s elements are both equivalent to `c`'s or neither: it is
    // both.
    let m = if d < e {
        d
    } else {
        e
    };
    if m < a.len() && m < c.len() {
        T::equiv_sym(&a[m], &b[m]);
        if T::equiv(&a[m], &c[m]) {
            T::equiv_trans(&b[m], &a[m], &c[m]);
        }
        if T::equiv(&b[m], &c[m]) {
            T::equiv_trans(&a[m], &b[m], &c[m]);
        }
        T::less_equiv(&a[m], &b[m], &c[m]);
    }
    seq_diff_sym(a, c);
    seq_diff_sym(b, c);
}

/// Byte sequences whose bytes are equivalent in order are the same sequence.
pub lemma bytes_equiv(a: Seq<u8>, b: Seq<u8>)
    requires seq_equiv(a, b)
    ensures a == b
{}
