// Ghost mathematical sequences (`Seq<T>`) and collection views for formal proofs.
// Covers sequence axioms (`empty`, `len`, `index`, `push`, `update`, `subrange`, `concat`),
// raw `@owned` block views (`block`), little-endian byte/word specs, UTF-8 encoding specs,
// lexicographic ordering, permutations, sorting, heaps, and stability lemmas.

/// Ghost finite 0-indexed mathematical sequence of `T` values for formal specification.
///
/// Note: two sequences are equal iff they have equal lengths and equal elements at every index.
@derive(Copy)
pub struct Seq<T> {
    _e: *const T,
}

extend<T> Seq<T> {
    /// Return the empty sequence (`len() == 0`).
    @trusted
    pub spec fn empty() Seq<T>;

    /// Return the number of elements in `self`.
    @trusted
    pub spec fn len(self: Seq<T>) nat;

    /// Return a reference to the element at index `i` (`requires 0 <= i < self.len()`).
    @trusted
    pub spec fn index(self: &Seq<T>, i: int) &T
        requires 0 <= i && i < self.len();

    /// Return `self` with `x` appended at the end (`len() + 1`, last element `x`).
    @trusted
    pub spec fn push(self: Seq<T>, x: T) Seq<T>;

    /// Return `self` with index `i` replaced by `x` (`requires 0 <= i < self.len()`).
    @trusted
    pub spec fn update(self: Seq<T>, i: int, x: T) Seq<T>
        requires 0 <= i && i < self.len();

    /// Return the slice of elements `[lo, hi)` (`requires 0 <= lo <= hi <= self.len()`).
    @trusted
    pub spec fn subrange(self: Seq<T>, lo: int, hi: int) Seq<T>
        requires 0 <= lo && lo <= hi && hi <= self.len();

    /// Return the concatenation of `self` followed by `t`.
    @trusted
    pub spec fn concat(self: Seq<T>, t: Seq<T>) Seq<T>;

    /// Return the prefix of the first `n` elements (`requires 0 <= n <= self.len()`).
    pub spec fn take(self: Seq<T>, n: int) Seq<T>
        requires 0 <= n && n <= self.len()
    {
        return self.subrange(0, n);
    }

    /// Return the suffix after skipping the first `n` elements (`requires 0 <= n <= self.len()`).
    pub spec fn skip(self: Seq<T>, n: int) Seq<T>
        requires 0 <= n && n <= self.len()
    {
        return self.subrange(n, self.len());
    }
}

/// Return the ghost sequence backing an `@owned` pointer field `p` (`block(p)[i] == p[i]`).
///
/// Note: applies only when `p` is the `@owned` field expression itself; unknown for other pointers.
@trusted
pub spec fn block<T>(p: *mut T) Seq<T>;

/// Return the 8-byte little-endian sequence of `v` (matching `Hasher::write_u64`).
pub spec fn le_u64(v: u64) Seq<u8> {
    return Seq::<u8>::empty().push(v as u8).push((v >> 8) as u8).push((v >> 16) as u8).push((v >> 24) as u8).push(
        (v >> 32) as u8,
    ).push((v >> 40) as u8).push((v >> 48) as u8).push((v >> 56) as u8);
}

/// Assemble `n` (`0 <= n <= 8`) little-endian bytes starting at `b[i]` into a `u64`.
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

/// Prove that assembling a 1-byte sequence `[v]` with [`le_word`] yields `v as u64`.
pub lemma le_word_u8(v: u8)
    ensures Seq::<u8>::empty().push(v).len() == 1 && le_word(Seq::<u8>::empty().push(v), 0, 1) == v as u64
{
    assert le_word(Seq::<u8>::empty().push(v), 0, 0) == 0 by {};
}

/// Prove that [`le_word`] over [`le_u64`] round-trips `v`.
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

/// Return the 1-to-4-byte UTF-8 encoding of Unicode scalar value `c` (matching `String::push`).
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

/// Prove that writing `x` at index `n` of `b1` extends its `n`-prefix `b0` to `b0.push(x)`.
pub lemma push_view<T>(b0: Seq<T>, b1: Seq<T>, n: int, m: int, x: T)
    requires 0 <= n && n < b1.len() && m == n + 1 && b1.take(n) == b0
    ensures b1.update(n, x).take(m) == b0.push(x)
{}

/// Commute [`Seq::update`] at `i < n` with [`Seq::take`] of length `n`.
pub lemma upd_take<T>(b: Seq<T>, n: int, i: int, x: T)
    requires 0 <= i && i < n && n <= b.len()
    ensures b.update(i, x).take(n) == b.take(n).update(i, x)
{}

/// Prove that updating an index `i >= n` leaves `b.take(n)` unchanged.
pub lemma upd_take_out<T>(b: Seq<T>, n: int, i: int, x: T)
    requires 0 <= n && n <= i && i < b.len()
    ensures b.update(i, x).take(n) == b.take(n)
{}

/// Peel the first element `b[lo]` off a non-empty subrange `b.subrange(lo, hi)`.
pub lemma sub_head<T>(b: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo < hi && hi <= b.len()
    ensures b.subrange(lo, hi) == Seq::<T>::empty().push(b[lo]).concat(b.subrange(lo + 1, hi))
{}

/// Prove that updating an index outside `[lo, hi)` leaves `b.subrange(lo, hi)` unchanged.
pub lemma upd_sub_out<T>(b: Seq<T>, i: int, lo: int, hi: int, x: T)
    requires 0 <= i && i < b.len() && 0 <= lo && lo <= hi && hi <= b.len() && (i < lo || hi <= i)
    ensures b.update(i, x).subrange(lo, hi) == b.subrange(lo, hi)
{}

/// Simplify `b.take(n).subrange(lo, hi)` to `b.subrange(lo, hi)` when `hi <= n`.
pub lemma take_sub<T>(b: Seq<T>, n: int, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= n && n <= b.len()
    ensures b.take(n).subrange(lo, hi) == b.subrange(lo, hi)
{}

/// Split `f.take(n + 1)` around index `i <= n` into prefix, `f[i]`, and suffix.
pub lemma take_split<T>(f: Seq<T>, i: int, n: int)
    requires 0 <= i && i <= n && n < f.len()
    ensures f.take(n + 1) == f.take(i).push(f[i]).concat(f.subrange(i + 1, n + 1))
{}

/// Prove `b.take(n)[j] == b[j]` for `0 <= j < n <= b.len()`.
pub lemma take_at<T>(b: Seq<T>, n: int, j: int)
    requires 0 <= j && j < n && n <= b.len()
    ensures b.take(n)[j] == b[j]
{}

/// Prove that concatenating a singleton sequence `[x]` equals `s.push(x)`.
pub lemma concat_one<T>(s: Seq<T>, x: T)
    ensures s.concat(Seq::<T>::empty().push(x)) == s.push(x)
{}

/// Collapse nested prefixes `b.take(n).take(m)` to `b.take(m)` when `m <= n`.
pub lemma take_take<T>(b: Seq<T>, n: int, m: int)
    requires 0 <= m && m <= n && n <= b.len()
    ensures b.take(n).take(m) == b.take(m)
{}

/// Split `b.take(n)` at `i <= n` into `b.take(i).concat(b.subrange(i, n))`.
pub lemma take_cat<T>(b: Seq<T>, i: int, n: int)
    requires 0 <= i && i <= n && n <= b.len()
    ensures b.take(n) == b.take(i).concat(b.subrange(i, n))
{}

/// Peel the last element `b[hi]` off `b.subrange(lo, hi + 1)`.
pub lemma sub_tail<T>(b: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi < b.len()
    ensures b.subrange(lo, hi + 1) == b.subrange(lo, hi).push(b[hi])
{}

/// Prove `b.subrange(lo, hi)[j] == b[lo + j]` for `0 <= j < hi - lo`.
pub lemma sub_at<T>(b: Seq<T>, lo: int, hi: int, j: int)
    requires 0 <= lo && lo <= hi && hi <= b.len() && 0 <= j && j < hi - lo
    ensures b.subrange(lo, hi)[j] == b[lo + j]
{}

/// Collapse nested subranges `b.subrange(lo, hi).subrange(lo2, hi2)` to shifted bounds.
pub lemma sub_sub<T>(b: Seq<T>, lo: int, hi: int, lo2: int, hi2: int)
    requires 0 <= lo && lo <= hi && hi <= b.len() && 0 <= lo2 && lo2 <= hi2 && hi2 <= hi - lo
    ensures b.subrange(lo, hi).subrange(lo2, hi2) == b.subrange(lo + lo2, lo + hi2)
{}

/// Deduce head equality `a[lo] == b[lo]` and tail equality from equal non-empty subranges.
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
    /// Return the ghost byte sequence of this string slice.
    @trusted
    pub spec fn view(self: str) Seq<u8>;
}

extend<T> Slice<T> {
    /// Return the ghost element sequence of this immutable slice.
    @trusted
    pub spec fn view(self: &Slice<T>) Seq<T>;
}

extend<T> SliceMut<T> {
    /// Return the ghost element sequence of this mutable slice.
    @trusted
    pub spec fn view(self: &SliceMut<T>) Seq<T>;
}

/// Return `true` iff `a` and `b` have equal length and element-wise `Eq::equiv` pairs.
pub spec fn seq_equiv<T: Eq>(a: Seq<T>, b: Seq<T>) bool {
    return a.len() == b.len() && forall i in 0..a.len() as int { T::equiv(&a[i], &b[i]) };
}

/// Prove reflexivity of [`seq_equiv`].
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

/// Prove symmetry of [`seq_equiv`].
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

/// Prove transitivity of [`seq_equiv`].
pub lemma seq_equiv_trans<T: Eq>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_equiv(a, b) && seq_equiv(b, c)
    ensures seq_equiv(a, c)
{
    seq_prefix_trans(a, b, c, a.len());
}

/// Return the first index `>= i` where `a` and `b` are not `Eq::equiv`, or `min(a.len(), b.len())`.
pub spec fn seq_diff<T: Eq>(a: Seq<T>, b: Seq<T>, i: int) int
    decreases a.len() - i
{
    if i < 0 || i >= a.len() || i >= b.len() || !T::equiv(&a[i], &b[i]) {
        return i;
    }
    return seq_diff(a, b, i + 1);
}

/// Return `true` iff `a` precedes `b` in lexicographic order under `Ord::less` (shorter prefix first).
pub spec fn seq_less<T: Ord>(a: Seq<T>, b: Seq<T>) bool {
    let k = seq_diff(a, b, 0);
    return if 0 <= k && k < a.len() && k < b.len() {
        T::less(&a[k], &b[k])
    } else {
        a.len() < b.len()
    };
}

/// Establish bounds, prefix equivalence, and mismatch at [`seq_diff`].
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

/// Characterize [`seq_diff`] uniquely from an equivalent prefix `[0, d)` and mismatch at `d`.
pub lemma seq_diff_is<T: Eq>(a: Seq<T>, b: Seq<T>, d: int)
    requires 0 <= d && d <= a.len() && d <= b.len() && forall j in 0..d { T::equiv(&a[j], &b[j]) }
    requires d < a.len() && d < b.len() ==> !T::equiv(&a[d], &b[d])
    ensures seq_diff(a, b, 0) == d
{
    seq_diff_facts(a, b, 0);
}

/// Prove symmetry of the first differing index: `seq_diff(b, a, 0) == seq_diff(a, b, 0)`.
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

/// Prove irreflexivity of [`seq_less`].
pub lemma seq_less_irrefl<T: Ord>(a: Seq<T>)
    ensures !seq_less(a, a)
{
    seq_diff_facts(a, a, 0);
    let d = seq_diff(a, a, 0);
    if d < a.len() {
        T::equiv_refl(&a[d]);
    }
}

/// Prove trichotomy of [`seq_less`] with respect to [`seq_equiv`].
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

/// Prove transitivity of element-wise `Eq::equiv` over prefixes `0..n`.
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

/// Prove transitivity of [`seq_less`].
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

/// Prove congruence of [`seq_less`] with respect to [`seq_equiv`].
pub lemma seq_less_equiv<T: Ord>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_equiv(a, b)
    ensures seq_less(a, c) == seq_less(b, c) && seq_less(c, a) == seq_less(c, b)
{
    seq_diff_facts(a, c, 0);
    seq_diff_facts(b, c, 0);
    let d = seq_diff(a, c, 0);
    let e = seq_diff(b, c, 0);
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

/// Lift element-wise equivalence of byte sequences to structural equality `a == b`.
pub lemma bytes_equiv(a: Seq<u8>, b: Seq<u8>)
    requires seq_equiv(a, b)
    ensures a == b
{}

/// Count structural occurrences (`==`) of `x` in `s`.
pub spec fn seq_count<T>(s: Seq<T>, x: T) nat
    decreases s.len()
{
    if s.len() == 0 {
        return 0;
    }
    let rest = seq_count(s.take(s.len() - 1), x);
    return if s[s.len() - 1] == x {
        rest + 1
    } else {
        rest
    };
}

/// Return `true` iff `a` and `b` are permutations (same length and equal [`seq_count`] for every element).
@opaque
pub spec fn seq_perm<T>(a: Seq<T>, b: Seq<T>) bool {
    return a.len() == b.len() && forall i in 0..a.len() as int { seq_count(a, a[i]) == seq_count(b, a[i]) } && forall i in 0..b.len() as int {
        seq_count(a, b[i]) == seq_count(b, b[i])
    };
}

/// Relate positive [`seq_count`] to existential membership in `s`.
pub lemma seq_count_has<T>(s: Seq<T>, x: T)
    ensures seq_count(s, x) > 0 == exists i in 0..s.len() as int { s[i] == x }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        seq_count_has(s.take(m), x);
        if s[m] == x {
            assert s[m] == x by {};
        } else {
            let mut k: int = 0;
            while k < m
                invariant 0 <= k && k <= m
                invariant forall j in 0..k { s[j] != x && s.take(m)[j] != x }
                decreases m - k
            {
                if s[k] == x {
                    assert s.take(m)[k] == x by {};
                    return;
                }
                k += 1;
            }
        }
    }
}

/// Compute [`seq_count`] after [`Seq::push`].
pub lemma seq_count_push<T>(s: Seq<T>, y: T, x: T)
    ensures seq_count(s.push(y), x) == seq_count(s, x) + if y == x {
        1
    } else {
        0
    }
{
    assert s.push(y).take(s.len()) == s by {};
}

/// Distribute [`seq_count`] additively over [`Seq::concat`].
pub lemma seq_count_concat<T>(a: Seq<T>, b: Seq<T>, x: T)
    ensures seq_count(a.concat(b), x) == seq_count(a, x) + seq_count(b, x)
    decreases b.len()
{
    if b.len() == 0 {
        assert a.concat(b) == a by {};
    } else {
        let m = b.len() - 1;
        assert a.concat(b).take(a.len() + m) == a.concat(b.take(m)) by {};
        seq_count_concat(a, b.take(m), x);
    }
}

/// Relate [`seq_count`] before and after replacing element `i` with `v`.
pub lemma seq_count_update<T>(s: Seq<T>, i: int, v: T, x: T)
    requires 0 <= i && i < s.len()
    ensures seq_count(s.update(i, v), x) + if s[i] == x {
        1
    } else {
        0
    } == seq_count(s, x) + if v == x {
        1
    } else {
        0
    }
    decreases s.len()
{
    let n = s.len();
    if i == n - 1 {
        assert s.update(i, v).take(n - 1) == s.take(n - 1) by {};
    } else {
        assert s.update(i, v).take(n - 1) == s.take(n - 1).update(i, v) by {};
        seq_count_update(s.take(n - 1), i, v, x);
    }
}

/// Deduce equal lengths from [`seq_perm`].
pub lemma seq_perm_len<T>(a: Seq<T>, b: Seq<T>)
    requires seq_perm(a, b)
    ensures a.len() == b.len()
{}

/// Deduce equal [`seq_count`] for arbitrary value `x` from [`seq_perm`].
pub lemma seq_perm_count<T>(a: Seq<T>, b: Seq<T>, x: T)
    requires seq_perm(a, b)
    ensures seq_count(a, x) == seq_count(b, x)
{
    seq_count_has(a, x);
    seq_count_has(b, x);
}

/// Exhibit an index in permutation `b` equal to `a[i]`.
pub lemma seq_perm_has<T>(a: Seq<T>, b: Seq<T>, i: int)
    requires seq_perm(a, b) && 0 <= i && i < a.len()
    ensures exists j in 0..b.len() as int { b[j] == a[i] }
{
    seq_perm_len(a, b);
    seq_count_has(a, a[i]);
    seq_perm_count(a, b, a[i]);
    seq_count_has(b, a[i]);
}

/// Restrict a permutation to its `n`-prefix when both sequences agree on `skip(n)`.
pub lemma seq_perm_prefix<T>(a: Seq<T>, b: Seq<T>, n: int)
    requires seq_perm(a, b) && 0 <= n && n <= a.len() && a.skip(n) == b.skip(n)
    ensures seq_perm(a.take(n), b.take(n))
{
    seq_perm_len(a, b);
    let ap = a.take(n);
    let bp = b.take(n);
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { seq_count(ap, ap[q]) == seq_count(bp, ap[q]) }
        invariant forall q in 0..k { seq_count(ap, bp[q]) == seq_count(bp, bp[q]) }
        decreases n - k
    {
        seq_count_concat(ap, a.skip(n), ap[k]);
        seq_count_concat(bp, b.skip(n), ap[k]);
        assert ap.concat(a.skip(n)) == a by {};
        assert bp.concat(b.skip(n)) == b by {};
        seq_perm_count(a, b, ap[k]);
        seq_count_concat(ap, a.skip(n), bp[k]);
        seq_count_concat(bp, b.skip(n), bp[k]);
        seq_perm_count(a, b, bp[k]);
        k += 1;
    }
    seq_perm_intro(ap, bp);
}

/// Restrict a permutation to `[lo, hi)` when both sequences agree outside `[lo, hi)`.
pub lemma seq_perm_subrange<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires seq_perm(a, b) && 0 <= lo && lo <= hi && hi <= a.len()
    requires a.take(lo) == b.take(lo) && a.skip(hi) == b.skip(hi)
    ensures seq_perm(a.subrange(lo, hi), b.subrange(lo, hi))
{
    seq_perm_len(a, b);
    seq_perm_prefix(a, b, hi);
    let a1 = a.take(hi);
    let b1 = b.take(hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let n = hi - lo;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { seq_count(asub, asub[q]) == seq_count(bsub, asub[q]) }
        invariant forall q in 0..k { seq_count(asub, bsub[q]) == seq_count(bsub, bsub[q]) }
        decreases n - k
    {
        seq_count_concat(a.take(lo), asub, asub[k]);
        seq_count_concat(b.take(lo), bsub, asub[k]);
        assert a.take(lo).concat(asub) == a1 by {};
        assert b.take(lo).concat(bsub) == b1 by {};
        seq_perm_count(a1, b1, asub[k]);
        seq_count_concat(a.take(lo), asub, bsub[k]);
        seq_count_concat(b.take(lo), bsub, bsub[k]);
        seq_perm_count(a1, b1, bsub[k]);
        k += 1;
    }
    seq_perm_intro(asub, bsub);
}

/// Introduce [`seq_perm`] from equal lengths and matching element multiplicities.
pub lemma seq_perm_intro<T>(a: Seq<T>, b: Seq<T>)
    requires a.len() == b.len()
    requires forall i in 0..a.len() as int { seq_count(a, a[i]) == seq_count(b, a[i]) }
    requires forall i in 0..b.len() as int { seq_count(a, b[i]) == seq_count(b, b[i]) }
    ensures seq_perm(a, b)
{}

/// Prove reflexivity of [`seq_perm`].
pub lemma seq_perm_refl<T>(a: Seq<T>)
    ensures seq_perm(a, a)
{}

/// Prove symmetry of [`seq_perm`].
pub lemma seq_perm_sym<T>(a: Seq<T>, b: Seq<T>)
    requires seq_perm(a, b)
    ensures seq_perm(b, a)
{}

/// Prove transitivity of [`seq_perm`].
pub lemma seq_perm_trans<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_perm(a, b) && seq_perm(b, c)
    ensures seq_perm(a, c)
{
    seq_perm_len(a, b);
    seq_perm_len(b, c);
    let n = a.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_count(a, a[k]) == seq_count(c, a[k]) }
        invariant forall k in 0..i { seq_count(a, c[k]) == seq_count(c, c[k]) }
        decreases n - i
    {
        seq_perm_count(a, b, a[i]);
        seq_perm_count(b, c, a[i]);
        seq_perm_count(a, b, c[i]);
        seq_perm_count(b, c, c[i]);
        i += 1;
    }
    seq_perm_intro(a, c);
}

/// Prove that swapping elements `i` and `j` yields a permutation of `s`.
pub lemma seq_perm_swap<T>(s: Seq<T>, i: int, j: int)
    requires 0 <= i && i < s.len() && 0 <= j && j < s.len()
    ensures seq_perm(s.update(i, s[j]).update(j, s[i]), s)
{
    let s1 = s.update(i, s[j]);
    let s2 = s1.update(j, s[i]);
    let n = s.len() as int;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { seq_count(s2, s2[q]) == seq_count(s, s2[q]) }
        invariant forall q in 0..k { seq_count(s2, s[q]) == seq_count(s, s[q]) }
        decreases n - k
    {
        seq_count_update(s, i, s[j], s2[k]);
        seq_count_update(s1, j, s[i], s2[k]);
        seq_count_update(s, i, s[j], s[k]);
        seq_count_update(s1, j, s[i], s[k]);
        k += 1;
    }
    seq_perm_intro(s2, s);
}

/// Prove that concatenating two pairs of permutations produces a permutation.
pub lemma seq_perm_concat<T>(a1: Seq<T>, a2: Seq<T>, b1: Seq<T>, b2: Seq<T>)
    requires seq_perm(a1, b1) && seq_perm(a2, b2)
    ensures seq_perm(a1.concat(a2), b1.concat(b2))
{
    seq_perm_len(a1, b1);
    seq_perm_len(a2, b2);
    let a = a1.concat(a2);
    let b = b1.concat(b2);
    let n = a.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_count(a, a[k]) == seq_count(b, a[k]) }
        invariant forall k in 0..i { seq_count(a, b[k]) == seq_count(b, b[k]) }
        decreases n - i
    {
        seq_count_concat(a1, a2, a[i]);
        seq_count_concat(b1, b2, a[i]);
        seq_perm_count(a1, b1, a[i]);
        seq_perm_count(a2, b2, a[i]);
        seq_count_concat(a1, a2, b[i]);
        seq_count_concat(b1, b2, b[i]);
        seq_perm_count(a1, b1, b[i]);
        seq_perm_count(a2, b2, b[i]);
        i += 1;
    }
    seq_perm_intro(a, b);
}

/// Lift a subrange permutation on `[lo, hi)` to the full sequence when prefix and suffix match.
pub lemma seq_perm_sub<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires a.len() == b.len() && 0 <= lo && lo <= hi && hi <= a.len()
    requires a.take(lo) == b.take(lo) && a.skip(hi) == b.skip(hi)
    requires seq_perm(a.subrange(lo, hi), b.subrange(lo, hi))
    ensures seq_perm(a, b)
{
    assert a == a.take(lo).concat(a.subrange(lo, hi)).concat(a.skip(hi)) by {};
    assert b == b.take(lo).concat(b.subrange(lo, hi)).concat(b.skip(hi)) by {};
    seq_perm_refl(a.take(lo));
    seq_perm_refl(a.skip(hi));
    seq_perm_concat(a.take(lo), a.subrange(lo, hi), b.take(lo), b.subrange(lo, hi));
    seq_perm_concat(
        a.take(lo).concat(a.subrange(lo, hi)),
        a.skip(hi),
        b.take(lo).concat(b.subrange(lo, hi)),
        b.skip(hi),
    );
}

/// Prove that rotating `a.concat(b)` to `b.concat(a)` produces a permutation.
pub lemma seq_perm_rotate<T>(a: Seq<T>, b: Seq<T>)
    ensures seq_perm(a.concat(b), b.concat(a))
{
    let x = a.concat(b);
    let y = b.concat(a);
    let n = x.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_count(x, x[k]) == seq_count(y, x[k]) }
        invariant forall k in 0..i { seq_count(x, y[k]) == seq_count(y, y[k]) }
        decreases n - i
    {
        seq_count_concat(a, b, x[i]);
        seq_count_concat(b, a, x[i]);
        seq_count_concat(a, b, y[i]);
        seq_count_concat(b, a, y[i]);
        i += 1;
    }
    seq_perm_intro(x, y);
}

/// Return `true` iff `s` is non-decreasing under `Ord::less`.
pub spec fn seq_sorted<T: Ord>(s: Seq<T>) bool {
    return forall i in 0..s.len() as int - 1 { !T::less(&s[i + 1], &s[i]) };
}

/// Deduce `!T::less(&s[j], &s[i])` for any `i <= j` in a [`seq_sorted`] sequence.
pub lemma seq_sorted_pair<T: Ord>(s: Seq<T>, i: int, j: int)
    requires seq_sorted(s) && 0 <= i && i <= j && j < s.len()
    ensures !T::less(&s[j], &s[i])
    decreases j - i
{
    if i == j {
        T::less_irrefl(&s[i]);
    } else {
        seq_sorted_pair(s, i, j - 1);
        if T::less(&s[j], &s[i]) {
            T::less_total(&s[j - 1], &s[i]);
            if T::less(&s[i], &s[j - 1]) {
                T::less_trans(&s[j], &s[i], &s[j - 1]);
            } else if T::equiv(&s[j - 1], &s[i]) {
                T::equiv_sym(&s[j - 1], &s[i]);
                T::less_equiv(&s[i], &s[j - 1], &s[j]);
            }
        }
    }
}

/// Return `true` iff `s` satisfies the binary max-heap property under `Ord::less`.
pub spec fn seq_heap<T: Ord>(s: Seq<T>) bool {
    return forall i in 1..s.len() as int { !T::less(&s[(i - 1) / 2], &s[i]) };
}

/// Prove that root `s[0]` of a [`seq_heap`] is not less than any element `s[i]`.
pub lemma seq_heap_max<T: Ord>(s: Seq<T>, i: int)
    requires seq_heap(s) && 0 <= i && i < s.len()
    ensures !T::less(&s[0], &s[i])
    decreases i
{
    if i == 0 {
        T::less_irrefl(&s[0]);
    } else {
        let p = (i - 1) / 2;
        seq_heap_max(s, p);
        if T::less(&s[0], &s[i]) {
            T::less_total(&s[0], &s[p]);
            if T::less(&s[p], &s[0]) {
                T::less_trans(&s[p], &s[0], &s[i]);
            } else if T::equiv(&s[0], &s[p]) {
                T::less_equiv(&s[0], &s[p], &s[i]);
            }
        }
    }
}

/// Return the subsequence of elements in `s` equivalent to `x` (`Eq::equiv`), preserving order.
pub spec fn seq_filter_equiv<T: Eq>(s: Seq<T>, x: T) Seq<T>
    decreases s.len()
{
    if s.len() == 0 {
        return Seq::<T>::empty();
    }
    let rest = seq_filter_equiv(s.take(s.len() - 1), x);
    return if T::equiv(&s[s.len() - 1], &x) {
        rest.push(s[s.len() - 1])
    } else {
        rest
    };
}

/// Return `true` iff `a` is a stable permutation of `b` preserving relative order within each `Eq::equiv` class.
pub spec fn seq_stable<T: Eq>(a: Seq<T>, b: Seq<T>) bool {
    return seq_perm(a, b) && forall i in 0..b.len() as int { seq_filter_equiv(a, b[i]) == seq_filter_equiv(b, b[i]) };
}

/// Distribute [`seq_filter_equiv`] over [`Seq::concat`].
pub lemma seq_filter_concat<T: Eq>(a: Seq<T>, b: Seq<T>, x: T)
    ensures seq_filter_equiv(a.concat(b), x) == seq_filter_equiv(a, x).concat(seq_filter_equiv(b, x))
    decreases b.len()
{
    if b.len() == 0 {
        assert a.concat(b) == a by {};
        assert seq_filter_equiv(a, x).concat(Seq::<T>::empty()) == seq_filter_equiv(a, x) by {};
    } else {
        let m = b.len() - 1;
        assert a.concat(b).take(a.len() + m) == a.concat(b.take(m)) by {};
        seq_filter_concat(a, b.take(m), x);
        if T::equiv(&b[m], &x) {
            assert seq_filter_equiv(a, x).concat(seq_filter_equiv(b.take(m), x).push(b[m])) == seq_filter_equiv(a, x).concat(
                seq_filter_equiv(b.take(m), x),
            ).push(b[m]) by {};
        }
    }
}

/// Prove reflexivity of [`seq_stable`].
pub lemma seq_stable_refl<T: Eq>(a: Seq<T>)
    ensures seq_stable(a, a)
{
    seq_perm_refl(a);
}

/// Prove transitivity of [`seq_stable`].
pub lemma seq_stable_trans<T: Eq>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_stable(a, b) && seq_stable(b, c)
    ensures seq_stable(a, c)
{
    seq_perm_trans(a, b, c);
    let n = c.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_filter_equiv(a, c[k]) == seq_filter_equiv(c, c[k]) }
        decreases n - i
    {
        seq_perm_count(b, c, c[i]);
        seq_count_has(c, c[i]);
        seq_count_has(b, c[i]);
        i += 1;
    }
}

/// Lift stability on subrange `[lo, hi)` to the full sequence when prefix and suffix match.
pub lemma seq_stable_sub<T: Eq>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires a.len() == b.len() && 0 <= lo && lo <= hi && hi <= a.len()
    requires a.take(lo) == b.take(lo) && a.skip(hi) == b.skip(hi)
    requires seq_stable(a.subrange(lo, hi), b.subrange(lo, hi))
    ensures seq_stable(a, b)
{
    seq_perm_sub(a, b, lo, hi);
    let a0 = a.take(lo);
    let am = a.subrange(lo, hi);
    let a2 = a.skip(hi);
    let b0 = b.take(lo);
    let bm = b.subrange(lo, hi);
    let b2 = b.skip(hi);
    let n = b.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_filter_equiv(a, b[k]) == seq_filter_equiv(b, b[k]) }
        decreases n - i
    {
        assert a == a0.concat(am).concat(a2) by {};
        assert b == b0.concat(bm).concat(b2) by {};
        seq_filter_concat(a0, am, b[i]);
        seq_filter_concat(a0.concat(am), a2, b[i]);
        seq_filter_concat(b0, bm, b[i]);
        seq_filter_concat(b0.concat(bm), b2, b[i]);
        seq_stable_filter_eq(am, bm, b[i]);
        assert seq_filter_equiv(a, b[i]) == seq_filter_equiv(b, b[i]) by {};
        i += 1;
    }
}

/// Prove that [`seq_stable`] sequences agree on [`seq_filter_equiv`] for every value `x`.
pub lemma seq_stable_filter_eq<T: Eq>(a: Seq<T>, b: Seq<T>, x: T)
    requires seq_stable(a, b)
    ensures seq_filter_equiv(a, x) == seq_filter_equiv(b, x)
{
    seq_perm_len(a, b);
    let m = b.len() as int;
    let mut j: int = 0;
    while j < m
        invariant 0 <= j && j <= m
        invariant forall q in 0..j { !T::equiv(&b[q], &x) }
        decreases m - j
    {
        if T::equiv(&b[j], &x) {
            seq_filter_equiv_eq(a, b[j], x);
            seq_filter_equiv_eq(b, b[j], x);
            return;
        }
        j += 1;
    }
    seq_filter_none(b, x);
    let mut r: int = 0;
    while r < m
        invariant 0 <= r && r <= m
        invariant forall q in 0..r { !T::equiv(&a[q], &x) }
        decreases m - r
    {
        seq_perm_count(a, b, a[r]);
        seq_count_has(a, a[r]);
        seq_count_has(b, a[r]);
        r += 1;
    }
    seq_filter_none(a, x);
}

/// Prove that equivalent targets `x` and `y` produce identical [`seq_filter_equiv`] subsequences.
pub lemma seq_filter_equiv_eq<T: Eq>(s: Seq<T>, x: T, y: T)
    requires T::equiv(&x, &y)
    ensures seq_filter_equiv(s, x) == seq_filter_equiv(s, y)
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        seq_filter_equiv_eq(s.take(m), x, y);
        if T::equiv(&s[m], &x) {
            T::equiv_trans(&s[m], &x, &y);
        }
        if T::equiv(&s[m], &y) {
            T::equiv_sym(&x, &y);
            T::equiv_trans(&s[m], &y, &x);
        }
    }
}

/// Prove that [`seq_filter_equiv`] returns `Seq::empty()` when no element is equivalent to `x`.
pub lemma seq_filter_none<T: Eq>(s: Seq<T>, x: T)
    requires forall i in 0..s.len() as int { !T::equiv(&s[i], &x) }
    ensures seq_filter_equiv(s, x) == Seq::<T>::empty()
    decreases s.len()
{
    if s.len() > 0 {
        seq_filter_none(s.take(s.len() - 1), x);
    }
}
