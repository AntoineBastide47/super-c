// Slice ordering adapters, heap/sort specifications, and partition lemmas.
import std::spec::seq as *;

pub(package) const SORT_INSERTION_MAX: usize = 20;
pub(package) const SORT_NINTHER_MIN: usize = 50;
pub(package) const SORT_PIVOT_SWAPS_MAX: usize = 12;
pub(package) const SORT_PARTIAL_STEPS: usize = 5;
pub(package) const SORT_PARTIAL_SHIFT_MIN: usize = 50;
pub(package) const SORT_LOMUTO_SIZE_MAX: usize = 96;
pub(package) const STABLE_BLOCK: usize = 16;
pub(package) const STABLE_STACK_BYTES: usize = 4096;
pub(package) const ROTATE_DIRECT_BYTES: usize = 256;
pub(package) const STABLE_QUICK_MIN: usize = 96;
pub(package) const STABLE_SAMPLE_MIN: usize = 2048;
pub(package) const SORT_RADIX_MIN: usize = 512;
pub(package) const SELECT_SMALL: usize = 10;

pub(package) interface SortLess<T>: Copy {
    spec fn ordered() bool;
    spec fn lt_spec(a: &T, b: &T) bool;
    fn lt(self: Self, a: &T, b: &T) bool
        ensures |r| Self::ordered() ==> r == Self::lt_spec(a, b);
    lemma lt_irrefl(self: &Self, a: &T)
        requires Self::ordered()
        ensures !Self::lt_spec(a, a);
    lemma lt_trans(self: &Self, a: &T, b: &T, c: &T)
        requires Self::ordered() && Self::lt_spec(a, b) && Self::lt_spec(b, c)
        ensures Self::lt_spec(a, c);
    lemma lt_neg_trans(self: &Self, a: &T, b: &T, c: &T)
        requires Self::ordered() && !Self::lt_spec(a, b) && !Self::lt_spec(b, c)
        ensures !Self::lt_spec(a, c);
}

@derive(Copy)
// Default `SortLess<T>` comparator delegating to `Ord::cmp` (`a < b`).
pub(package) struct OrdLess<T> {}

extend<T: Ord> OrdLess<T> as SortLess<T> {
    pub(package) spec fn ordered() bool {
        return true;
    }

    pub(package) spec fn lt_spec(a: &T, b: &T) bool {
        return T::less(a, b);
    }

    @always_inline
    pub fn lt(self: OrdLess<T>, a: &T, b: &T) bool {
        return a.cmp(b) < 0;
    }

    pub(package) lemma lt_irrefl(self: &OrdLess<T>, a: &T) {
        T::less_irrefl(a);
    }

    pub(package) lemma lt_trans(self: &OrdLess<T>, a: &T, b: &T, c: &T) {
        T::less_trans(a, b, c);
    }

    pub(package) lemma lt_neg_trans(self: &OrdLess<T>, a: &T, b: &T, c: &T) {
        if T::less(a, c) {
            T::less_total(a, b);
            if T::less(b, a) {
                T::less_trans(b, a, c);
            } else if T::equiv(a, b) {
                T::less_equiv(a, b, c);
            }
        }
    }
}

// `SortLess<T>` comparator wrapping a user `fn(&T, &T) Ordering` closure (`Ordering::Less`).
pub(package) struct CmpLess<T, F> {
    pub f: F,
}

extend<T, F: fn(&T, &T) i32> CmpLess<T, F> as SortLess<T> {
    pub(package) spec fn ordered() bool {
        return false;
    }

    pub(package) spec fn lt_spec(a: &T, b: &T) bool {
        return false;
    }

    @always_inline
    pub fn lt(self: CmpLess<T, F>, a: &T, b: &T) bool {
        return self.f(a, b) < 0;
    }

    pub(package) lemma lt_irrefl(self: &CmpLess<T, F>, a: &T) {}
    pub(package) lemma lt_trans(self: &CmpLess<T, F>, a: &T, b: &T, c: &T) {}
    pub(package) lemma lt_neg_trans(self: &CmpLess<T, F>, a: &T, b: &T, c: &T) {}
}

// `SortLess<T>` comparator projecting elements through key extractor `f: fn(&T) K` and comparing via `Ord`.
pub(package) struct KeyLess<T, K, F> {
    pub f: F,
}

extend<T, K: Ord, F: fn(&T) K> KeyLess<T, K, F> as SortLess<T> {
    pub(package) spec fn ordered() bool {
        return false;
    }

    pub(package) spec fn lt_spec(a: &T, b: &T) bool {
        return false;
    }

    @always_inline
    pub fn lt(self: KeyLess<T, K, F>, a: &T, b: &T) bool {
        return self.f(a) < self.f(b);
    }

    pub(package) lemma lt_irrefl(self: &KeyLess<T, K, F>, a: &T) {}
    pub(package) lemma lt_trans(self: &KeyLess<T, K, F>, a: &T, b: &T, c: &T) {}
    pub(package) lemma lt_neg_trans(self: &KeyLess<T, K, F>, a: &T, b: &T, c: &T) {}
}

pub(package) spec fn seq_sorted_less<T, L: SortLess<T>>(s: Seq<T>) bool {
    return forall i in 0..s.len() as int - 1 { !L::lt_spec(&s[i + 1], &s[i]) };
}

pub(package) spec fn seq_heap_less<T, L: SortLess<T>>(s: Seq<T>, n: int) bool {
    return forall i in 1..n { !L::lt_spec(&s[(i - 1) / 2], &s[i]) };
}

spec fn heap_node<T, L: SortLess<T>>(s: Seq<T>, n: int, k: int) bool
    requires 0 <= k && k < n && n <= s.len()
{
    return (2 * k + 1 < n ==> !L::lt_spec(&s[k], &s[2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(&s[k], &s[2 * k + 2]));
}

pub(package) spec fn heap_from<T, L: SortLess<T>>(s: Seq<T>, lo: int, n: int) bool
    requires 0 <= lo && lo <= n && n <= s.len()
{
    return forall k in lo..n { heap_node::<T, L>(s, n, k) };
}

pub(package) spec fn is_desc(root: int, i: int) bool
    requires 0 <= root && 0 <= i
    decreases i
{
    if i <= root {
        return i == root;
    }
    return (i - 1) / 2 >= root && is_desc(root, (i - 1) / 2);
}

lemma seq_skip_eq_from<T>(a: Seq<T>, b: Seq<T>, n: int)
    requires a.len() == b.len() && 0 <= n && n <= a.len()
    requires forall k in n..a.len() as int { a[k] == b[k] }
    ensures a.skip(n) == b.skip(n)
{}

pub(package) lemma heap_from_to_less<T, L: SortLess<T>>(s: Seq<T>, n: int)
    requires 0 <= n && n <= s.len() && heap_from::<T, L>(s, 0, n)
    ensures seq_heap_less::<T, L>(s, n)
{
    if n <= 1 {
        return;
    }
    let mut i: int = 1;
    while i < n
        invariant 1 <= i && i <= n
        invariant forall q in 1..i { !L::lt_spec(&s[(q - 1) / 2], &s[q]) }
        decreases n - i
    {
        let p = (i - 1) / 2;
        assert 0 <= p && p < i && (i == 2 * p + 1 || i == 2 * p + 2) by {};
        assert heap_node::<T, L>(s, n, p) by {};
        i += 1;
    }
}

pub(package) lemma heap_less_to_from<T, L: SortLess<T>>(s: Seq<T>, n: int)
    requires 0 <= n && n <= s.len() && seq_heap_less::<T, L>(s, n)
    ensures heap_from::<T, L>(s, 0, n)
{
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { heap_node::<T, L>(s, n, q) }
        decreases n - k
    {
        if 2 * k + 1 < n {
            assert (2 * k + 1 - 1) / 2 == k by {};
        }
        if 2 * k + 2 < n {
            assert (2 * k + 2 - 1) / 2 == k by {};
        }
        k += 1;
    }
}

pub(package) lemma perm_trans_cf<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires cell_free::<T>() ==> seq_perm(a, b) && seq_perm(b, c)
    ensures cell_free::<T>() ==> seq_perm(a, c)
{
    if cell_free::<T>() {
        seq_perm_trans(a, b, c);
    }
}

pub(package) lemma perm_swap_step_cf<T>(sb: Seq<T>, s0: Seq<T>, x: T, i: int, j: int)
    requires 0 <= i && i < sb.len() && 0 <= j && j < sb.len()
    requires cell_free::<T>() ==> seq_perm(sb.update(i, x), s0)
    ensures cell_free::<T>() ==> seq_perm(sb.update(i, sb[j]).update(j, x), s0)
{
    if cell_free::<T>() {
        let hb = sb.update(i, x);
        seq_perm_swap(hb, i, j);
        assert sb.update(i, sb[j]).update(j, x) == hb.update(i, hb[j]).update(j, hb[i]) by {};
        seq_perm_trans(sb.update(i, sb[j]).update(j, x), hb, s0);
    }
}

pub(package) lemma heap_down_step<T, L: SortLess<T>>(less: L, sb: Seq<T>, root: int, n: int, i: int, c: int)
    requires L::ordered() && 0 <= root && root <= i && i < n && n <= sb.len()
    requires c == 2 * i + 1 || c == 2 * i + 2 && 2 * i + 2 < n
    requires c < n
    requires i == root ==> heap_from::<T, L>(sb, root + 1, n)
    requires i > root ==> heap_from::<T, L>(sb, root, n)
    requires c == 2 * i + 1 && 2 * i + 2 < n ==> !L::lt_spec(&sb[2 * i + 1], &sb[2 * i + 2])
    requires c == 2 * i + 2 ==> L::lt_spec(&sb[2 * i + 1], &sb[2 * i + 2])
    ensures heap_from::<T, L>(sb.update(i, sb[c]), root, n)
{
    let sn = sb.update(i, sb[c]);
    less.lt_irrefl(&sn[i]);
    let mut k = root;
    while k < n
        invariant root <= k && k <= n
        invariant forall q in root..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k == i {
            if c == 2 * i + 2 {
                if L::lt_spec(&sb[2 * i + 2], &sb[2 * i + 1]) {
                    less.lt_trans(&sb[2 * i + 1], &sb[2 * i + 2], &sb[2 * i + 1]);
                    less.lt_irrefl(&sb[2 * i + 1]);
                }
            }
        } else if 2 * k + 1 == i || 2 * k + 2 == i {
            assert i > root by {};
            assert heap_node::<T, L>(sb, n, k) by {};
            assert heap_node::<T, L>(sb, n, i) by {};
            less.lt_neg_trans(&sb[k], &sb[i], &sb[c]);
        } else {
            assert heap_node::<T, L>(sb, n, k) by {};
        }
        k += 1;
    }
}

pub(package) lemma heap_up_step<T, L: SortLess<T>>(less: L, sb: Seq<T>, x: T, root: int, n: int, i: int, parent: int)
    requires L::ordered() && 0 <= root && root <= parent && parent < i && i < n && n <= sb.len()
    requires parent == (i - 1) / 2 && L::lt_spec(&sb[parent], &x)
    requires heap_from::<T, L>(sb, root, n)
    ensures heap_from::<T, L>(sb.update(i, sb[parent]), root, n)
    ensures 2 * parent + 1 < n ==> !L::lt_spec(&x, &sb.update(i, sb[parent])[2 * parent + 1])
    ensures 2 * parent + 2 < n ==> !L::lt_spec(&x, &sb.update(i, sb[parent])[2 * parent + 2])
{
    let sn = sb.update(i, sb[parent]);
    less.lt_irrefl(&sn[parent]);
    let mut k = root;
    while k < n
        invariant root <= k && k <= n
        invariant forall q in root..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k == i {
            assert i == 2 * parent + 1 || i == 2 * parent + 2 by {};
            assert heap_node::<T, L>(sb, n, parent) by {};
            assert heap_node::<T, L>(sb, n, i) by {};
            if 2 * i + 1 < n {
                less.lt_neg_trans(&sb[parent], &sb[i], &sb[2 * i + 1]);
            }
            if 2 * i + 2 < n {
                less.lt_neg_trans(&sb[parent], &sb[i], &sb[2 * i + 2]);
            }
        } else {
            assert heap_node::<T, L>(sb, n, k) by {};
        }
        k += 1;
    }
    assert heap_node::<T, L>(sb, n, parent) by {};
    if 2 * parent + 1 < n && L::lt_spec(&x, &sn[2 * parent + 1]) {
        less.lt_trans(&sb[parent], &x, &sn[2 * parent + 1]);
    }
    if 2 * parent + 2 < n && L::lt_spec(&x, &sn[2 * parent + 2]) {
        less.lt_trans(&sb[parent], &x, &sn[2 * parent + 2]);
    }
}

pub(package) lemma heap_up_first<T, L: SortLess<T>>(less: L, sb: Seq<T>, x: T, i0: int, parent: int)
    requires L::ordered() && 0 < i0 && i0 < sb.len() && parent == (i0 - 1) / 2
    requires L::lt_spec(&sb[parent], &x) && heap_from::<T, L>(sb, 0, i0)
    ensures heap_from::<T, L>(sb.update(i0, sb[parent]), 0, i0 + 1)
    ensures 2 * parent + 1 < i0 + 1 ==> !L::lt_spec(&x, &sb.update(i0, sb[parent])[2 * parent + 1])
    ensures 2 * parent + 2 < i0 + 1 ==> !L::lt_spec(&x, &sb.update(i0, sb[parent])[2 * parent + 2])
{
    let n = i0 + 1;
    let sn = sb.update(i0, sb[parent]);
    less.lt_irrefl(&sn[parent]);
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k < i0 {
            assert heap_node::<T, L>(sb, i0, k) by {};
        }
        k += 1;
    }
    if 2 * parent + 1 < n && L::lt_spec(&x, &sn[2 * parent + 1]) {
        less.lt_trans(&sb[parent], &x, &sn[2 * parent + 1]);
    }
    if 2 * parent + 2 < n && L::lt_spec(&x, &sn[2 * parent + 2]) {
        less.lt_trans(&sb[parent], &x, &sn[2 * parent + 2]);
    }
}

lemma heap_place_step<T, L: SortLess<T>>(sb: Seq<T>, x: T, root: int, n: int, i: int)
    requires L::ordered() && 0 <= root && root <= i && i < n && n <= sb.len()
    requires heap_from::<T, L>(sb, root, n)
    requires i > root ==> !L::lt_spec(&sb[(i - 1) / 2], &x)
    requires 2 * i + 1 < n ==> !L::lt_spec(&x, &sb[2 * i + 1])
    requires 2 * i + 2 < n ==> !L::lt_spec(&x, &sb[2 * i + 2])
    ensures heap_from::<T, L>(sb.update(i, x), root, n)
{
    let sn = sb.update(i, x);
    let mut k = root;
    while k < n
        invariant root <= k && k <= n
        invariant forall q in root..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k != i {
            assert heap_node::<T, L>(sb, n, k) by {};
            if 2 * k + 1 == i || 2 * k + 2 == i {
                assert k == (i - 1) / 2 by {};
            }
        }
        k += 1;
    }
}

lemma heap_place_end<T, L: SortLess<T>>(sb: Seq<T>, x: T, i0: int)
    requires L::ordered() && 0 <= i0 && i0 < sb.len()
    requires heap_from::<T, L>(sb, 0, i0)
    requires i0 > 0 ==> !L::lt_spec(&sb[(i0 - 1) / 2], &x)
    ensures heap_from::<T, L>(sb.update(i0, x), 0, i0 + 1)
{
    let n = i0 + 1;
    let sn = sb.update(i0, x);
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k < i0 {
            assert heap_node::<T, L>(sb, i0, k) by {};
            if 2 * k + 1 == i0 || 2 * k + 2 == i0 {
                assert k == (i0 - 1) / 2 by {};
            }
        }
        k += 1;
    }
}

pub(package) lemma heap_place_cf<T, L: SortLess<T>>(sb: Seq<T>, x: T, root: int, n: int, i: int)
    requires 0 <= root && root <= i && i < n && n <= sb.len()
    ensures cell_free::<T>() && L::ordered() && heap_from::<T, L>(sb, root, n) && (i > root ==> !L::lt_spec(
        &sb[(i - 1) / 2],
        &x,
    )) && (2 * i + 1 < n ==> !L::lt_spec(&x, &sb[2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(&x, &sb[2 * i + 2])) ==> heap_from::<
        T,
        L
    >(sb.update(i, x), root, n)
{
    if cell_free::<T>() && L::ordered() && heap_from::<T, L>(sb, root, n) && (i > root ==> !L::lt_spec(
        &sb[(i - 1) / 2],
        &x,
    )) && (2 * i + 1 < n ==> !L::lt_spec(&x, &sb[2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(&x, &sb[2 * i + 2])) {
        heap_place_step::<T, L>(sb, x, root, n, i);
    }
}

pub(package) lemma heap_place_up_cf<T, L: SortLess<T>>(sb: Seq<T>, x: T, i0: int, i: int)
    requires 0 <= i && i <= i0 && i0 < sb.len()
    ensures cell_free::<T>() && L::ordered() && (i == i0 ==> heap_from::<T, L>(sb, 0, i0)) && (i < i0 ==> heap_from::<
        T,
        L
    >(sb, 0, i0 + 1)) && (i > 0 ==> !L::lt_spec(&sb[(i - 1) / 2], &x)) && (2 * i + 1 < i0 + 1 ==> !L::lt_spec(
        &x,
        &sb[2 * i + 1],
    )) && (2 * i + 2 < i0 + 1 ==> !L::lt_spec(&x, &sb[2 * i + 2])) ==> seq_heap_less::<T, L>(sb.update(i, x), i0 + 1)
{
    if cell_free::<T>() && L::ordered() && (i == i0 ==> heap_from::<T, L>(sb, 0, i0)) && (i < i0 ==> heap_from::<T, L>(
        sb,
        0,
        i0 + 1,
    )) && (i > 0 ==> !L::lt_spec(&sb[(i - 1) / 2], &x)) && (2 * i + 1 < i0 + 1 ==> !L::lt_spec(&x, &sb[2 * i + 1])) && (2 * i + 2 < i0 + 1 ==> !L::lt_spec(
        &x,
        &sb[2 * i + 2],
    )) {
        if i == i0 {
            heap_place_end::<T, L>(sb, x, i0);
        } else {
            heap_place_step::<T, L>(sb, x, 0, i0 + 1, i);
        }
        heap_from_to_less::<T, L>(sb.update(i, x), i0 + 1);
    }
}

pub(package) lemma heap_pop_init_from<T, L: SortLess<T>>(s0: Seq<T>, s1: Seq<T>, n: int)
    requires 2 <= n && n <= s0.len() && s1 == s0.update(0, s0[n - 1]).update(n - 1, s0[0])
    requires seq_heap_less::<T, L>(s0, n)
    ensures heap_from::<T, L>(s1, 1, n - 1)
{
    heap_less_to_from::<T, L>(s0, n);
    let mut k: int = 1;
    while k < n - 1
        invariant 1 <= k && k <= n - 1
        invariant forall q in 1..k { heap_node::<T, L>(s1, n - 1, q) }
        decreases n - 1 - k
    {
        assert heap_node::<T, L>(s0, n, k) by {};
        k += 1;
    }
}

lemma heap_pop_bound_t1<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, n: int)
    requires L::ordered() && 2 <= n && n <= s0.len() && s1.len() == s0.len()
    requires seq_heap_less::<T, L>(s0, n)
    requires s1 == s0.update(0, s0[n - 1]).update(n - 1, s0[0])
    ensures forall q in 0..n - 1 { !L::lt_spec(&s0[0], &s1.take(n - 1)[q]) }
{
    let t1 = s1.take(n - 1);
    let mut j: int = 0;
    while j < n - 1
        invariant 0 <= j && j <= n - 1
        invariant forall q in 0..j { !L::lt_spec(&s0[0], &t1[q]) }
        decreases n - 1 - j
    {
        if j == 0 {
            seq_heap_less_max::<T, L>(less, s0, n, n - 1);
        } else {
            seq_heap_less_max::<T, L>(less, s0, n, j);
        }
        j += 1;
    }
}

lemma heap_pop_bound_t2<T, L: SortLess<T>>(t1: Seq<T>, t2: Seq<T>, max_v: T)
    requires t2.len() == t1.len() && seq_perm(t2, t1)
    requires forall q in 0..t1.len() as int { !L::lt_spec(&max_v, &t1[q]) }
    ensures forall k in 0..t2.len() as int { !L::lt_spec(&max_v, &t2[k]) }
{
    let mut k: int = 0;
    while k < t2.len() as int
        invariant 0 <= k && k <= t2.len() as int
        invariant forall q in 0..k { !L::lt_spec(&max_v, &t2[q]) }
        decreases t2.len() as int - k
    {
        seq_perm_has(t2, t1, k);
        k += 1;
    }
}

pub(package) lemma heap_pop_bound<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, s2: Seq<T>, n: int)
    requires L::ordered() && 2 <= n && n <= s0.len() && s1.len() == s0.len() && s2.len() == s0.len()
    requires seq_heap_less::<T, L>(s0, n)
    requires s1 == s0.update(0, s0[n - 1]).update(n - 1, s0[0])
    requires forall k in n - 1..s0.len() as int { s2[k] == s1[k] } && seq_perm(s2, s1)
    ensures forall k in 0..n - 1 { !L::lt_spec(&s2[n - 1], &s2[k]) }
{
    seq_skip_eq_from(s2, s1, n - 1);
    seq_perm_prefix(s2, s1, n - 1);
    heap_pop_bound_t1::<T, L>(less, s0, s1, n);
    heap_pop_bound_t2::<T, L>(s1.take(n - 1), s2.take(n - 1), s0[0]);
    assert s2[n - 1] == s0[0] by {};
}

pub(package) lemma heap_sort_step<T, L: SortLess<T>>(sb: Seq<T>, sn: Seq<T>, end: int, n: int)
    requires L::ordered() && 2 <= end && end <= n && n <= sb.len() && sn.len() == sb.len()
    requires forall k in end..sb.len() as int { sn[k] == sb[k] } && seq_perm(sn, sb)
    requires seq_sorted_less::<T, L>(sb.subrange(end, n))
    requires forall a in 0..end { forall b in end..n { !L::lt_spec(&sb[b], &sb[a]) } }
    requires sn[end - 1] == sb[0]
    requires forall a in 0..end - 1 { !L::lt_spec(&sn[end - 1], &sn[a]) }
    ensures seq_sorted_less::<T, L>(sn.subrange(end - 1, n))
    ensures forall a in 0..end - 1 { forall b in end - 1..n { !L::lt_spec(&sn[b], &sn[a]) } }
{
    seq_skip_eq_from(sn, sb, end);
    let tb = sb.take(end);
    let tn = sn.take(end);
    seq_perm_prefix(sn, sb, end);
    let sub_b = sb.subrange(end, n);
    let sub_n = sn.subrange(end - 1, n);
    let m = n - (end - 1);
    let mut i: int = 0;
    while i < m - 1
        invariant 0 <= i && i <= m - 1
        invariant forall q in 0..i { !L::lt_spec(&sub_n[q + 1], &sub_n[q]) }
        decreases m - 1 - i
    {
        assert sub_n[i] == sn[end - 1 + i] && sub_n[i + 1] == sn[end + i] by {};
        if i == 0 {
            assert sn[end] == sb[end] && sn[end - 1] == sb[0] by {};
        } else {
            assert sub_b[i - 1] == sb[end - 1 + i] && sub_b[i] == sb[end + i] by {};
        }
        i += 1;
    }
    let mut a: int = 0;
    while a < end - 1
        invariant 0 <= a && a <= end - 1
        invariant forall q in 0..a { forall b in end - 1..n { !L::lt_spec(&sn[b], &sn[q]) } }
        decreases end - 1 - a
    {
        seq_perm_has(tn, tb, a);
        assert tn[a] == sn[a] by {};
        let mut b: int = end - 1;
        while b < n
            invariant end - 1 <= b && b <= n
            invariant forall q in end - 1..b { !L::lt_spec(&sn[q], &sn[a]) }
            decreases n - b
        {
            if b > end - 1 {
                assert sn[b] == sb[b] by {};
            }
            b += 1;
        }
        a += 1;
    }
}

pub(package) lemma seq_heap_prefix_to_less<T: Ord>(s: Seq<T>, n: int)
    requires 0 <= n && n <= s.len() && seq_heap(s.take(n))
    ensures seq_heap_less::<T, OrdLess<T>>(s, n)
{
    if n <= 1 {
        return;
    }
    let t = s.take(n);
    let mut i: int = 1;
    while i < n
        invariant 1 <= i && i <= n
        invariant forall q in 1..i { !T::less(&s[(q - 1) / 2], &s[q]) }
        decreases n - i
    {
        assert t[i] == s[i] && t[(i - 1) / 2] == s[(i - 1) / 2] by {};
        i += 1;
    }
}

pub(package) lemma heap_sort_finish<T, L: SortLess<T>>(s: Seq<T>, end: int, n: int)
    requires 0 <= end && end <= 1 && end <= n && n <= s.len()
    requires seq_sorted_less::<T, L>(s.subrange(end, n))
    requires forall a in 0..end { forall b in end..n { !L::lt_spec(&s[b], &s[a]) } }
    ensures seq_sorted_less::<T, L>(s.take(n))
{
    if n <= 1 {
        return;
    }
    let t = s.take(n);
    let sub = s.subrange(end, n);
    let mut i: int = 0;
    while i < n - 1
        invariant 0 <= i && i <= n - 1
        invariant forall q in 0..i { !L::lt_spec(&t[q + 1], &t[q]) }
        decreases n - 1 - i
    {
        assert t[i] == s[i] && t[i + 1] == s[i + 1] by {};
        if i >= end {
            assert sub[i - end] == s[i] && sub[i - end + 1] == s[i + 1] by {};
        }
        i += 1;
    }
}

lemma seq_heap_less_max<T, L: SortLess<T>>(less: L, s: Seq<T>, n: int, i: int)
    requires L::ordered() && 0 <= i && i < n && n <= s.len() && seq_heap_less::<T, L>(s, n)
    ensures !L::lt_spec(&s[0], &s[i])
    decreases i
{
    if i == 0 {
        less.lt_irrefl(&s[0]);
    } else {
        let p = (i - 1) / 2;
        seq_heap_less_max::<T, L>(less, s, n, p);
        less.lt_neg_trans(&s[0], &s[p], &s[i]);
    }
}

pub(package) lemma seq_sorted_ord<T: Ord>(s: Seq<T>)
    requires seq_sorted_less::<T, OrdLess<T>>(s)
    ensures seq_sorted(s)
{}

pub(package) lemma seq_heap_ord<T: Ord>(s: Seq<T>, n: int)
    requires 0 <= n && n <= s.len() && seq_heap_less::<T, OrdLess<T>>(s, n)
    ensures seq_heap(s.take(n))
{}

pub(package) lemma seq_heap_to_less<T: Ord>(s: Seq<T>)
    requires seq_heap(s)
    ensures seq_heap_less::<T, OrdLess<T>>(s, s.len())
{}

pub(package) spec fn less_equiv<T, L: SortLess<T>>(a: &T, b: &T) bool {
    return !L::lt_spec(a, b) && !L::lt_spec(b, a);
}

pub(package) spec fn seq_filter_less<T, L: SortLess<T>>(s: Seq<T>, x: T) Seq<T>
    decreases s.len()
{
    if s.len() == 0 {
        return Seq::<T>::empty();
    }
    let p = seq_filter_less::<T, L>(s.take(s.len() - 1), x);
    return if less_equiv::<T, L>(&s[s.len() - 1], &x) {
        p.push(s[s.len() - 1])
    } else {
        p
    };
}

@opaque
pub(package) spec fn seq_stable_less<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>) bool {
    return seq_perm(a, b) && forall i in 0..b.len() as int {
        seq_filter_less::<T, L>(a, b[i]) == seq_filter_less::<T, L>(b, b[i])
    };
}

lemma less_equiv_eq<T, L: SortLess<T>>(less: L, s: Seq<T>, x: T, y: T)
    requires L::ordered() && less_equiv::<T, L>(&x, &y)
    ensures seq_filter_less::<T, L>(s, x) == seq_filter_less::<T, L>(s, y)
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        assert less_equiv::<T, L>(&s[m], &x) == less_equiv::<T, L>(&s[m], &y) by {
            if less_equiv::<T, L>(&s[m], &x) {
                less.lt_neg_trans(&s[m], &x, &y);
                less.lt_neg_trans(&y, &x, &s[m]);
            }
            if less_equiv::<T, L>(&s[m], &y) {
                less.lt_neg_trans(&s[m], &y, &x);
                less.lt_neg_trans(&x, &y, &s[m]);
            }
        };
        less_equiv_eq::<T, L>(less, s.take(m), x, y);
    }
}

lemma seq_stable_less_filter_eq<T, L: SortLess<T>>(less: L, a: Seq<T>, b: Seq<T>, x: T)
    requires L::ordered() && seq_stable_less::<T, L>(a, b)
    ensures seq_filter_less::<T, L>(a, x) == seq_filter_less::<T, L>(b, x)
{
    seq_perm_len(a, b);
    let m = b.len() as int;
    let mut j: int = 0;
    while j < m
        invariant 0 <= j && j <= m
        invariant forall q in 0..j { !less_equiv::<T, L>(&b[q], &x) }
        decreases m - j
    {
        if less_equiv::<T, L>(&b[j], &x) {
            less_equiv_eq::<T, L>(less, a, b[j], x);
            less_equiv_eq::<T, L>(less, b, b[j], x);
            return;
        }
        j += 1;
    }
    seq_filter_less_none::<T, L>(b, x);
    let mut r: int = 0;
    while r < m
        invariant 0 <= r && r <= m
        invariant forall q in 0..r { !less_equiv::<T, L>(&a[q], &x) }
        decreases m - r
    {
        seq_perm_count(a, b, a[r]);
        seq_count_has(a, a[r]);
        seq_count_has(b, a[r]);
        r += 1;
    }
    seq_filter_less_none::<T, L>(a, x);
}

lemma seq_filter_less_push<T, L: SortLess<T>>(s: Seq<T>, y: T, x: T)
    ensures seq_filter_less::<T, L>(s.push(y), x) == if less_equiv::<T, L>(&y, &x) {
        seq_filter_less::<T, L>(s, x).push(y)
    } else {
        seq_filter_less::<T, L>(s, x)
    }
{
    let t = s.push(y);
    assert t.take(t.len() - 1) == s && t[t.len() - 1] == y by {};
}

pub(package) lemma seq_filter_less_concat<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, x: T)
    ensures seq_filter_less::<T, L>(a.concat(b), x) == seq_filter_less::<T, L>(a, x).concat(
        seq_filter_less::<T, L>(b, x),
    )
    decreases b.len()
{
    if b.len() == 0 {
        assert a.concat(b) == a by {};
        assert seq_filter_less::<T, L>(a, x).concat(Seq::<T>::empty()) == seq_filter_less::<T, L>(a, x) by {};
    } else {
        let m = b.len() - 1;
        assert a.concat(b).take(a.len() + m) == a.concat(b.take(m)) && a.concat(b)[a.len() + m] == b[m] by {};
        seq_filter_less_concat::<T, L>(a, b.take(m), x);
        if less_equiv::<T, L>(&b[m], &x) {
            assert seq_filter_less::<T, L>(a, x).concat(seq_filter_less::<T, L>(b.take(m), x).push(b[m])) == seq_filter_less::<
                T,
                L
            >(a, x).concat(seq_filter_less::<T, L>(b.take(m), x)).push(b[m]) by {};
        }
    }
}

lemma seq_filter_less_none<T, L: SortLess<T>>(s: Seq<T>, x: T)
    requires forall k in 0..s.len() as int { !less_equiv::<T, L>(&s[k], &x) }
    ensures seq_filter_less::<T, L>(s, x) == Seq::<T>::empty()
    decreases s.len()
{
    if s.len() > 0 {
        let p = s.take(s.len() - 1);
        assert forall k in 0..p.len() as int { p[k] == s[k] && !less_equiv::<T, L>(&p[k], &x) } by {};
        seq_filter_less_none::<T, L>(p, x);
    }
}

pub(package) lemma seq_filter_less_head<T, L: SortLess<T>>(s: Seq<T>, x: T)
    requires s.len() > 0
    ensures seq_filter_less::<T, L>(s, x) == if less_equiv::<T, L>(&s[0], &x) {
        Seq::<T>::empty().push(s[0])
    } else {
        Seq::<T>::empty()
    }.concat(seq_filter_less::<T, L>(s.skip(1), x))
{
    let h = Seq::<T>::empty().push(s[0]);
    assert s == h.concat(s.skip(1)) by {};
    seq_filter_less_concat::<T, L>(h, s.skip(1), x);
    seq_filter_less_push::<T, L>(Seq::<T>::empty(), s[0], x);
}

pub(package) lemma seq_stable_less_refl<T, L: SortLess<T>>(a: Seq<T>)
    ensures seq_stable_less::<T, L>(a, a)
{
    seq_perm_refl(a);
}

pub(package) lemma seq_stable_less_trans<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_stable_less::<T, L>(a, b) && seq_stable_less::<T, L>(b, c)
    ensures seq_stable_less::<T, L>(a, c)
{
    seq_perm_trans(a, b, c);
    let n = c.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_filter_less::<T, L>(a, c[k]) == seq_filter_less::<T, L>(c, c[k]) }
        decreases n - i
    {
        seq_perm_count(b, c, c[i]);
        seq_count_has(c, c[i]);
        seq_count_has(b, c[i]);
        i += 1;
    }
}

pub(package) lemma seq_stable_less_trans_cf<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(a, b) && seq_stable_less::<T, L>(b, c)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(a, c)
{
    if cell_free::<T>() && L::ordered() {
        seq_stable_less_trans::<T, L>(a, b, c);
    }
}

pub(package) lemma seq_stable_less_sub<T, L: SortLess<T>>(less: L, a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires L::ordered() && seq_eq_outside(a, b, lo, hi)
    requires seq_stable_less::<T, L>(a.subrange(lo, hi), b.subrange(lo, hi))
    ensures seq_stable_less::<T, L>(a, b)
{
    let a0 = a.take(lo);
    let am = a.subrange(lo, hi);
    let a2 = a.skip(hi);
    let b0 = b.take(lo);
    let bm = b.subrange(lo, hi);
    let b2 = b.skip(hi);
    assert a0 == b0 by {
        assert forall k in 0..lo { a0[k] == a[k] && b0[k] == b[k] } by {};
    };
    let tail = a.len() - hi;
    let mut q: int = 0;
    while q < tail
        invariant 0 <= q && q <= tail
        invariant forall k in 0..q { a2[k] == b2[k] }
        decreases tail - q
    {
        assert a2[q] == a[hi + q] && b2[q] == b[hi + q] by {};
        q += 1;
    }
    assert a2 == b2 by {};
    seq_perm_sub(a, b, lo, hi);
    let n = b.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_filter_less::<T, L>(a, b[k]) == seq_filter_less::<T, L>(b, b[k]) }
        decreases n - i
    {
        assert a == a0.concat(am).concat(a2) && b == b0.concat(bm).concat(b2) by {};
        seq_filter_less_concat::<T, L>(a0, am, b[i]);
        seq_filter_less_concat::<T, L>(a0.concat(am), a2, b[i]);
        seq_filter_less_concat::<T, L>(b0, bm, b[i]);
        seq_filter_less_concat::<T, L>(b0.concat(bm), b2, b[i]);
        seq_stable_less_filter_eq::<T, L>(less, am, bm, b[i]);
        i += 1;
    }
}

lemma seq_filter_ord_eq<T: Ord>(s: Seq<T>, x: T)
    ensures seq_filter_less::<T, OrdLess<T>>(s, x) == seq_filter_equiv(s, x)
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        assert less_equiv::<T, OrdLess<T>>(&s[m], &x) == T::equiv(&s[m], &x) by {
            T::less_total(&s[m], &x);
            if T::equiv(&s[m], &x) {
                T::less_irrefl(&x);
                T::equiv_sym(&s[m], &x);
                T::less_equiv(&s[m], &x, &x);
                T::less_equiv(&x, &s[m], &x);
            }
        };
        seq_filter_ord_eq::<T>(s.take(m), x);
    }
}

pub(package) lemma seq_stable_less_to_ord<T: Ord>(a: Seq<T>, b: Seq<T>)
    requires seq_stable_less::<T, OrdLess<T>>(a, b)
    ensures seq_stable(a, b)
{
    let n = b.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_filter_equiv(a, b[k]) == seq_filter_equiv(b, b[k]) }
        decreases n - i
    {
        seq_filter_ord_eq::<T>(a, b[i]);
        seq_filter_ord_eq::<T>(b, b[i]);
        i += 1;
    }
}

pub(package) lemma seq_stable_less_insert_tail<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    s1: Seq<T>,
    lo: int,
    j: int,
    i: int,
)
    requires L::ordered() && 0 <= lo && lo <= j && j < i && i < s0.len() && s1.len() == s0.len()
    requires seq_perm(s1, s0) && seq_eq_outside(s1, s0, lo, i + 1)
    requires forall q in lo..j { s1[q] == s0[q] }
    requires s1[j] == s0[i]
    requires forall q in j + 1..i + 1 { s1[q] == s0[q - 1] }
    requires forall q in j..i { L::lt_spec(&s0[i], &s0[q]) }
    ensures seq_stable_less::<T, L>(s1, s0)
{
    seq_eq_outside_perm_sub(s1, s0, lo, i + 1);
    let sub0 = s0.subrange(lo, i + 1);
    let sub1 = s1.subrange(lo, i + 1);
    let m = i + 1 - lo;
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall q in 0..k { seq_filter_less::<T, L>(sub1, sub0[q]) == seq_filter_less::<T, L>(sub0, sub0[q]) }
        decreases m - k
    {
        seq_filter_less_insert_tail_x::<T, L>(less, s0, s1, lo, j, i, sub0[k]);
        k += 1;
    }
    assert seq_stable_less::<T, L>(sub1, sub0) by {};
    seq_stable_less_sub::<T, L>(less, s1, s0, lo, i + 1);
}

pub(package) lemma seq_stable_less_swap_disjoint<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    s1: Seq<T>,
    lo: int,
    mid: int,
    hi: int,
)
    requires L::ordered() && 0 <= lo && lo <= mid && mid <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires seq_eq_outside(s1, s0, lo, hi)
    requires s1.subrange(lo, hi) == s0.subrange(mid, hi).concat(s0.subrange(lo, mid))
    requires forall a in lo..mid { forall b in mid..hi { L::lt_spec(&s0[b], &s0[a]) } }
    ensures seq_stable_less::<T, L>(s1, s0)
{
    let x = s0.subrange(lo, mid);
    let y = s0.subrange(mid, hi);
    assert s0.subrange(lo, hi) == x.concat(y) by {};
    seq_perm_rotate(x, y);
    seq_perm_sym(x.concat(y), y.concat(x));
    let n = hi - lo;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            seq_filter_less::<T, L>(s1.subrange(lo, hi), s0.subrange(lo, hi)[q]) == seq_filter_less::<T, L>(
                s0.subrange(lo, hi),
                s0.subrange(lo, hi)[q],
            )
        }
        decreases n - k
    {
        seq_filter_less_swap_disjoint_x::<T, L>(less, x, y, s0.subrange(lo, hi)[k]);
        k += 1;
    }
    assert seq_stable_less::<T, L>(s1.subrange(lo, hi), s0.subrange(lo, hi)) by {};
    seq_stable_less_sub::<T, L>(less, s1, s0, lo, hi);
}

pub(package) lemma seq_stable_less_strict_desc_rev<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires seq_perm(s1, s0) && seq_eq_outside(s1, s0, lo, hi)
    requires forall i in lo..hi - 1 { L::lt_spec(&s0[i + 1], &s0[i]) }
    requires forall k in lo..hi { s1[k] == s0[lo + hi - 1 - k] }
    ensures seq_sorted_range::<T, L>(s1, lo, hi)
    ensures seq_stable_less::<T, L>(s1, s0)
{
    seq_eq_outside_perm_sub(s1, s0, lo, hi);
    let mut i = lo;
    while i < hi - 1
        invariant lo <= i && (hi - 1 < lo || i <= hi - 1)
        invariant forall q in lo..i { !L::lt_spec(&s1[q + 1], &s1[q]) }
        decreases hi - i
    {
        let r1 = lo + hi - 1 - i;
        assert s1[i] == s0[r1] && s1[i + 1] == s0[r1 - 1] && L::lt_spec(&s0[r1], &s0[r1 - 1]) by {};
        less.lt_irrefl(&s1[i]);
        if L::lt_spec(&s1[i + 1], &s1[i]) {
            less.lt_trans(&s1[i], &s1[i + 1], &s1[i]);
        }
        i += 1;
    }
    let n = hi - lo;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            seq_filter_less::<T, L>(s1.subrange(lo, hi), s0.subrange(lo, hi)[q]) == seq_filter_less::<T, L>(
                s0.subrange(lo, hi),
                s0.subrange(lo, hi)[q],
            )
        }
        decreases n - k
    {
        seq_filter_less_strict_desc_rev_x::<T, L>(less, s0, s1, lo, hi, s0.subrange(lo, hi)[k]);
        k += 1;
    }
    assert seq_stable_less::<T, L>(s1.subrange(lo, hi), s0.subrange(lo, hi)) by {};
    seq_stable_less_sub::<T, L>(less, s1, s0, lo, hi);
}

lemma seq_filter_less_insert_tail_x<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, j: int, i: int, x: T)
    requires L::ordered() && 0 <= lo && lo <= j && j < i && i < s0.len() && s1.len() == s0.len()
    requires seq_eq_outside(s1, s0, lo, i + 1)
    requires forall q in lo..j { s1[q] == s0[q] }
    requires s1[j] == s0[i]
    requires forall q in j + 1..i + 1 { s1[q] == s0[q - 1] }
    requires forall q in j..i { L::lt_spec(&s0[i], &s0[q]) }
    ensures seq_filter_less::<T, L>(s1.subrange(lo, i + 1), x) == seq_filter_less::<T, L>(s0.subrange(lo, i + 1), x)
{
    let pre = s0.subrange(lo, j);
    let mid = s0.subrange(j, i);
    let one = Seq::<T>::empty().push(s0[i]);
    let lhs = s1.subrange(lo, i + 1);
    let rhs = pre.concat(one).concat(mid);
    let mut k: int = 0;
    while k < i + 1 - lo
        invariant 0 <= k && k <= i + 1 - lo
        invariant forall q in 0..k { lhs[q] == rhs[q] }
        decreases i + 1 - lo - k
    {
        assert lhs[k] == s1[lo + k] by {};
        if lo + k < j {
            assert rhs[k] == pre[k] && pre[k] == s0[lo + k] by {};
        } else if lo + k == j {
            assert rhs[k] == s0[i] by {};
        } else {
            assert rhs[k] == mid[lo + k - j - 1] && mid[lo + k - j - 1] == s0[lo + k - 1] by {};
        }
        k += 1;
    }
    assert s0.subrange(lo, i + 1) == pre.concat(mid).concat(one) by {};
    assert lhs == rhs by {};
    seq_filter_less_concat::<T, L>(pre.concat(mid), one, x);
    seq_filter_less_concat::<T, L>(pre, mid, x);
    seq_filter_less_concat::<T, L>(pre.concat(one), mid, x);
    seq_filter_less_concat::<T, L>(pre, one, x);
    seq_filter_less_push::<T, L>(Seq::<T>::empty(), s0[i], x);
    if less_equiv::<T, L>(&s0[i], &x) {
        let mut q: int = 0;
        while q < mid.len() as int
            invariant 0 <= q && q <= mid.len()
            invariant forall r in 0..q { !less_equiv::<T, L>(&mid[r], &x) }
            decreases mid.len() as int - q
        {
            assert mid[q] == s0[j + q] && L::lt_spec(&s0[i], &mid[q]) by {};
            if less_equiv::<T, L>(&mid[q], &x) {
                less.lt_neg_trans(&s0[i], &x, &mid[q]);
            }
            q += 1;
        }
        seq_filter_less_none::<T, L>(mid, x);
        let fp = seq_filter_less::<T, L>(pre, x);
        let fo = seq_filter_less::<T, L>(one, x);
        assert fp.concat(Seq::<T>::empty()) == fp && fp.concat(fo).concat(Seq::<T>::empty()) == fp.concat(fo) by {};
    } else {
        let fp = seq_filter_less::<T, L>(pre, x);
        let fm = seq_filter_less::<T, L>(mid, x);
        assert fp.concat(fm).concat(Seq::<T>::empty()) == fp.concat(fm) && fp.concat(Seq::<T>::empty()) == fp by {};
    }
}

pub(package) lemma seq_filter_less_swap_disjoint_x<T, L: SortLess<T>>(less: L, a: Seq<T>, b: Seq<T>, x: T)
    requires L::ordered()
    requires forall i in 0..a.len() as int { forall j in 0..b.len() as int { L::lt_spec(&b[j], &a[i]) } }
    ensures seq_filter_less::<T, L>(b.concat(a), x) == seq_filter_less::<T, L>(a.concat(b), x)
{
    seq_filter_less_concat::<T, L>(b, a, x);
    seq_filter_less_concat::<T, L>(a, b, x);
    if seq_filter_less::<T, L>(a, x).len() > 0 && seq_filter_less::<T, L>(b, x).len() > 0 {
        let mut ia: int = 0;
        let mut found_a = false;
        let mut ea: int = 0;
        while ia < a.len() as int
            invariant 0 <= ia && ia <= a.len()
            invariant found_a ==> 0 <= ea && ea < a.len() && less_equiv::<T, L>(&a[ea], &x)
            invariant !found_a ==> forall k in 0..ia { !less_equiv::<T, L>(&a[k], &x) }
            decreases a.len() as int - ia
        {
            if less_equiv::<T, L>(&a[ia], &x) {
                found_a = true;
                ea = ia;
            }
            ia += 1;
        }
        if !found_a {
            seq_filter_less_none::<T, L>(a, x);
        } else {
            let mut ib: int = 0;
            while ib < b.len() as int
                invariant 0 <= ib && ib <= b.len()
                invariant forall k in 0..ib { !less_equiv::<T, L>(&b[k], &x) }
                decreases b.len() as int - ib
            {
                if less_equiv::<T, L>(&b[ib], &x) {
                    less.lt_neg_trans(&b[ib], &x, &a[ea]);
                }
                ib += 1;
            }
            seq_filter_less_none::<T, L>(b, x);
        }
    }
}

lemma seq_filter_less_strict_desc_rev_x<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, x: T)
    requires L::ordered() && 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires forall i in lo..hi - 1 { L::lt_spec(&s0[i + 1], &s0[i]) }
    requires forall k in lo..hi { s1[k] == s0[lo + hi - 1 - k] }
    ensures seq_filter_less::<T, L>(s1.subrange(lo, hi), x) == seq_filter_less::<T, L>(s0.subrange(lo, hi), x)
{
    let n = hi - lo;
    let a = s0.subrange(lo, hi);
    let b = s1.subrange(lo, hi);
    let mut i: int = 0;
    let mut found = false;
    let mut pos: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant found ==> 0 <= pos && pos < i && less_equiv::<T, L>(&a[pos], &x)
        invariant found ==> forall k in 0..pos { !less_equiv::<T, L>(&a[k], &x) }
        invariant found ==> forall k in pos + 1..i { !less_equiv::<T, L>(&a[k], &x) }
        invariant !found ==> forall k in 0..i { !less_equiv::<T, L>(&a[k], &x) }
        decreases n - i
    {
        if less_equiv::<T, L>(&a[i], &x) {
            if found {
                strict_desc_pair::<T, L>(less, s0, lo, hi, lo + pos, lo + i);
                less.lt_neg_trans(&a[i], &x, &a[pos]);
            }
            found = true;
            pos = i;
        }
        i += 1;
    }
    if !found {
        seq_filter_less_none::<T, L>(a, x);
        let mut j: int = 0;
        while j < n
            invariant 0 <= j && j <= n
            invariant forall k in 0..j { !less_equiv::<T, L>(&b[k], &x) }
            decreases n - j
        {
            assert b[j] == a[n - 1 - j] by {};
            j += 1;
        }
        seq_filter_less_none::<T, L>(b, x);
    } else {
        let a_pre = a.take(pos);
        let a_mid = Seq::<T>::empty().push(a[pos]);
        let a_suf = a.skip(pos + 1);
        assert a == a_pre.concat(a_mid).concat(a_suf) by {};
        seq_filter_less_none::<T, L>(a_pre, x);
        seq_filter_less_none::<T, L>(a_suf, x);
        seq_filter_less_concat::<T, L>(a_pre.concat(a_mid), a_suf, x);
        seq_filter_less_concat::<T, L>(a_pre, a_mid, x);
        let rpos = n - 1 - pos;
        let b_pre = b.take(rpos);
        let b_mid = Seq::<T>::empty().push(b[rpos]);
        let b_suf = b.skip(rpos + 1);
        assert b[rpos] == a[pos] && b == b_pre.concat(b_mid).concat(b_suf) by {};
        let mut j1: int = 0;
        while j1 < rpos
            invariant 0 <= j1 && j1 <= rpos
            invariant forall k in 0..j1 { !less_equiv::<T, L>(&b_pre[k], &x) }
            decreases rpos - j1
        {
            assert b_pre[j1] == a[n - 1 - j1] && n - 1 - j1 > pos by {};
            j1 += 1;
        }
        seq_filter_less_none::<T, L>(b_pre, x);
        let mut j2: int = 0;
        while j2 < n - 1 - rpos
            invariant 0 <= j2 && j2 <= n - 1 - rpos
            invariant forall k in 0..j2 { !less_equiv::<T, L>(&b_suf[k], &x) }
            decreases n - 1 - rpos - j2
        {
            assert b_suf[j2] == a[pos - 1 - j2] && pos - 1 - j2 < pos by {};
            j2 += 1;
        }
        seq_filter_less_none::<T, L>(b_suf, x);
        seq_filter_less_concat::<T, L>(b_pre.concat(b_mid), b_suf, x);
        seq_filter_less_concat::<T, L>(b_pre, b_mid, x);
    }
}

lemma strict_desc_pair<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires L::ordered() && 0 <= lo && lo <= i && i < j && j < hi && hi <= s.len()
    requires forall k in lo..hi - 1 { L::lt_spec(&s[k + 1], &s[k]) }
    ensures L::lt_spec(&s[j], &s[i])
    decreases j - i
{
    if j > i + 1 {
        strict_desc_pair::<T, L>(less, s, lo, hi, i, j - 1);
        less.lt_trans(&s[j], &s[j - 1], &s[i]);
    }
}

pub(package) interface SortPivotPred<T>: Copy {
    spec fn holds(x: &T, piv: &T) bool;
    spec fn pure() bool;
    fn test(self: Self, x: &T, piv: &T) bool
        ensures |r| Self::pure() ==> r == Self::holds(x, piv)
        panics if true;
}

// `BinaryPred<T>` adapter for `lower_bound`: holds for elements strictly less than the target key.
pub(package) struct BelowLess<T, L> {
    pub less: L,
}

extend<T, L: SortLess<T>> BelowLess<T, L> as SortPivotPred<T> {
    pub(package) spec fn holds(x: &T, piv: &T) bool {
        return L::lt_spec(x, piv);
    }
    pub(package) spec fn pure() bool {
        return L::ordered();
    }
    @always_inline
    pub fn test(self: BelowLess<T, L>, x: &T, piv: &T) bool {
        return self.less.lt(x, piv);
    }
}

// `BinaryPred<T>` adapter for `upper_bound`: holds for elements less than or equal to the target key.
pub(package) struct UpToLess<T, L> {
    pub less: L,
}

extend<T, L: SortLess<T>> UpToLess<T, L> as SortPivotPred<T> {
    pub(package) spec fn holds(x: &T, piv: &T) bool {
        return !L::lt_spec(piv, x);
    }
    pub(package) spec fn pure() bool {
        return L::ordered();
    }
    @always_inline
    pub fn test(self: UpToLess<T, L>, x: &T, piv: &T) bool {
        return !self.less.lt(piv, x);
    }
}

@opaque
pub(package) spec fn seq_eq_outside<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int) bool {
    return a.len() == b.len() && 0 <= lo && lo <= hi && hi <= a.len() && forall k in 0..lo { a[k] == b[k] } && forall k in hi..a.len() as int {
        a[k] == b[k]
    };
}

pub(package) lemma seq_eq_outside_refl<T>(s: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s.len()
    ensures seq_eq_outside(s, s, lo, hi)
{}

pub(package) lemma seq_eq_outside_trans<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>, lo: int, hi: int)
    requires seq_eq_outside(a, b, lo, hi) && seq_eq_outside(b, c, lo, hi)
    ensures seq_eq_outside(a, c, lo, hi)
{}

pub(package) lemma seq_eq_outside_widen<T>(a: Seq<T>, b: Seq<T>, lo1: int, hi1: int, lo2: int, hi2: int)
    requires seq_eq_outside(a, b, lo1, hi1) && 0 <= lo2 && lo2 <= lo1 && hi1 <= hi2 && hi2 <= a.len()
    ensures seq_eq_outside(a, b, lo2, hi2)
{}

pub(package) lemma seq_eq_outside_at<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, k: int)
    requires seq_eq_outside(a, b, lo, hi) && 0 <= k && k < a.len() && (k < lo || k >= hi)
    ensures a[k] == b[k]
{}

pub(package) lemma seq_eq_outside_swap<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires 0 <= lo && lo <= i && i < hi && lo <= j && j < hi && hi <= a.len()
    requires b == a.update(i, a[j]).update(j, a[i])
    ensures seq_eq_outside(b, a, lo, hi)
{}

pub(package) lemma seq_eq_outside_update<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, i: int, x: T)
    requires 0 <= lo && lo <= i && i < hi && hi <= a.len()
    requires seq_eq_outside(a, b, lo, hi)
    ensures seq_eq_outside(a.update(i, x), b, lo, hi)
{}

pub(package) lemma seq_eq_outside_perm_sub<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    ensures seq_perm(a.subrange(lo, hi), b.subrange(lo, hi))
{
    assert a.take(lo) == b.take(lo) by {
        assert a.take(lo).len() == b.take(lo).len() by {};
        assert forall k in 0..lo { a.take(lo)[k] == b.take(lo)[k] } by {};
    };
    let n = a.len() - hi;
    let mut q: int = 0;
    while q < n
        invariant 0 <= q && q <= n
        invariant forall k in 0..q { a.skip(hi)[k] == b.skip(hi)[k] }
        decreases n - q
    {
        assert a.skip(hi)[q] == a[hi + q] && b.skip(hi)[q] == b[hi + q] by {};
        q += 1;
    }
    assert a.skip(hi) == b.skip(hi) by {
        assert a.skip(hi).len() == b.skip(hi).len() by {};
    };
    seq_perm_subrange(a, b, lo, hi);
}

@opaque
pub(package) spec fn seq_sorted_range<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int) bool {
    return 0 <= lo && lo <= hi && hi <= s.len() && forall i in lo..hi - 1 { !L::lt_spec(&s[i + 1], &s[i]) };
}

@opaque
pub(package) spec fn range_le<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, b0: int, b1: int) bool {
    return 0 <= a0 && a0 <= a1 && a1 <= s.len() && 0 <= b0 && b0 <= b1 && b1 <= s.len() && forall a in a0..a1 {
        forall b in b0..b1 { !L::lt_spec(&s[b], &s[a]) }
    };
}

@opaque
pub(package) spec fn elem_le_range<T, L: SortLess<T>>(s: Seq<T>, p: int, lo: int, hi: int) bool {
    return 0 <= p && p < s.len() && 0 <= lo && lo <= hi && hi <= s.len() && forall q in lo..hi {
        !L::lt_spec(&s[q], &s[p])
    };
}

@opaque
pub(package) spec fn range_lt_elem<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int, p: int) bool {
    return 0 <= p && p < s.len() && 0 <= lo && lo <= hi && hi <= s.len() && forall q in lo..hi {
        L::lt_spec(&s[q], &s[p])
    };
}

@opaque
pub(package) spec fn seq_partitioned_range<T, L: SortLess<T>>(s: Seq<T>, lo: int, k: int, hi: int) bool {
    return 0 <= lo && lo <= k && k < hi && hi <= s.len() && forall a in lo..k { !L::lt_spec(&s[k], &s[a]) } && forall b in k + 1..hi {
        !L::lt_spec(&s[b], &s[k])
    };
}

pub(package) lemma seq_sorted_range_small<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s.len() && hi - lo <= 1
    ensures seq_sorted_range::<T, L>(s, lo, hi)
{}

pub(package) lemma seq_sorted_range_step<T, L: SortLess<T>>(s: Seq<T>, lo: int, i: int)
    requires seq_sorted_range::<T, L>(s, lo, i) && lo < i && i < s.len() && !L::lt_spec(&s[i], &s[i - 1])
    ensures seq_sorted_range::<T, L>(s, lo, i + 1)
{}

pub(package) lemma seq_sorted_range_pair<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, lo, hi) && lo <= i && i <= j && j < hi
    ensures !L::lt_spec(&s[j], &s[i])
    decreases j - i
{
    if i == j {
        less.lt_irrefl(&s[i]);
    } else {
        seq_sorted_range_pair::<T, L>(less, s, lo, hi, i, j - 1);
        less.lt_neg_trans(&s[j], &s[j - 1], &s[i]);
    }
}

pub(package) lemma seq_sorted_range_disjoint<T, L: SortLess<T>>(
    a: Seq<T>,
    b: Seq<T>,
    mlo: int,
    mhi: int,
    slo: int,
    shi: int,
)
    requires seq_eq_outside(a, b, mlo, mhi) && seq_sorted_range::<T, L>(b, slo, shi)
    requires shi <= mlo || mhi <= slo
    ensures seq_sorted_range::<T, L>(a, slo, shi)
{
    let mut i = slo;
    while i < shi - 1
        invariant slo <= i && (shi - 1 < slo || i <= shi - 1)
        invariant forall q in slo..i { !L::lt_spec(&a[q + 1], &a[q]) }
        decreases shi - i
    {
        seq_eq_outside_at(a, b, mlo, mhi, i);
        seq_eq_outside_at(a, b, mlo, mhi, i + 1);
        i += 1;
    }
}

pub(package) lemma seq_sorted_range_to_ord<T: Ord>(s: Seq<T>)
    requires seq_sorted_range::<T, OrdLess<T>>(s, 0, s.len())
    ensures seq_sorted(s)
{}

pub(package) lemma seq_sorted_range_eq_ord<T: Ord>(s: Seq<T>)
    ensures seq_sorted_range::<T, OrdLess<T>>(s, 0, s.len()) == seq_sorted(s)
{}

pub(package) lemma seq_sorted_range_from_adj<T: Ord>(s: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s.len()
    requires forall q in lo..hi - 1 { !T::less(&s[q + 1], &s[q]) }
    ensures seq_sorted_range::<T, OrdLess<T>>(s, lo, hi)
{}

pub(package) lemma seq_sorted_range_not_at<T: Ord>(s: Seq<T>, lo: int, hi: int, idx: int)
    requires 0 <= lo && lo <= idx && idx + 1 < hi && hi <= s.len() && T::less(&s[idx + 1], &s[idx])
    ensures !seq_sorted_range::<T, OrdLess<T>>(s, lo, hi)
{}

pub(package) lemma seq_partitioned_ord<T: Ord>(s: Seq<T>, k: int)
    requires seq_partitioned_range::<T, OrdLess<T>>(s, 0, k, s.len())
    ensures forall a in 0..k { !T::less(&s[k], &s[a]) }
    ensures forall b in k + 1..s.len() as int { !T::less(&s[b], &s[k]) }
{}

pub(package) lemma seq_sorted_range_from_less<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s.len() && seq_sorted_less::<T, L>(s.subrange(lo, hi))
    ensures seq_sorted_range::<T, L>(s, lo, hi)
{
    let sub = s.subrange(lo, hi);
    let mut i = lo;
    while i < hi - 1
        invariant lo <= i && (hi - 1 < lo || i <= hi - 1)
        invariant forall q in lo..i { !L::lt_spec(&s[q + 1], &s[q]) }
        decreases hi - i
    {
        assert sub[i - lo] == s[i] && sub[i - lo + 1] == s[i + 1] by {};
        i += 1;
    }
}

pub(package) lemma seq_eq_outside_from_take_skip<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires a.len() == b.len() && 0 <= lo && lo <= hi && hi <= a.len()
    requires a.take(lo) == b.take(lo) && a.skip(hi) == b.skip(hi)
    ensures seq_eq_outside(a, b, lo, hi)
{
    let mut k: int = 0;
    while k < lo
        invariant 0 <= k && k <= lo
        invariant forall q in 0..k { a[q] == b[q] }
        decreases lo - k
    {
        assert a.take(lo)[k] == a[k] && b.take(lo)[k] == b[k] by {};
        k += 1;
    }
    let mut m = hi;
    while m < a.len() as int
        invariant hi <= m && m <= a.len()
        invariant forall q in hi..m { a[q] == b[q] }
        decreases a.len() as int - m
    {
        assert a.skip(hi)[m - hi] == a[m] && b.skip(hi)[m - hi] == b[m] by {};
        m += 1;
    }
}

pub(package) lemma seq_sorted_range_sub<T, L: SortLess<T>>(s: Seq<T>, lo1: int, hi1: int, lo2: int, hi2: int)
    requires seq_sorted_range::<T, L>(s, lo1, hi1) && lo1 <= lo2 && lo2 <= hi2 && hi2 <= hi1
    ensures seq_sorted_range::<T, L>(s, lo2, hi2)
{}

pub(package) lemma seq_sorted_range_join_le<T, L: SortLess<T>>(s: Seq<T>, lo: int, mid: int, hi: int)
    requires seq_sorted_range::<T, L>(s, lo, mid) && seq_sorted_range::<T, L>(s, mid, hi)
    requires range_le::<T, L>(s, lo, mid, mid, hi)
    ensures seq_sorted_range::<T, L>(s, lo, hi)
{}

pub(package) lemma range_le_empty<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, b0: int, b1: int)
    requires 0 <= a0 && a0 <= a1 && a1 <= s.len() && 0 <= b0 && b0 <= b1 && b1 <= s.len()
    requires a0 == a1 || b0 == b1
    ensures range_le::<T, L>(s, a0, a1, b0, b1)
{}

pub(package) lemma range_le_sub<T, L: SortLess<T>>(
    s: Seq<T>,
    a0: int,
    a1: int,
    b0: int,
    b1: int,
    c0: int,
    c1: int,
    d0: int,
    d1: int,
)
    requires range_le::<T, L>(s, a0, a1, b0, b1)
    requires a0 <= c0 && c0 <= c1 && c1 <= a1 && b0 <= d0 && d0 <= d1 && d1 <= b1
    ensures range_le::<T, L>(s, c0, c1, d0, d1)
{}

pub(package) lemma range_le_join_left<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, a2: int, b0: int, b1: int)
    requires range_le::<T, L>(s, a0, a1, b0, b1) && range_le::<T, L>(s, a1, a2, b0, b1)
    ensures range_le::<T, L>(s, a0, a2, b0, b1)
{}

pub(package) lemma range_le_join_right<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, b0: int, b1: int, b2: int)
    requires range_le::<T, L>(s, a0, a1, b0, b1) && range_le::<T, L>(s, a0, a1, b1, b2)
    ensures range_le::<T, L>(s, a0, a1, b0, b2)
{}

pub(package) lemma seq_perm_sub_has<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, idx: int)
    requires 0 <= lo && lo <= idx && idx < hi && hi <= a.len() && b.len() == a.len()
    requires seq_perm(a.subrange(lo, hi), b.subrange(lo, hi))
    ensures exists k in lo..hi { b[k] == a[idx] }
{
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    assert asub[idx - lo] == a[idx] by {};
    seq_perm_has(asub, bsub, idx - lo);
    assert forall q in 0..bsub.len() as int { bsub[q] == b[lo + q] } by {};
}

pub(package) lemma range_le_from_piv<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, mid: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= mid && mid < hi && hi <= s.len()
    requires range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(s, mid, mid + 1, hi)
    ensures range_le::<T, L>(s, lo, mid, mid, hi) && range_le::<T, L>(s, lo, mid + 1, mid + 1, hi)
{
    let mut a = lo;
    while a < mid
        invariant lo <= a && a <= mid
        invariant forall x in lo..a { forall y in mid..hi { !L::lt_spec(&s[y], &s[x]) } }
        decreases mid - a
    {
        let mut b = mid;
        while b < hi
            invariant mid <= b && b <= hi
            invariant forall y in mid..b { !L::lt_spec(&s[y], &s[a]) }
            decreases hi - b
        {
            if b == mid {
                less.lt_irrefl(&s[a]);
                if L::lt_spec(&s[mid], &s[a]) {
                    less.lt_trans(&s[a], &s[mid], &s[a]);
                }
            } else {
                if L::lt_spec(&s[b], &s[a]) {
                    less.lt_trans(&s[b], &s[a], &s[mid]);
                }
            }
            b += 1;
        }
        a += 1;
    }
    let mut b = mid + 1;
    while b < hi
        invariant mid + 1 <= b && b <= hi
        invariant forall y in mid + 1..b { !L::lt_spec(&s[y], &s[mid]) }
        decreases hi - b
    {
        b += 1;
    }
}

pub(package) lemma range_le_perm_left<T, L: SortLess<T>>(
    a: Seq<T>,
    b: Seq<T>,
    lo: int,
    hi: int,
    a0: int,
    a1: int,
    b0: int,
    b1: int,
)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    requires range_le::<T, L>(b, a0, a1, b0, b1)
    requires a0 <= lo && hi <= a1 && (hi <= b0 || b1 <= lo)
    ensures range_le::<T, L>(a, a0, a1, b0, b1)
{
    seq_eq_outside_perm_sub(a, b, lo, hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let mut i = a0;
    while i < a1
        invariant a0 <= i && i <= a1
        invariant forall x in a0..i { forall y in b0..b1 { !L::lt_spec(&a[y], &a[x]) } }
        decreases a1 - i
    {
        let mut j = b0;
        while j < b1
            invariant b0 <= j && j <= b1
            invariant forall y in b0..j { !L::lt_spec(&a[y], &a[i]) }
            decreases b1 - j
        {
            seq_eq_outside_at(a, b, lo, hi, j);
            if i < lo || i >= hi {
                seq_eq_outside_at(a, b, lo, hi, i);
            } else {
                assert asub[i - lo] == a[i] by {};
                seq_perm_has(asub, bsub, i - lo);
                assert exists q in 0..bsub.len() as int { bsub[q] == asub[i - lo] } by {};
                let mut k: int = 0;
                while k < hi - lo
                    invariant 0 <= k && k <= hi - lo
                    invariant forall q in 0..k { bsub[q] != a[i] || !L::lt_spec(&a[j], &a[i]) }
                    decreases hi - lo - k
                {
                    assert bsub[k] == b[lo + k] by {};
                    k += 1;
                }
            }
            j += 1;
        }
        i += 1;
    }
}

pub(package) lemma range_le_perm_right<T, L: SortLess<T>>(
    a: Seq<T>,
    b: Seq<T>,
    lo: int,
    hi: int,
    a0: int,
    a1: int,
    b0: int,
    b1: int,
)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    requires range_le::<T, L>(b, a0, a1, b0, b1)
    requires b0 <= lo && hi <= b1 && (hi <= a0 || a1 <= lo)
    ensures range_le::<T, L>(a, a0, a1, b0, b1)
{
    seq_eq_outside_perm_sub(a, b, lo, hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let mut i = a0;
    while i < a1
        invariant a0 <= i && i <= a1
        invariant forall x in a0..i { forall y in b0..b1 { !L::lt_spec(&a[y], &a[x]) } }
        decreases a1 - i
    {
        seq_eq_outside_at(a, b, lo, hi, i);
        let mut j = b0;
        while j < b1
            invariant b0 <= j && j <= b1
            invariant forall y in b0..j { !L::lt_spec(&a[y], &a[i]) }
            decreases b1 - j
        {
            if j < lo || j >= hi {
                seq_eq_outside_at(a, b, lo, hi, j);
            } else {
                assert asub[j - lo] == a[j] by {};
                seq_perm_has(asub, bsub, j - lo);
                assert exists q in 0..bsub.len() as int { bsub[q] == asub[j - lo] } by {};
                let mut k: int = 0;
                while k < hi - lo
                    invariant 0 <= k && k <= hi - lo
                    invariant forall q in 0..k { bsub[q] != a[j] || !L::lt_spec(&a[j], &a[i]) }
                    decreases hi - lo - k
                {
                    assert bsub[k] == b[lo + k] by {};
                    k += 1;
                }
            }
            j += 1;
        }
        i += 1;
    }
}

pub(package) lemma elem_le_range_perm<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, p: int, lo: int, hi: int)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    requires elem_le_range::<T, L>(b, p, lo, hi) && (p < lo || p >= hi)
    ensures elem_le_range::<T, L>(a, p, lo, hi)
{
    seq_eq_outside_at(a, b, lo, hi, p);
    seq_eq_outside_perm_sub(a, b, lo, hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let mut i = lo;
    while i < hi
        invariant lo <= i && i <= hi
        invariant forall q in lo..i { !L::lt_spec(&a[q], &a[p]) }
        decreases hi - i
    {
        assert asub[i - lo] == a[i] by {};
        seq_perm_has(asub, bsub, i - lo);
        assert exists q in 0..bsub.len() as int { bsub[q] == asub[i - lo] } by {};
        let mut k: int = 0;
        while k < hi - lo
            invariant 0 <= k && k <= hi - lo
            invariant forall q in 0..k { bsub[q] != a[i] || !L::lt_spec(&a[i], &a[p]) }
            decreases hi - lo - k
        {
            assert bsub[k] == b[lo + k] by {};
            k += 1;
        }
        i += 1;
    }
}

pub(package) lemma range_lt_elem_perm<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, p: int)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    requires range_lt_elem::<T, L>(b, lo, hi, p) && (p < lo || p >= hi)
    ensures range_lt_elem::<T, L>(a, lo, hi, p)
{
    seq_eq_outside_at(a, b, lo, hi, p);
    seq_eq_outside_perm_sub(a, b, lo, hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let mut i = lo;
    while i < hi
        invariant lo <= i && i <= hi
        invariant forall q in lo..i { L::lt_spec(&a[q], &a[p]) }
        decreases hi - i
    {
        assert asub[i - lo] == a[i] by {};
        seq_perm_has(asub, bsub, i - lo);
        assert exists q in 0..bsub.len() as int { bsub[q] == asub[i - lo] } by {};
        let mut k: int = 0;
        while k < hi - lo
            invariant 0 <= k && k <= hi - lo
            invariant forall q in 0..k { bsub[q] != a[i] || L::lt_spec(&a[i], &a[p]) }
            decreases hi - lo - k
        {
            assert bsub[k] == b[lo + k] by {};
            k += 1;
        }
        i += 1;
    }
}

lemma equal_prefix_equiv<T, L: SortLess<T>>(less: L, s: Seq<T>, p: int, lo: int, lo2: int, hi: int)
    requires L::ordered() && 0 <= p && p < lo && lo < lo2 && lo2 <= hi && hi <= s.len()
    requires elem_le_range::<T, L>(s, p, lo, hi) && !L::lt_spec(&s[p], &s[lo])
    requires forall q in lo..lo2 { !L::lt_spec(&s[lo], &s[q]) }
    ensures forall x in lo..lo2 { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
{
    let mut i = lo;
    while i < lo2
        invariant lo <= i && i <= lo2
        invariant forall x in lo..i { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
        decreases lo2 - i
    {
        less.lt_neg_trans(&s[i], &s[p], &s[lo]);
        i += 1;
    }
}

lemma equal_prefix_sorted<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, lo2: int)
    requires L::ordered() && 0 <= lo && lo < lo2 && lo2 <= s.len()
    requires forall x in lo..lo2 { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
    ensures seq_sorted_range::<T, L>(s, lo, lo2)
{
    let mut i2 = lo;
    while i2 < lo2 - 1
        invariant lo <= i2 && i2 <= lo2 - 1
        invariant forall q in lo..i2 { !L::lt_spec(&s[q + 1], &s[q]) }
        decreases lo2 - 1 - i2
    {
        less.lt_neg_trans(&s[i2 + 1], &s[lo], &s[i2]);
        i2 += 1;
    }
}

lemma equal_prefix_lt_trans<T, L: SortLess<T>>(less: L, a: &T, b: &T, c: &T)
    requires L::ordered() && !L::lt_spec(a, b) && !L::lt_spec(b, a) && L::lt_spec(b, c)
    ensures !L::lt_spec(c, a)
{
    if L::lt_spec(c, a) {
        less.lt_neg_trans(a, b, c);
        less.lt_trans(b, c, a);
    }
}

lemma equal_prefix_range_le<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, lo2: int, hi: int)
    requires L::ordered() && 0 <= lo && lo < lo2 && lo2 <= hi && hi <= s.len()
    requires forall x in lo..lo2 { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
    requires forall q in lo2..hi { L::lt_spec(&s[lo], &s[q]) }
    ensures range_le::<T, L>(s, lo, lo2, lo2, hi)
{
    let mut a = lo;
    while a < lo2
        invariant lo <= a && a <= lo2
        invariant forall x in lo..a { forall y in lo2..hi { !L::lt_spec(&s[y], &s[x]) } }
        decreases lo2 - a
    {
        let mut b = lo2;
        while b < hi
            invariant lo2 <= b && b <= hi
            invariant forall y in lo2..b { !L::lt_spec(&s[y], &s[a]) }
            decreases hi - b
        {
            equal_prefix_lt_trans::<T, L>(less, &s[a], &s[lo], &s[b]);
            b += 1;
        }
        a += 1;
    }
}

lemma equal_prefix_part_at<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, k: int, lo2: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= k && k < lo2 && lo2 <= hi && hi <= s.len()
    requires forall x in lo..lo2 { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
    requires range_le::<T, L>(s, lo, lo2, lo2, hi)
    ensures seq_partitioned_range::<T, L>(s, lo, k, hi)
{
    let mut x = lo;
    while x < k
        invariant lo <= x && x <= k
        invariant forall q in lo..x { !L::lt_spec(&s[k], &s[q]) }
        decreases k - x
    {
        less.lt_neg_trans(&s[k], &s[lo], &s[x]);
        x += 1;
    }
    let mut y = k + 1;
    while y < lo2
        invariant k + 1 <= y && y <= lo2
        invariant forall q in k + 1..y { !L::lt_spec(&s[q], &s[k]) }
        decreases lo2 - y
    {
        less.lt_neg_trans(&s[y], &s[lo], &s[k]);
        y += 1;
    }
}

pub(package) lemma equal_prefix_facts<T, L: SortLess<T>>(less: L, s: Seq<T>, p: int, lo: int, lo2: int, hi: int)
    requires L::ordered() && 0 <= p && p < lo && lo < lo2 && lo2 <= hi && hi <= s.len()
    requires elem_le_range::<T, L>(s, p, lo, hi)
    requires !L::lt_spec(&s[p], &s[lo])
    requires forall q in lo..lo2 { !L::lt_spec(&s[lo], &s[q]) }
    requires forall q in lo2..hi { L::lt_spec(&s[lo], &s[q]) }
    ensures seq_sorted_range::<T, L>(s, lo, lo2)
    ensures range_le::<T, L>(s, lo, lo2, lo2, hi)
    ensures elem_le_range::<T, L>(s, p, lo2, hi)
    ensures forall k in lo..lo2 { seq_partitioned_range::<T, L>(s, lo, k, hi) }
{
    equal_prefix_equiv::<T, L>(less, s, p, lo, lo2, hi);
    equal_prefix_sorted::<T, L>(less, s, lo, lo2);
    equal_prefix_range_le::<T, L>(less, s, lo, lo2, hi);
    let mut k = lo;
    while k < lo2
        invariant lo <= k && k <= lo2
        invariant forall c in lo..k { seq_partitioned_range::<T, L>(s, lo, c, hi) }
        decreases lo2 - k
    {
        equal_prefix_part_at::<T, L>(less, s, lo, k, lo2, hi);
        k += 1;
    }
}

pub(package) lemma partitioned_from_sorted<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, k: int, hi: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, lo, hi) && lo <= k && k < hi
    ensures seq_partitioned_range::<T, L>(s, lo, k, hi)
{
    let mut a = lo;
    while a < k
        invariant lo <= a && a <= k
        invariant forall q in lo..a { !L::lt_spec(&s[k], &s[q]) }
        decreases k - a
    {
        seq_sorted_range_pair::<T, L>(less, s, lo, hi, a, k);
        a += 1;
    }
    let mut b = k + 1;
    while b < hi
        invariant k + 1 <= b && b <= hi
        invariant forall q in k + 1..b { !L::lt_spec(&s[q], &s[k]) }
        decreases hi - b
    {
        seq_sorted_range_pair::<T, L>(less, s, lo, hi, k, b);
        b += 1;
    }
}

pub(package) lemma partitioned_from_piv<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, mid: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= mid && mid < hi && hi <= s.len()
    requires range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(s, mid, mid + 1, hi)
    ensures seq_partitioned_range::<T, L>(s, lo, mid, hi)
{
    let mut a = lo;
    while a < mid
        invariant lo <= a && a <= mid
        invariant forall q in lo..a { !L::lt_spec(&s[mid], &s[q]) }
        decreases mid - a
    {
        less.lt_irrefl(&s[a]);
        if L::lt_spec(&s[mid], &s[a]) {
            less.lt_trans(&s[a], &s[mid], &s[a]);
        }
        a += 1;
    }
}

pub(package) lemma partitioned_widen<T, L: SortLess<T>>(s: Seq<T>, lo0: int, lo: int, k: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= k && k < hi && hi <= hi0 && hi0 <= s.len()
    requires range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(s, lo, hi, hi, hi0)
    requires seq_partitioned_range::<T, L>(s, lo, k, hi)
    ensures seq_partitioned_range::<T, L>(s, lo0, k, hi0)
{}

pub(package) interface SortPred<T>: Copy {
    fn test(self: Self, x: &T) bool;
}

// `SlicePred<T>` adapter wrapping a user `fn(&T) bool` closure for partition-point / search routines.
pub(package) struct FnPred<P> {
    pub f: P,
}

extend<T, P: fn(&T) bool> FnPred<P> as SortPred<T> {
    @always_inline
    pub fn test(self: FnPred<P>, x: &T) bool {
        return self.f(x);
    }
}

pub(package) interface SortProbe<T>: Copy {
    fn probe(self: Self, e: &T) i32;
}

// `SliceProbe<T>` adapter wrapping a user `fn(&T) Ordering` comparator for `binary_search_by`.
pub(package) struct FnProbe<F> {
    pub f: F,
}

extend<T, F: fn(&T) i32> FnProbe<F> as SortProbe<T> {
    @always_inline
    pub fn probe(self: FnProbe<F>, e: &T) i32 {
        return self.f(e);
    }
}

// `SliceProbe<T>` adapter comparing extracted key `f(x)` against borrowed target `*key` for `binary_search_by_key`.
pub(package) struct KeyProbe<K, F> {
    pub key: *const K,
    pub f: F,
}

extend<T, K: Ord, F: fn(&T) K> KeyProbe<K, F> as SortProbe<T> {
    @always_inline
    pub fn probe(self: KeyProbe<K, F>, e: &T) i32 {
        return self.f(e).cmp(&unsafe self.key[0]);
    }
}

pub(package) interface SortSame<T>: Copy {
    fn same(self: Self, earlier: &T, later: &T) bool;
}

// `SliceSame<T>` adapter wrapping a user equivalence predicate `fn(&T, &T) bool` for dedup/chunking.
pub(package) struct FnSame<F> {
    pub f: F,
}

extend<T, F: fn(&T, &T) bool> FnSame<F> as SortSame<T> {
    @always_inline
    pub fn same(self: FnSame<F>, earlier: &T, later: &T) bool {
        return self.f(earlier, later);
    }
}

// `SliceSame<T>` adapter testing equality of projected keys `f(a) == f(b)` for key-based dedup/chunking.
pub(package) struct KeySame<K, F> {
    pub f: F,
}

extend<T, K: Eq, F: fn(&T) K> KeySame<K, F> as SortSame<T> {
    @always_inline
    pub fn same(self: KeySame<K, F>, earlier: &T, later: &T) bool {
        return self.f(earlier) == self.f(later);
    }
}
