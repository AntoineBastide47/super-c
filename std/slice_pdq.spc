// Unstable pattern-defeating quicksort, heapsort, and insertion sort.
import std::spec::seq as *;

pub(package) const fn slice_swap<T>(v: []mut T, i: usize, j: usize)
    requires i < v.len() && j < v.len()
    ensures v.view() == old(v.view()).update(i as int, old(v.view())[j as int]).update(
        j as int,
        old(v.view())[i as int],
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    unsafe {
        let t = v.ptr[i];
        v.ptr[i] = v.ptr[j];
        v.ptr[j] = t;
    }
    seq_perm_swap(s0, i as int, j as int);
}

pub(package) const fn seq_reverse_slice<T>(v: []mut T, lo: usize, hi: usize)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall k in lo as int..hi as int { v.view()[k] == old(v.view())[lo as int + hi as int - 1 - k] }
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    seq_perm_refl(v.view());
    if hi - lo < 2 {
        return;
    }
    ghost let s0 = v.view();
    let mut i = lo;
    let mut j = hi - 1;
    while i < j
        invariant lo <= i && i as int <= j as int + 1 && j < hi
        invariant i as int + j as int == lo as int + hi as int - 1
        invariant v.view().len() == s0.len()
        invariant v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(hi as int)
        invariant forall k in lo as int..i as int { v.view()[k] == s0[lo as int + hi as int - 1 - k] }
        invariant forall k in j as int + 1..hi as int { v.view()[k] == s0[lo as int + hi as int - 1 - k] }
        invariant forall k in i as int..j as int + 1 { v.view()[k] == s0[k] }
        invariant seq_perm(v.view(), s0)
        decreases j as int + 1 - i as int
    {
        ghost let sb = v.view();
        slice_swap(v, i, j);
        seq_perm_trans(v.view(), sb, s0);
        i += 1;
        j -= 1;
    }
}

lemma perm_eq_step_cf<T>(s: Seq<T>, sb: Seq<T>, s0: Seq<T>, lo1: int, hi1: int, lo0: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo1 && lo1 <= hi1 && hi1 <= hi0 && hi0 <= s0.len()
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, lo1, hi1) && seq_eq_outside(sb, s0, lo0, hi0)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
{
    if cell_free::<T>() {
        seq_perm_trans(s, sb, s0);
        seq_eq_outside_widen(s, sb, lo1, hi1, lo0, hi0);
        seq_eq_outside_trans(s, sb, s0, lo0, hi0);
    }
}

lemma swap_eq_step_cf<T>(s: Seq<T>, sb: Seq<T>, s0: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires 0 <= lo && lo <= i && i < hi && lo <= j && j < hi && hi <= s0.len()
    requires cell_free::<T>() ==> s == sb.update(i, sb[j]).update(j, sb[i])
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo, hi)
{
    if cell_free::<T>() {
        seq_perm_trans(s, sb, s0);
        seq_eq_outside_swap(sb, s, lo, hi, i, j);
        seq_eq_outside_trans(s, sb, s0, lo, hi);
    }
}

pub(package) lemma swap_eq_outside_cf<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires 0 <= lo && lo <= i && i < hi && lo <= j && j < hi && hi <= a.len()
    requires cell_free::<T>() ==> b == a.update(i, a[j]).update(j, a[i])
    ensures cell_free::<T>() ==> seq_eq_outside(b, a, lo, hi)
{
    if cell_free::<T>() {
        seq_eq_outside_swap(a, b, lo, hi, i, j);
    }
}

lemma eq_outside_at_cf<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, k: int)
    requires cell_free::<T>() ==> seq_eq_outside(a, b, lo, hi) && 0 <= k && k < a.len() && (k < lo || k >= hi)
    ensures cell_free::<T>() ==> a[k] == b[k]
{
    if cell_free::<T>() {
        seq_eq_outside_at(a, b, lo, hi, k);
    }
}

lemma sorted_disjoint_cf<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, mlo: int, mhi: int, slo: int, shi: int)
    requires shi <= mlo || mhi <= slo
    requires cell_free::<T>() && L::ordered() ==> seq_eq_outside(a, b, mlo, mhi) && seq_sorted_range::<T, L>(
        b,
        slo,
        shi,
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(a, slo, shi)
{
    if cell_free::<T>() && L::ordered() {
        seq_sorted_range_disjoint::<T, L>(a, b, mlo, mhi, slo, shi);
    }
}

lemma insert_tail_shift_cf<T>(sb: Seq<T>, s0: Seq<T>, tmp: T, lo: int, j: int, i: int)
    requires 0 <= lo && lo <= j && j < i && i < sb.len() && s0.len() == sb.len()
    requires cell_free::<T>() ==> seq_perm(sb.update(j + 1, tmp), s0)
    requires cell_free::<T>() ==> seq_eq_outside(sb.update(j + 1, tmp), s0, lo, i + 1)
    ensures cell_free::<T>() ==> seq_perm(sb.update(j + 1, sb[j]).update(j, tmp), s0)
    ensures cell_free::<T>() ==> seq_eq_outside(sb.update(j + 1, sb[j]).update(j, tmp), s0, lo, i + 1)
{
    if cell_free::<T>() {
        perm_swap_step_cf(sb, s0, tmp, j + 1, j);
        seq_eq_outside_update(sb.update(j + 1, tmp), s0, lo, i + 1, j + 1, sb[j]);
        assert sb.update(j + 1, tmp).update(j + 1, sb[j]) == sb.update(j + 1, sb[j]) by {
            assert forall k in 0..sb.len() as int {
                sb.update(j + 1, tmp).update(j + 1, sb[j])[k] == sb.update(j + 1, sb[j])[k]
            } by {};
        };
        seq_eq_outside_update(sb.update(j + 1, sb[j]), s0, lo, i + 1, j, tmp);
    }
}

lemma insert_head_shift_cf<T>(sb: Seq<T>, s0: Seq<T>, tmp: T, lo: int, j: int, hi: int)
    requires 0 <= lo && lo < j && j < hi && hi <= sb.len() && s0.len() == sb.len()
    requires cell_free::<T>() ==> seq_perm(sb.update(j - 1, tmp), s0)
    requires cell_free::<T>() ==> seq_eq_outside(sb.update(j - 1, tmp), s0, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(sb.update(j - 1, sb[j]).update(j, tmp), s0)
    ensures cell_free::<T>() ==> seq_eq_outside(sb.update(j - 1, sb[j]).update(j, tmp), s0, lo, hi)
{
    if cell_free::<T>() {
        perm_swap_step_cf(sb, s0, tmp, j - 1, j);
        seq_eq_outside_update(sb.update(j - 1, tmp), s0, lo, hi, j - 1, sb[j]);
        assert sb.update(j - 1, tmp).update(j - 1, sb[j]) == sb.update(j - 1, sb[j]) by {
            assert forall k in 0..sb.len() as int {
                sb.update(j - 1, tmp).update(j - 1, sb[j])[k] == sb.update(j - 1, sb[j])[k]
            } by {};
        };
        seq_eq_outside_update(sb.update(j - 1, sb[j]), s0, lo, hi, j, tmp);
    }
}

lemma insert_tail_end_cf<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, j: int, i: int)
    requires 0 <= lo && lo <= j && j < i && i < s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> seq_perm(s1, s0) && seq_eq_outside(s1, s0, lo, i + 1)
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, lo, i) ==> forall q in lo..j {
        s1[q] == s0[q]
    } && s1[j] == s0[i] && forall q in j + 1..i + 1 { s1[q] == s0[q - 1] } && forall q in j..i {
        L::lt_spec(&s0[i], &s0[q])
    } && (j == lo || !L::lt_spec(&s1[j], &s1[j - 1]))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, lo, i) ==> seq_sorted_range::<T, L>(
        s1,
        lo,
        i + 1,
    ) && seq_stable_less::<T, L>(s1, s0)
{
    if cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, lo, i) {
        insert_tail_sorted::<T, L>(less, s0, s1, lo, j, i);
        seq_stable_less_insert_tail::<T, L>(less, s0, s1, lo, j, i);
    }
}

pub(package) fn sort_insert_tail<T, L: SortLess<T>>(v: []mut T, lo: usize, i: usize, less: L)
    requires lo < i && i < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, i as int + 1)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), lo as int, i as int) ==> seq_sorted_range::<
        T,
        L
    >(v.view(), lo as int, i as int + 1) && seq_stable_less::<T, L>(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    ghost let pre_sorted = L::ordered() && seq_sorted_range::<T, L>(s0, lo as int, i as int);
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, i as int + 1);
    seq_stable_less_refl::<T, L>(s0);
    unsafe {
        if !less.lt(&v.ptr[i], &v.ptr[i - 1]) {
            assert cell_free::<T>() && pre_sorted ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int + 1) by {
                if cell_free::<T>() && pre_sorted {
                    seq_sorted_range_step::<T, L>(v.view(), lo as int, i as int);
                }
            };
            return;
        }
        let tmp = v.ptr[i];
        let mut j = i;
        ghost let sb0 = v.view();
        assert cell_free::<T>() ==> sb0.update(i as int, tmp) == s0 by {};
        v.ptr[j] = v.ptr[j - 1];
        j -= 1;
        insert_tail_shift_cf(sb0, s0, tmp, lo as int, j as int, i as int);
        while j > lo && less.lt(&tmp, &v.ptr[j - 1])
            invariant lo <= j && j < i && i < v.len()
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view().update(j as int, tmp), s0, lo as int, i as int + 1)
            invariant cell_free::<T>() ==> seq_perm(v.view().update(j as int, tmp), s0)
            invariant cell_free::<T>() ==> forall q in lo as int..j as int { v.view()[q] == s0[q] }
            invariant cell_free::<T>() ==> forall q in j as int + 1..i as int + 1 { v.view()[q] == s0[q - 1] }
            invariant cell_free::<T>() && pre_sorted ==> forall q in j as int..i as int { L::lt_spec(&tmp, &s0[q]) }
            decreases j as int - lo as int
        {
            ghost let sb = v.view();
            v.ptr[j] = v.ptr[j - 1];
            j -= 1;
            insert_tail_shift_cf(sb, s0, tmp, lo as int, j as int, i as int);
        }
        ghost let sb_end = v.view();
        v.ptr[j] = tmp;
        assert cell_free::<T>() ==> v.view() == sb_end.update(j as int, tmp) by {};
        insert_tail_end_cf::<T, L>(less, s0, v.view(), lo as int, j as int, i as int);
    }
}

lemma insert_tail_sorted<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, j: int, i: int)
    requires L::ordered() && 0 <= lo && lo <= j && j < i && i < s0.len() && s1.len() == s0.len()
    requires seq_sorted_range::<T, L>(s0, lo, i)
    requires forall q in lo..j { s1[q] == s0[q] }
    requires forall q in j + 1..i + 1 { s1[q] == s0[q - 1] }
    requires L::lt_spec(&s1[j], &s1[j + 1])
    requires j == lo || !L::lt_spec(&s1[j], &s1[j - 1])
    ensures seq_sorted_range::<T, L>(s1, lo, i + 1)
{
    let mut q = lo;
    while q < i
        invariant lo <= q && q <= i
        invariant forall k in lo..q { !L::lt_spec(&s1[k + 1], &s1[k]) }
        decreases i - q
    {
        if q == j {
            less.lt_irrefl(&s1[j]);
            if L::lt_spec(&s1[j + 1], &s1[j]) {
                less.lt_trans(&s1[j], &s1[j + 1], &s1[j]);
            }
        } else if q > j {
            assert s1[q] == s0[q - 1] && s1[q + 1] == s0[q] by {};
        } else if q + 1 < j {
            assert s1[q] == s0[q] && s1[q + 1] == s0[q + 1] by {};
        }
        q += 1;
    }
}

fn sort_insert_head<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    unsafe {
        if hi - lo < 2 || !less.lt(&v.ptr[lo + 1], &v.ptr[lo]) {
            return;
        }
        let tmp = v.ptr[lo];
        ghost let sb0 = v.view();
        assert cell_free::<T>() ==> sb0.update(lo as int, tmp) == s0 by {};
        v.ptr[lo] = v.ptr[lo + 1];
        let mut j = lo + 1;
        insert_head_shift_cf(sb0, s0, tmp, lo as int, j as int, hi as int);
        while j + 1 < hi && less.lt(&v.ptr[j + 1], &tmp)
            invariant lo < j && j < hi && hi <= v.len()
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view().update(j as int, tmp), s0, lo as int, hi as int)
            invariant cell_free::<T>() ==> seq_perm(v.view().update(j as int, tmp), s0)
            decreases hi as int - j as int
        {
            ghost let sb = v.view();
            v.ptr[j] = v.ptr[j + 1];
            j += 1;
            insert_head_shift_cf(sb, s0, tmp, lo as int, j as int, hi as int);
        }
        ghost let sb_end = v.view();
        v.ptr[j] = tmp;
        assert cell_free::<T>() ==> v.view() == sb_end.update(j as int, tmp) by {};
    }
}

pub(package) fn sort_insertion<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_stable_less_refl::<T, L>(s0);
    if hi - lo < 2 {
        seq_sorted_range_small::<T, L>(s0, lo as int, hi as int);
        return;
    }
    let mut i = lo + 1;
    seq_sorted_range_small::<T, L>(s0, lo as int, i as int);
    while i < hi
        invariant lo < i && i <= hi && hi <= v.len()
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int)
        invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0)
        decreases hi as int - i as int
    {
        ghost let sb = v.view();
        sort_insert_tail(v, lo, i, less);
        perm_eq_step_cf(v.view(), sb, s0, lo as int, i as int + 1, lo as int, hi as int);
        seq_stable_less_trans_cf::<T, L>(v.view(), sb, s0);
        i += 1;
    }
}

pub(package) fn heap_sift_down<T, L: SortLess<T>>(v: []mut T, n: usize, root: usize, less: L)
    requires n <= v.len() && root < n
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in n as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && heap_from::<T, L>(old(v.view()), root as int + 1, n as int) ==> heap_from::<
        T,
        L
    >(v.view(), root as int, n as int)
    panics if true
{
    ghost let s0 = v.view();
    ghost let pre_heap = L::ordered() && heap_from::<T, L>(s0, root as int + 1, n as int);
    let mut i = root;
    unsafe {
        let x = v.ptr[root];
        assert v.view().update(i as int, x) == s0 by {};
        seq_perm_refl(s0);
        let half = n / 2;
        while i < half
            invariant root <= i && i < n && is_desc(root as int, i as int)
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> forall k in n as int..s0.len() as int { v.view()[k] == s0[k] }
            invariant cell_free::<T>() ==> seq_perm(v.view().update(i as int, x), s0)
            invariant cell_free::<T>() && pre_heap ==> i == root ==> heap_from::<T, L>(
                v.view(),
                root as int + 1,
                n as int,
            )
            invariant cell_free::<T>() && pre_heap ==> i > root ==> heap_from::<T, L>(v.view(), root as int, n as int)
            decreases n as int - i as int
        {
            let mut c = 2 * i + 1;
            if c + 1 < n && less.lt(&v.ptr[c], &v.ptr[c + 1]) {
                c += 1;
            }
            ghost let sb = v.view();
            v.ptr[i] = v.ptr[c];
            perm_swap_step_cf(sb, s0, x, i as int, c as int);
            assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), root as int, n as int) by {
                if cell_free::<T>() && pre_heap {
                    heap_down_step(less, sb, root as int, n as int, i as int, c as int);
                }
            };
            assert (c as int - 1) / 2 == i as int && is_desc(root as int, c as int) by {};
            i = c;
        }
        assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), root as int, n as int) by {
            if cell_free::<T>() && pre_heap && i == root {
                assert 2 * root as int + 1 >= n as int by {};
            }
        };
        while i > root
            invariant root <= i && i < n && is_desc(root as int, i as int)
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> forall k in n as int..s0.len() as int { v.view()[k] == s0[k] }
            invariant cell_free::<T>() ==> seq_perm(v.view().update(i as int, x), s0)
            invariant cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), root as int, n as int)
            invariant cell_free::<T>() && pre_heap ==> 2 * i as int + 1 < n as int ==> !L::lt_spec(
                &x,
                &v.view()[2 * i as int + 1],
            )
            invariant cell_free::<T>() && pre_heap ==> 2 * i as int + 2 < n as int ==> !L::lt_spec(
                &x,
                &v.view()[2 * i as int + 2],
            )
            decreases i as int
        {
            let parent = (i - 1) / 2;
            if !less.lt(&v.ptr[parent], &x) {
                break;
            }
            ghost let sb = v.view();
            v.ptr[i] = v.ptr[parent];
            perm_swap_step_cf(sb, s0, x, i as int, parent as int);

            assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), root as int, n as int) && (2 * parent as int + 1 < n as int ==> !L::lt_spec(
                &x,
                &v.view()[2 * parent as int + 1],
            )) && (2 * parent as int + 2 < n as int ==> !L::lt_spec(&x, &v.view()[2 * parent as int + 2])) by {
                if cell_free::<T>() && pre_heap {
                    heap_up_step(less, sb, x, root as int, n as int, i as int, parent as int);
                }
            };
            i = parent;
        }
        ghost let sb = v.view();
        v.ptr[i] = x;
        heap_place_cf::<T, L>(sb, v.view()[i as int], root as int, n as int, i as int);
    }
}

pub(package) fn heap_sift_up<T, L: SortLess<T>>(v: []mut T, i0: usize, less: L)
    requires i0 < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in i0 as int + 1..old(v.view()).len() as int {
        v.view()[k] == old(v.view())[k]
    }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(old(v.view()), i0 as int) ==> seq_heap_less::<
        T,
        L
    >(v.view(), i0 as int + 1)
    panics if true
{
    ghost let s0 = v.view();
    ghost let n = i0 as int + 1;
    ghost let pre_heap = L::ordered() && seq_heap_less::<T, L>(s0, i0 as int);
    assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(s0, 0, i0 as int) by {
        if cell_free::<T>() && pre_heap {
            heap_less_to_from::<T, L>(s0, i0 as int);
        }
    };
    unsafe {
        let x = v.ptr[i0];
        let mut i = i0;
        assert v.view().update(i as int, x) == s0 by {};
        seq_perm_refl(s0);
        while i > 0
            invariant i <= i0
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> forall k in n..s0.len() as int { v.view()[k] == s0[k] }
            invariant cell_free::<T>() ==> seq_perm(v.view().update(i as int, x), s0)
            invariant cell_free::<T>() && pre_heap ==> i == i0 ==> heap_from::<T, L>(v.view(), 0, i0 as int)
            invariant cell_free::<T>() && pre_heap ==> i < i0 ==> heap_from::<T, L>(v.view(), 0, n)
            invariant cell_free::<T>() && pre_heap ==> 2 * i as int + 1 < n ==> !L::lt_spec(
                &x,
                &v.view()[2 * i as int + 1],
            )
            invariant cell_free::<T>() && pre_heap ==> 2 * i as int + 2 < n ==> !L::lt_spec(
                &x,
                &v.view()[2 * i as int + 2],
            )
            decreases i as int
        {
            let parent = (i - 1) / 2;
            if !less.lt(&v.ptr[parent], &x) {
                break;
            }
            ghost let sb = v.view();
            v.ptr[i] = v.ptr[parent];
            perm_swap_step_cf(sb, s0, x, i as int, parent as int);

            assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), 0, n) && (2 * parent as int + 1 < n ==> !L::lt_spec(
                &x,
                &v.view()[2 * parent as int + 1],
            )) && (2 * parent as int + 2 < n ==> !L::lt_spec(&x, &v.view()[2 * parent as int + 2])) by {
                if cell_free::<T>() && pre_heap {
                    if i == i0 {
                        heap_up_first(less, sb, x, i0 as int, parent as int);
                    } else {
                        heap_up_step(less, sb, x, 0, n, i as int, parent as int);
                    }
                }
            };
            i = parent;
        }
        ghost let sb = v.view();
        v.ptr[i] = x;
        heap_place_up_cf::<T, L>(sb, v.view()[i as int], i0 as int, i as int);
    }
}

pub(package) fn heap_make<T, L: SortLess<T>>(v: []mut T, n: usize, less: L)
    requires n <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in n as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_heap_less::<T, L>(v.view(), n as int)
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    let mut i = n / 2;
    while i > 0
        invariant i <= n / 2
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> forall k in n as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> heap_from::<T, L>(v.view(), i as int, n as int)
        decreases i as int
    {
        i -= 1;
        ghost let sb = v.view();
        heap_sift_down(v, n, i, less);
        perm_trans_cf(v.view(), sb, s0);
    }
    assert cell_free::<T>() && L::ordered() ==> seq_heap_less::<T, L>(v.view(), n as int) by {
        if cell_free::<T>() && L::ordered() {
            heap_from_to_less::<T, L>(v.view(), n as int);
        }
    };
}

pub(package) fn heap_pop<T, L: SortLess<T>>(v: []mut T, n: usize, less: L)
    requires n <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in n as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && n >= 1 && seq_heap_less::<T, L>(old(v.view()), n as int) ==> v.view()[n as int - 1] == old(v.view())[0] && seq_heap_less::<
        T,
        L
    >(v.view(), n as int - 1) && forall k in 0..n as int - 1 { !L::lt_spec(&v.view()[n as int - 1], &v.view()[k]) }
    panics if true
{
    seq_perm_refl(v.view());
    if n < 2 {
        return;
    }
    ghost let s0 = v.view();
    slice_swap(v, 0, n - 1);
    ghost let s1 = v.view();
    assert forall k in n as int..s0.len() as int { s1[k] == s0[k] } by {};

    assert cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(s0, n as int) ==> heap_from::<T, L>(
        s1,
        1,
        n as int - 1,
    ) by {
        if cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(s0, n as int) {
            heap_pop_init_from::<T, L>(s0, s1, n as int);
        }
    };
    heap_sift_down(v, n - 1, 0, less);
    perm_trans_cf(v.view(), s1, s0);

    assert cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(s0, n as int) ==> seq_heap_less::<T, L>(
        v.view(),
        n as int - 1,
    ) && forall k in 0..n as int - 1 { !L::lt_spec(&v.view()[n as int - 1], &v.view()[k]) } by {
        if cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(s0, n as int) {
            heap_from_to_less::<T, L>(v.view(), n as int - 1);
            heap_pop_bound(less, s0, s1, v.view(), n as int);
        }
    };
}

pub(package) fn heap_sort<T, L: SortLess<T>>(v: []mut T, n: usize, less: L)
    requires n <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in n as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(old(v.view()), n as int) ==> seq_sorted_less::<
        T,
        L
    >(v.view().take(n as int))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    ghost let pre_heap = L::ordered() && seq_heap_less::<T, L>(s0, n as int);
    let mut end = n;
    while end > 1
        invariant end <= n
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> forall k in n as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && pre_heap ==> seq_heap_less::<T, L>(v.view(), end as int)
        invariant cell_free::<T>() && pre_heap ==> seq_sorted_less::<T, L>(v.view().subrange(end as int, n as int))
        invariant cell_free::<T>() && pre_heap ==> forall a in 0..end as int {
            forall b in end as int..n as int { !L::lt_spec(&v.view()[b], &v.view()[a]) }
        }
        decreases end as int
    {
        ghost let sb = v.view();
        heap_pop(v, end, less);
        perm_trans_cf(v.view(), sb, s0);

        assert cell_free::<T>() && pre_heap ==> seq_sorted_less::<T, L>(v.view().subrange(end as int - 1, n as int)) && forall a in 0..end as int - 1 {
            forall b in end as int - 1..n as int { !L::lt_spec(&v.view()[b], &v.view()[a]) }
        } by {
            if cell_free::<T>() && pre_heap {
                heap_sort_step::<T, L>(sb, v.view(), end as int, n as int);
            }
        };
        end -= 1;
    }
    assert cell_free::<T>() && pre_heap ==> seq_sorted_less::<T, L>(v.view().take(n as int)) by {
        if cell_free::<T>() && pre_heap {
            heap_sort_finish::<T, L>(v.view(), end as int, n as int);
        }
    };
}

fn sort_order3<T, L: SortLess<T>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    a: &mut usize,
    b: &mut usize,
    c: &mut usize,
    swaps: &mut usize,
    less: L,
)
    requires lo <= hi && hi <= v.len() && lo <= *a && *a < hi && lo <= *b && *b < hi && lo <= *c && *c < hi
    requires *swaps <= usize::MAX - 3
    ensures lo <= *a && *a < hi && lo <= *b && *b < hi && lo <= *c && *c < hi
    ensures *swaps <= old(*swaps) + 3
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    if less.lt(&unsafe v.ptr[*b], &unsafe v.ptr[*a]) {
        let t = *a;
        *a = *b;
        *b = t;
        *swaps += 1;
    }
    if less.lt(&unsafe v.ptr[*c], &unsafe v.ptr[*b]) {
        let t = *b;
        *b = *c;
        *c = t;
        *swaps += 1;
    }
    if less.lt(&unsafe v.ptr[*b], &unsafe v.ptr[*a]) {
        let t = *a;
        *a = *b;
        *b = t;
        *swaps += 1;
    }
}

pub(package) fn sort_choose_pivot<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L) (usize, usize)
    requires lo < hi && hi <= v.len()
    ensures |r| lo <= r.0 && r.0 < hi && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    let n = hi - lo;
    let q = n / 4;
    let mut a = lo + q;
    let mut b = lo + q * 2;
    let mut c = lo + q * 3;
    let mut swaps: usize = 0;
    if n >= 8 {
        if n >= SORT_NINTHER_MIN {
            let mut l1 = a - 1;
            let mut h1 = a + 1;
            sort_order3(v, lo, hi, &mut l1, &mut a, &mut h1, &mut swaps, less);
            l1 = b - 1;
            h1 = b + 1;
            sort_order3(v, lo, hi, &mut l1, &mut b, &mut h1, &mut swaps, less);
            l1 = c - 1;
            h1 = c + 1;
            sort_order3(v, lo, hi, &mut l1, &mut c, &mut h1, &mut swaps, less);
        }
        sort_order3(v, lo, hi, &mut a, &mut b, &mut c, &mut swaps, less);
    }
    return (b, swaps);
}

@cold
@noinline
pub(package) const fn sort_break_patterns<T>(v: []mut T, lo: usize, hi: usize)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi - lo;
    if n < 8 {
        return;
    }
    let mut seed = n as u64;
    let mut mask: usize = 1;
    while mask < n && mask <= usize::MAX / 2
        invariant mask >= 1
        decreases usize::MAX as int - mask as int
    {
        mask = mask << 1;
    }
    mask = if mask >= n {
        mask - 1
    } else {
        usize::MAX
    };
    let pos = lo + n / 4 * 2;
    let mut i: usize = 0;
    while i < 3
        invariant i <= 3 && v.view().len() == s0.len()
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(v.view(), s0)
        decreases 3 - i as int
    {
        seed = seed ^ seed << 13;
        seed = seed ^ seed >> 7;
        seed = seed ^ seed << 17;
        let mut other = seed as usize & mask;
        if other >= n {
            other = other % n;
        }
        ghost let sb = v.view();
        slice_swap(v, pos - 1 + i, lo + other);
        seq_perm_trans(v.view(), sb, s0);
        seq_eq_outside_swap(sb, v.view(), lo as int, hi as int, (pos - 1 + i) as int, (lo + other) as int);
        seq_eq_outside_trans(v.view(), sb, s0, lo as int, hi as int);
        i += 1;
    }
}

@cold
@noinline
pub(package) fn sort_partial_insertion<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L) bool
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures |r| r && cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int)
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi - lo;
    if n < 2 {
        seq_sorted_range_small::<T, L>(s0, lo as int, hi as int);
        return true;
    }
    let mut i = lo + 1;
    seq_sorted_range_small::<T, L>(s0, lo as int, i as int);
    let mut step: usize = 0;
    while step < SORT_PARTIAL_STEPS
        invariant step <= SORT_PARTIAL_STEPS && lo < i && i <= hi
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int)
        decreases SORT_PARTIAL_STEPS as int - step as int
    {
        while i < hi && !less.lt(&unsafe v.ptr[i], &unsafe v.ptr[i - 1])
            invariant lo < i && i <= hi && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int)
            decreases hi as int - i as int
        {
            assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int + 1) by {
                if cell_free::<T>() && L::ordered() {
                    seq_sorted_range_step::<T, L>(v.view(), lo as int, i as int);
                }
            };
            i += 1;
        }
        if i == hi {
            return true;
        }
        if n < SORT_PARTIAL_SHIFT_MIN {
            return false;
        }
        ghost let sb0 = v.view();
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb0, lo as int, i as int - 1) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_sub::<T, L>(sb0, lo as int, i as int, lo as int, i as int - 1);
            }
        };
        slice_swap(v, i - 1, i);
        swap_eq_step_cf(v.view(), sb0, s0, lo as int, hi as int, i as int - 1, i as int);
        swap_eq_outside_cf(sb0, v.view(), i as int - 1, hi as int, i as int - 1, i as int);
        sorted_disjoint_cf::<T, L>(v.view(), sb0, i as int - 1, hi as int, lo as int, i as int - 1);
        if i - lo >= 2 {
            ghost let sb1 = v.view();
            sort_insert_tail(v, lo, i - 1, less);
            perm_eq_step_cf(v.view(), sb1, s0, lo as int, i as int, lo as int, hi as int);
        } else {
            seq_sorted_range_small::<T, L>(v.view(), lo as int, i as int);
        }
        ghost let sb2 = v.view();
        sort_insert_head(v, i, hi, less);
        perm_eq_step_cf(v.view(), sb2, s0, i as int, hi as int, lo as int, hi as int);
        sorted_disjoint_cf::<T, L>(v.view(), sb2, i as int, hi as int, lo as int, i as int);
        step += 1;
    }
    return false;
}

pub(package) lemma lomuto_step_perm<T>(sb: Seq<T>, sn: Seq<T>, s0: Seq<T>, lo: int, hi: int, lt: int, i: int, first: T)
    requires 0 <= lo && lo <= lt && lt < i && i < hi && hi <= sb.len() && sn.len() == sb.len() && s0.len() == sb.len()
    requires seq_perm(sb.update(i - 1, first), s0)
    requires seq_eq_outside(sb.update(i - 1, first), s0, lo, hi)
    requires sn == sb.update(i - 1, sb[lt]).update(lt, sb[i])
    ensures seq_perm(sn.update(i, first), s0)
    ensures seq_eq_outside(sn.update(i, first), s0, lo, hi)
{
    let cur = sb.update(i - 1, first);
    let nxt = sn.update(i, first);
    if lt == i - 1 {
        let s1 = cur.update(i - 1, cur[i]).update(i, cur[i - 1]);
        assert nxt == s1 by {
            assert nxt.len() == s1.len() by {};
            assert forall k in 0..nxt.len() as int { nxt[k] == s1[k] } by {};
        };
        seq_perm_swap(cur, i - 1, i);
        seq_perm_trans(nxt, cur, s0);
        seq_eq_outside_swap(cur, nxt, lo, hi, i - 1, i);
        seq_eq_outside_trans(nxt, cur, s0, lo, hi);
    } else {
        let s1 = cur.update(i - 1, cur[i]).update(i, cur[i - 1]);
        let s2 = s1.update(lt, s1[i - 1]).update(i - 1, s1[lt]);
        assert nxt == s2 by {
            assert nxt.len() == s2.len() by {};
            assert forall k in 0..nxt.len() as int { nxt[k] == s2[k] } by {};
        };
        seq_perm_swap(cur, i - 1, i);
        seq_perm_swap(s1, lt, i - 1);
        seq_perm_trans(s2, s1, cur);
        seq_perm_trans(nxt, cur, s0);
        seq_eq_outside_swap(cur, s1, lo, hi, i - 1, i);
        seq_eq_outside_swap(s1, s2, lo, hi, lt, i - 1);
        seq_eq_outside_trans(s2, s1, cur, lo, hi);
        seq_eq_outside_trans(nxt, cur, s0, lo, hi);
    }
}

pub(package) lemma lomuto_end_perm<T>(sb: Seq<T>, sn: Seq<T>, s0: Seq<T>, lo: int, hi: int, lt: int, first: T)
    requires 0 <= lo && lo <= lt && lt < hi && hi <= sb.len() && sn.len() == sb.len() && s0.len() == sb.len()
    requires seq_perm(sb.update(hi - 1, first), s0)
    requires seq_eq_outside(sb.update(hi - 1, first), s0, lo, hi)
    requires sn == sb.update(hi - 1, sb[lt]).update(lt, first)
    ensures seq_perm(sn, s0)
    ensures seq_eq_outside(sn, s0, lo, hi)
{
    let cur = sb.update(hi - 1, first);
    let s1 = cur.update(hi - 1, cur[lt]).update(lt, cur[hi - 1]);
    assert sn == s1 by {
        assert sn.len() == s1.len() by {};
        assert forall k in 0..sn.len() as int { sn[k] == s1[k] } by {};
    };
    seq_perm_swap(cur, hi - 1, lt);
    seq_perm_trans(sn, cur, s0);
    seq_eq_outside_swap(cur, sn, lo, hi, hi - 1, lt);
    seq_eq_outside_trans(sn, cur, s0, lo, hi);
}

fn part_lomuto_pivot<T, P: SortPivotPred<T>>(v: []mut T, lo: usize, hi: usize, piv: usize, pred: P) usize
    requires lo <= hi && hi <= v.len() && piv < v.len() && (piv < lo || piv >= hi)
    ensures |r| r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && P::pure() ==> forall q in lo as int..lo as int + r as int {
        P::holds(&v.view()[q], &old(v.view())[piv as int])
    }
    ensures |r| cell_free::<T>() && P::pure() ==> forall q in lo as int + r as int..hi as int {
        !P::holds(&v.view()[q], &old(v.view())[piv as int])
    }
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    if lo == hi {
        return 0;
    }
    unsafe {
        let first = v.ptr[lo];
        assert v.view().update(lo as int, first) == s0 by {};
        let mut lt = lo;
        let mut i = lo + 1;
        while i < hi
            invariant lo <= lt && lt < i && i <= hi && hi <= v.len()
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(
                v.view().update(i as int - 1, first),
                s0,
                lo as int,
                hi as int,
            )
            invariant cell_free::<T>() ==> seq_perm(v.view().update(i as int - 1, first), s0)
            invariant cell_free::<T>() ==> v.view()[piv as int] == s0[piv as int]
            invariant cell_free::<T>() && P::pure() ==> forall q in lo as int..lt as int {
                P::holds(&v.view()[q], &s0[piv as int])
            }
            invariant cell_free::<T>() && P::pure() ==> forall q in lt as int..i as int - 1 {
                !P::holds(&v.view()[q], &s0[piv as int])
            }
            decreases hi as int - i as int
        {
            let is_left = pred.test(&v.ptr[i], &v.ptr[piv]);
            ghost let sb = v.view();
            v.ptr[i - 1] = v.ptr[lt];
            v.ptr[lt] = v.ptr[i];

            assert cell_free::<T>() ==> seq_perm(v.view().update(i as int, first), s0) && seq_eq_outside(
                v.view().update(i as int, first),
                s0,
                lo as int,
                hi as int,
            ) by {
                if cell_free::<T>() {
                    lomuto_step_perm(sb, v.view(), s0, lo as int, hi as int, lt as int, i as int, first);
                    seq_eq_outside_at(v.view().update(i as int, first), s0, lo as int, hi as int, piv as int);
                }
            };
            lt += is_left as usize;
            i += 1;
        }
        let is_left = pred.test(&first, &v.ptr[piv]);
        ghost let sb_end = v.view();
        v.ptr[hi - 1] = v.ptr[lt];
        v.ptr[lt] = first;
        assert cell_free::<T>() ==> seq_perm(v.view(), s0) && seq_eq_outside(v.view(), s0, lo as int, hi as int) by {
            if cell_free::<T>() {
                lomuto_end_perm(sb_end, v.view(), s0, lo as int, hi as int, lt as int, first);
            }
        };
        lt += is_left as usize;
        return lt - lo;
    }
}

fn part_hoare_pivot<T, P: SortPivotPred<T>>(v: []mut T, lo: usize, hi: usize, piv: usize, pred: P) usize
    requires lo <= hi && hi <= v.len() && piv < v.len() && (piv < lo || piv >= hi)
    ensures |r| r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && P::pure() ==> forall q in lo as int..lo as int + r as int {
        P::holds(&v.view()[q], &old(v.view())[piv as int])
    }
    ensures |r| cell_free::<T>() && P::pure() ==> forall q in lo as int + r as int..hi as int {
        !P::holds(&v.view()[q], &old(v.view())[piv as int])
    }
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let mut l = lo;
    let mut r = hi;
    while l < r
        invariant lo <= l && l <= hi && lo <= r && r <= hi && l as int <= r as int + 1
        invariant cell_free::<T>() && P::pure() ==> l <= r
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() ==> v.view()[piv as int] == s0[piv as int]
        invariant cell_free::<T>() && P::pure() ==> forall q in lo as int..l as int {
            P::holds(&v.view()[q], &s0[piv as int])
        }
        invariant cell_free::<T>() && P::pure() ==> forall q in r as int..hi as int {
            !P::holds(&v.view()[q], &s0[piv as int])
        }
        decreases r as int + 1 - l as int
    {
        ghost let l0 = l;
        ghost let r0 = r;
        while l < r && pred.test(&unsafe v.ptr[l], &unsafe v.ptr[piv])
            invariant lo <= l0 && l0 <= l && l <= r && r == r0 && r <= hi
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            invariant cell_free::<T>() ==> v.view()[piv as int] == s0[piv as int]
            invariant cell_free::<T>() && P::pure() ==> forall q in lo as int..l as int {
                P::holds(&v.view()[q], &s0[piv as int])
            }
            invariant cell_free::<T>() && P::pure() ==> forall q in r as int..hi as int {
                !P::holds(&v.view()[q], &s0[piv as int])
            }
            decreases r as int - l as int
        {
            l += 1;
        }
        while l < r && !pred.test(&unsafe v.ptr[r - 1], &unsafe v.ptr[piv])
            invariant lo <= l0 && l0 <= l && l <= r && r <= r0 && r0 <= hi
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            invariant cell_free::<T>() ==> v.view()[piv as int] == s0[piv as int]
            invariant cell_free::<T>() && P::pure() && l < r0 ==> !P::holds(&v.view()[l as int], &s0[piv as int])
            invariant cell_free::<T>() && P::pure() ==> forall q in lo as int..l as int {
                P::holds(&v.view()[q], &s0[piv as int])
            }
            invariant cell_free::<T>() && P::pure() ==> forall q in r as int..hi as int {
                !P::holds(&v.view()[q], &s0[piv as int])
            }
            decreases r as int - l as int
        {
            r -= 1;
        }
        if l >= r {
            return l - lo;
        }
        r -= 1;
        assert cell_free::<T>() && P::pure() ==> l < r by {};
        ghost let sb = v.view();
        slice_swap(v, l, r);
        swap_eq_step_cf(v.view(), sb, s0, lo as int, hi as int, l as int, r as int);
        eq_outside_at_cf(v.view(), s0, lo as int, hi as int, piv as int);
        l += 1;
    }
    return l - lo;
}

pub(package) fn part_hoare_slice<T, P: SortPred<T>>(v: []mut T, lo: usize, hi: usize, left: P) usize
    requires lo <= hi && hi <= v.len()
    ensures |r| r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures cell_free::<T>() ==> v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    let mut l = lo;
    let mut r = hi;
    while l < r
        invariant lo <= l && l <= hi && lo <= r && r <= hi && l as int <= r as int + 1
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(
            hi as int,
        )
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        decreases r as int + 1 - l as int
    {
        ghost let l0 = l;
        ghost let r0 = r;
        while l < r && left.test(&unsafe v.ptr[l])
            invariant lo <= l0 && l0 <= l && l <= r && r <= hi
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(
                hi as int,
            )
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            decreases r as int - l as int
        {
            l += 1;
        }
        while l < r && !left.test(&unsafe v.ptr[r - 1])
            invariant lo <= l0 && l0 <= l && l <= r && r <= r0 && r0 <= hi
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(
                hi as int,
            )
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            decreases r as int - l as int
        {
            r -= 1;
        }
        if l >= r {
            return l - lo;
        }
        r -= 1;
        ghost let sb = v.view();
        slice_swap(v, l, r);
        perm_trans_cf(v.view(), sb, s0);
        l += 1;
    }
    return l - lo;
}

pub(package) fn sort_partition_by<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, pi: usize, less: L, hoare: bool) (
    usize,
    bool
)
    requires lo <= pi && pi < hi && hi <= v.len()
    ensures |r| lo <= r.0 && r.0 < hi && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(v.view(), lo as int, r.0 as int, r.0 as int)
    ensures |r| cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(
        v.view(),
        r.0 as int,
        r.0 as int + 1,
        hi as int,
    )
    panics if true
{
    ghost let s0 = v.view();
    slice_swap(v, lo, pi);
    swap_eq_outside_cf(s0, v.view(), lo as int, hi as int, lo as int, pi as int);
    ghost let s1 = v.view();
    let mut l = lo + 1;
    while l < hi && less.lt(&unsafe v.ptr[l], &unsafe v.ptr[lo])
        invariant lo < l && l <= hi && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s1
        invariant cell_free::<T>() && L::ordered() ==> forall q in lo as int + 1..l as int {
            L::lt_spec(&v.view()[q], &s1[lo as int])
        }
        decreases hi as int - l as int
    {
        l += 1;
    }
    let mut r = hi;
    while l < r && !less.lt(&unsafe v.ptr[r - 1], &unsafe v.ptr[lo])
        invariant lo < l && l <= r && r <= hi && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s1
        invariant cell_free::<T>() && L::ordered() ==> forall q in lo as int + 1..l as int {
            L::lt_spec(&v.view()[q], &s1[lo as int])
        }
        invariant cell_free::<T>() && L::ordered() ==> forall q in r as int..hi as int {
            !L::lt_spec(&v.view()[q], &s1[lo as int])
        }
        decreases r as int - l as int
    {
        r -= 1;
    }
    let pred = BelowLess::<T, L> { less: less };
    let mut split = l;
    if l < r {
        ghost let sb = v.view();
        let k = if hoare || sizeof(T) > SORT_LOMUTO_SIZE_MAX {
            part_hoare_pivot(v, l, r, lo, pred)
        } else {
            part_lomuto_pivot(v, l, r, lo, pred)
        };
        split = l + k;
        perm_eq_step_cf(v.view(), sb, s0, l as int, r as int, lo as int, hi as int);
        eq_outside_at_cf(v.view(), sb, l as int, r as int, lo as int);

        assert cell_free::<T>() && L::ordered() ==> forall q in lo as int + 1..split as int {
            L::lt_spec(&v.view()[q], &v.view()[lo as int])
        } && forall q in split as int..hi as int { !L::lt_spec(&v.view()[q], &v.view()[lo as int]) } by {
            if cell_free::<T>() && L::ordered() {
                part_by_merge_bounds::<T, L>(v.view(), sb, lo as int, l as int, split as int, r as int, hi as int);
            }
        };
    }
    let mid = split - 1;
    ghost let sb2 = v.view();
    slice_swap(v, lo, mid);
    swap_eq_step_cf(v.view(), sb2, s0, lo as int, hi as int, lo as int, mid as int);

    assert cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(v.view(), lo as int, mid as int, mid as int) && elem_le_range::<
        T,
        L
    >(v.view(), mid as int, mid as int + 1, hi as int) by {
        if cell_free::<T>() && L::ordered() {
            part_by_finish::<T, L>(sb2, v.view(), lo as int, mid as int, hi as int);
        }
    };
    return (mid, l >= r);
}

lemma part_by_merge_bounds<T, L: SortLess<T>>(s: Seq<T>, sb: Seq<T>, lo: int, l: int, split: int, r: int, hi: int)
    requires 0 <= lo && lo < l && l <= split && split <= r && r <= hi && hi <= s.len()
    requires seq_eq_outside(s, sb, l, r)
    requires forall q in lo + 1..l { L::lt_spec(&sb[q], &sb[lo]) }
    requires forall q in r..hi { !L::lt_spec(&sb[q], &sb[lo]) }
    requires forall q in l..split { L::lt_spec(&s[q], &sb[lo]) }
    requires forall q in split..r { !L::lt_spec(&s[q], &sb[lo]) }
    ensures forall q in lo + 1..split { L::lt_spec(&s[q], &s[lo]) }
    ensures forall q in split..hi { !L::lt_spec(&s[q], &s[lo]) }
{
    seq_eq_outside_at(s, sb, l, r, lo);
    let mut i = lo + 1;
    while i < split
        invariant lo + 1 <= i && i <= split
        invariant forall q in lo + 1..i { L::lt_spec(&s[q], &s[lo]) }
        decreases split - i
    {
        if i < l {
            seq_eq_outside_at(s, sb, l, r, i);
        }
        i += 1;
    }
    let mut j = split;
    while j < hi
        invariant split <= j && j <= hi
        invariant forall q in split..j { !L::lt_spec(&s[q], &s[lo]) }
        decreases hi - j
    {
        if j >= r {
            seq_eq_outside_at(s, sb, l, r, j);
        }
        j += 1;
    }
}

pub(package) lemma part_by_finish<T, L: SortLess<T>>(sb: Seq<T>, s: Seq<T>, lo: int, mid: int, hi: int)
    requires 0 <= lo && lo <= mid && mid < hi && hi <= sb.len()
    requires s == sb.update(lo, sb[mid]).update(mid, sb[lo])
    requires forall q in lo + 1..mid + 1 { L::lt_spec(&sb[q], &sb[lo]) }
    requires forall q in mid + 1..hi { !L::lt_spec(&sb[q], &sb[lo]) }
    ensures range_lt_elem::<T, L>(s, lo, mid, mid)
    ensures elem_le_range::<T, L>(s, mid, mid + 1, hi)
{}

pub(package) fn sort_partition_equal<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, pi: usize, less: L) usize
    requires lo <= pi && pi < hi && hi <= v.len()
    ensures |r| 1 <= r && r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() ==> v.view()[lo as int] == old(v.view())[pi as int]
    ensures |r| cell_free::<T>() && L::ordered() ==> forall q in lo as int..lo as int + r as int {
        !L::lt_spec(&v.view()[lo as int], &v.view()[q])
    }
    ensures |r| cell_free::<T>() && L::ordered() ==> forall q in lo as int + r as int..hi as int {
        L::lt_spec(&v.view()[lo as int], &v.view()[q])
    }
    panics if true
{
    ghost let s0 = v.view();
    slice_swap(v, lo, pi);
    swap_eq_outside_cf(s0, v.view(), lo as int, hi as int, lo as int, pi as int);
    ghost let sb = v.view();
    let k = part_lomuto_pivot(v, lo + 1, hi, lo, UpToLess::<T, L> { less: less });
    perm_eq_step_cf(v.view(), sb, s0, lo as int + 1, hi as int, lo as int, hi as int);
    eq_outside_at_cf(v.view(), sb, lo as int + 1, hi as int, lo as int);
    assert cell_free::<T>() && L::ordered() ==> !L::lt_spec(&v.view()[lo as int], &v.view()[lo as int]) by {
        if cell_free::<T>() && L::ordered() {
            less.lt_irrefl(&v.view()[lo as int]);
        }
    };
    return 1 + k;
}

@opaque
spec fn sub_heap_from<T, L: SortLess<T>>(s: Seq<T>, lo: int, start: int, n: int) bool {
    return 0 <= lo && 0 <= start && start <= n && lo + n <= s.len() && forall i in start..n {
        (2 * i + 1 < n ==> !L::lt_spec(&s[lo + i], &s[lo + 2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(
            &s[lo + i],
            &s[lo + 2 * i + 2],
        ))
    };
}

lemma sub_heap_sift_step<T, L: SortLess<T>>(less: L, sb: Seq<T>, s: Seq<T>, lo: int, root: int, n: int, i: int, c: int)
    requires L::ordered() && 0 <= lo && 0 <= root && root <= i && i < c && c < n && lo + n <= sb.len()
    requires c == 2 * i + 1 || c == 2 * i + 2
    requires s == sb.update(lo + i, sb[lo + c]).update(lo + c, sb[lo + i])
    requires L::lt_spec(&sb[lo + i], &sb[lo + c])
    requires 2 * i + 1 < n ==> !L::lt_spec(&sb[lo + c], &sb[lo + 2 * i + 1])
    requires 2 * i + 2 < n ==> !L::lt_spec(&sb[lo + c], &sb[lo + 2 * i + 2])
    requires i > root ==> !L::lt_spec(&sb[lo + (i - 1) / 2], &sb[lo + c])
    requires forall k in root..n {
        k != i ==> (2 * k + 1 < n ==> !L::lt_spec(&sb[lo + k], &sb[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
            &sb[lo + k],
            &sb[lo + 2 * k + 2],
        ))
    }
    ensures !L::lt_spec(&s[lo + i], &s[lo + c])
    ensures forall k in root..n {
        k != c ==> (2 * k + 1 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
            &s[lo + k],
            &s[lo + 2 * k + 2],
        ))
    }
{
    less.lt_irrefl(&sb[lo + i]);
    if L::lt_spec(&s[lo + i], &s[lo + c]) {
        less.lt_trans(&sb[lo + i], &sb[lo + c], &sb[lo + i]);
    }
    let mut k = root;
    while k < n
        invariant root <= k && k <= n
        invariant forall q in root..k {
            q != c ==> (2 * q + 1 < n ==> !L::lt_spec(&s[lo + q], &s[lo + 2 * q + 1])) && (2 * q + 2 < n ==> !L::lt_spec(
                &s[lo + q],
                &s[lo + 2 * q + 2],
            ))
        }
        decreases n - k
    {
        if k != c {
            sub_heap_sift_node::<T, L>(sb, s, lo, root, n, i, c, k);
        }
        k += 1;
    }
}

lemma sub_heap_sift_node<T, L: SortLess<T>>(sb: Seq<T>, s: Seq<T>, lo: int, root: int, n: int, i: int, c: int, k: int)
    requires 0 <= lo && 0 <= root && root <= i && i < c && c < n && lo + n <= sb.len() && root <= k && k < n && k != c
    requires c == 2 * i + 1 || c == 2 * i + 2
    requires s == sb.update(lo + i, sb[lo + c]).update(lo + c, sb[lo + i])
    requires !L::lt_spec(&s[lo + i], &s[lo + c])
    requires 2 * i + 1 < n ==> !L::lt_spec(&sb[lo + c], &sb[lo + 2 * i + 1])
    requires 2 * i + 2 < n ==> !L::lt_spec(&sb[lo + c], &sb[lo + 2 * i + 2])
    requires i > root ==> !L::lt_spec(&sb[lo + (i - 1) / 2], &sb[lo + c])
    requires k != i ==> (2 * k + 1 < n ==> !L::lt_spec(&sb[lo + k], &sb[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
        &sb[lo + k],
        &sb[lo + 2 * k + 2],
    ))
    ensures 2 * k + 1 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 1])
    ensures 2 * k + 2 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 2])
{
    if k != i {
        if 2 * k + 1 == i {
            assert k == (i - 1) / 2 && i > root && s[lo + k] == sb[lo + k] && s[lo + i] == sb[lo + c] by {};
        }
        if 2 * k + 2 == i {
            assert k == (i - 1) / 2 && i > root && s[lo + k] == sb[lo + k] && s[lo + i] == sb[lo + c] by {};
        }
    }
}

lemma sub_heap_max<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, n: int, i: int)
    requires L::ordered() && sub_heap_from::<T, L>(s, lo, 0, n) && 0 <= i && i < n
    ensures !L::lt_spec(&s[lo], &s[lo + i])
    decreases i
{
    if i == 0 {
        less.lt_irrefl(&s[lo]);
    } else {
        let p = (i - 1) / 2;
        assert i == 2 * p + 1 || i == 2 * p + 2 by {};
        sub_heap_max::<T, L>(less, s, lo, n, p);
        less.lt_neg_trans(&s[lo], &s[lo + p], &s[lo + i]);
    }
}

lemma sub_heap_finish_sift<T, L: SortLess<T>>(s: Seq<T>, lo: int, root: int, n: int, i: int)
    requires 0 <= lo && 0 <= root && root <= i && i < n && lo + n <= s.len()
    requires (2 * i + 1 < n ==> !L::lt_spec(&s[lo + i], &s[lo + 2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(
        &s[lo + i],
        &s[lo + 2 * i + 2],
    ))
    requires forall k in root..n {
        k != i ==> (2 * k + 1 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
            &s[lo + k],
            &s[lo + 2 * k + 2],
        ))
    }
    ensures sub_heap_from::<T, L>(s, lo, root, n)
{}

lemma sub_heap_start_sift<T, L: SortLess<T>>(s: Seq<T>, lo: int, root: int, n: int)
    requires sub_heap_from::<T, L>(s, lo, root + 1, n) && 0 <= root && root < n
    ensures forall k in root..n {
        k != root ==> (2 * k + 1 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
            &s[lo + k],
            &s[lo + 2 * k + 2],
        ))
    }
{}

// Sift element at heap index `root` down through the max-heap rooted at `v[lo..lo + n]`
// to restore the max-heap property (used by pdqsort's heapsort fallback).
fn pdq_heap_sift_down<T, L: SortLess<T>>(v: []mut T, lo: usize, n: usize, root: usize, less: L)
    requires lo <= v.len() && n <= v.len() - lo && root < n
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, (lo + n) as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && sub_heap_from::<T, L>(
        old(v.view()),
        lo as int,
        root as int + 1,
        n as int,
    ) ==> sub_heap_from::<T, L>(v.view(), lo as int, root as int, n as int)
    panics if true
{
    ghost let s0 = v.view();
    ghost let pre_heap = L::ordered() && sub_heap_from::<T, L>(s0, lo as int, root as int + 1, n as int);
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, (lo + n) as int);

    assert cell_free::<T>() && pre_heap ==> forall k in root as int..n as int {
        k != root as int ==> (2 * k + 1 < n as int ==> !L::lt_spec(&s0[lo as int + k], &s0[lo as int + 2 * k + 1])) && (2 * k + 2 < n as int ==> !L::lt_spec(
            &s0[lo as int + k],
            &s0[lo as int + 2 * k + 2],
        ))
    } by {
        if cell_free::<T>() && pre_heap {
            sub_heap_start_sift::<T, L>(s0, lo as int, root as int, n as int);
        }
    };
    let mut i = root;
    let half = n / 2;
    while i < half
        invariant root <= i && i < n && is_desc(root as int, i as int)
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, (lo + n) as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && pre_heap ==> forall k in root as int..n as int {
            k != i as int ==> (2 * k + 1 < n as int ==> !L::lt_spec(
                &v.view()[lo as int + k],
                &v.view()[lo as int + 2 * k + 1],
            )) && (2 * k + 2 < n as int ==> !L::lt_spec(&v.view()[lo as int + k], &v.view()[lo as int + 2 * k + 2]))
        }
        invariant cell_free::<T>() && pre_heap && i > root ==> (2 * i as int + 1 < n as int ==> !L::lt_spec(
            &v.view()[lo as int + (i as int - 1) / 2],
            &v.view()[lo as int + 2 * i as int + 1],
        )) && (2 * i as int + 2 < n as int ==> !L::lt_spec(
            &v.view()[lo as int + (i as int - 1) / 2],
            &v.view()[lo as int + 2 * i as int + 2],
        ))
        decreases n as int - i as int
    {
        let mut c = 2 * i + 1;
        if c + 1 < n && less.lt(&unsafe v.ptr[lo + c], &unsafe v.ptr[lo + c + 1]) {
            c += 1;
        }
        if !less.lt(&unsafe v.ptr[lo + i], &unsafe v.ptr[lo + c]) {
            assert cell_free::<T>() && pre_heap ==> sub_heap_from::<T, L>(v.view(), lo as int, root as int, n as int) by {
                if cell_free::<T>() && pre_heap {
                    if 2 * i + 2 < n {
                        if c == 2 * i + 1 {
                            less.lt_neg_trans(
                                &v.view()[lo as int + i as int],
                                &v.view()[lo as int + c as int],
                                &v.view()[lo as int + 2 * i as int + 2],
                            );
                        } else {
                            less.lt_irrefl(&v.view()[lo as int + 2 * i as int + 1]);
                            if L::lt_spec(&v.view()[lo as int + i as int], &v.view()[lo as int + 2 * i as int + 1]) {
                                less.lt_trans(
                                    &v.view()[lo as int + i as int],
                                    &v.view()[lo as int + 2 * i as int + 1],
                                    &v.view()[lo as int + c as int],
                                );
                            }
                        }
                    }
                    sub_heap_finish_sift::<T, L>(v.view(), lo as int, root as int, n as int, i as int);
                }
            };
            return;
        }
        ghost let sb = v.view();
        slice_swap(v, lo + i, lo + c);
        assert cell_free::<T>() ==> seq_perm(v.view(), s0) && seq_eq_outside(v.view(), s0, lo as int, (lo + n) as int) by {
            if cell_free::<T>() {
                perm_trans_cf(v.view(), sb, s0);
                seq_eq_outside_swap(sb, v.view(), lo as int, (lo + n) as int, (lo + i) as int, (lo + c) as int);
                seq_eq_outside_trans(v.view(), sb, s0, lo as int, (lo + n) as int);
            }
        };

        assert cell_free::<T>() && pre_heap ==> forall k in root as int..n as int {
            k != c as int ==> (2 * k + 1 < n as int ==> !L::lt_spec(
                &v.view()[lo as int + k],
                &v.view()[lo as int + 2 * k + 1],
            )) && (2 * k + 2 < n as int ==> !L::lt_spec(&v.view()[lo as int + k], &v.view()[lo as int + 2 * k + 2]))
        } && (2 * c as int + 1 < n as int ==> !L::lt_spec(
            &v.view()[lo as int + (c as int - 1) / 2],
            &v.view()[lo as int + 2 * c as int + 1],
        )) && (2 * c as int + 2 < n as int ==> !L::lt_spec(
            &v.view()[lo as int + (c as int - 1) / 2],
            &v.view()[lo as int + 2 * c as int + 2],
        )) by {
            if cell_free::<T>() && pre_heap {
                less.lt_irrefl(&sb[lo as int + c as int]);
                if 2 * i + 2 < n {
                    if c == 2 * i + 2 {
                        less.lt_irrefl(&sb[lo as int + 2 * i as int + 1]);
                        if L::lt_spec(&sb[lo as int + c as int], &sb[lo as int + 2 * i as int + 1]) {
                            less.lt_trans(
                                &sb[lo as int + 2 * i as int + 1],
                                &sb[lo as int + c as int],
                                &sb[lo as int + 2 * i as int + 1],
                            );
                        }
                    }
                }
                sub_heap_sift_step::<T, L>(less, sb, v.view(), lo as int, root as int, n as int, i as int, c as int);
            }
        };
        i = c;
    }
    assert cell_free::<T>() && pre_heap ==> sub_heap_from::<T, L>(v.view(), lo as int, root as int, n as int) by {
        if cell_free::<T>() && pre_heap {
            sub_heap_finish_sift::<T, L>(v.view(), lo as int, root as int, n as int, i as int);
        }
    };
}

lemma sub_heap_leaves<T, L: SortLess<T>>(s: Seq<T>, lo: int, n: int)
    requires 0 <= lo && 0 <= n && lo + n <= s.len()
    ensures sub_heap_from::<T, L>(s, lo, n / 2, n)
{}

lemma pdq_heap_pop_sub<T, L: SortLess<T>>(sb: Seq<T>, s: Seq<T>, lo: int, end: int)
    requires 0 <= lo && lo + 1 < end && end <= sb.len()
    requires sub_heap_from::<T, L>(sb, lo, 0, end - lo)
    requires s == sb.update(lo, sb[end - 1]).update(end - 1, sb[lo])
    ensures sub_heap_from::<T, L>(s, lo, 1, end - 1 - lo)
{
    let n = end - lo;
    let mut k: int = 1;
    while k < n - 1
        invariant 1 <= k && k <= n - 1
        invariant forall q in 1..k {
            (2 * q + 1 < n - 1 ==> !L::lt_spec(&s[lo + q], &s[lo + 2 * q + 1])) && (2 * q + 2 < n - 1 ==> !L::lt_spec(
                &s[lo + q],
                &s[lo + 2 * q + 2],
            ))
        }
        decreases n - 1 - k
    {
        assert s[lo + k] == sb[lo + k] by {};
        assert 2 * k + 1 < n - 1 ==> s[lo + 2 * k + 1] == sb[lo + 2 * k + 1] by {};
        assert 2 * k + 2 < n - 1 ==> s[lo + 2 * k + 2] == sb[lo + 2 * k + 2] by {};
        k += 1;
    }
}

lemma pdq_heap_pop_sorted<T, L: SortLess<T>>(sb: Seq<T>, s: Seq<T>, lo: int, end: int, hi: int)
    requires 0 <= lo && lo + 1 < end && end <= hi && hi <= sb.len()
    requires seq_sorted_range::<T, L>(sb, end, hi)
    requires range_le::<T, L>(sb, lo, end, end, hi)
    requires s == sb.update(lo, sb[end - 1]).update(end - 1, sb[lo])
    ensures seq_sorted_range::<T, L>(s, end - 1, hi)
{
    let mut i = end - 1;
    while i < hi - 1
        invariant end - 1 <= i && i <= hi - 1
        invariant forall q in end - 1..i { !L::lt_spec(&s[q + 1], &s[q]) }
        decreases hi - 1 - i
    {
        if i == end - 1 {
            assert s[end - 1] == sb[lo] && s[end] == sb[end] by {};
        } else {
            assert s[i] == sb[i] && s[i + 1] == sb[i + 1] by {};
        }
        i += 1;
    }
}

lemma pdq_heap_pop_max_all<T, L: SortLess<T>>(less: L, sb: Seq<T>, lo: int, end: int)
    requires L::ordered() && 0 <= lo && lo + 1 < end && end <= sb.len()
    requires sub_heap_from::<T, L>(sb, lo, 0, end - lo)
    ensures forall x in lo..end { !L::lt_spec(&sb[lo], &sb[x]) }
{
    let n = end - lo;
    let mut a = lo;
    while a < end
        invariant lo <= a && a <= end
        invariant forall x in lo..a { !L::lt_spec(&sb[lo], &sb[x]) }
        decreases end - a
    {
        sub_heap_max::<T, L>(less, sb, lo, n, a - lo);
        a += 1;
    }
}

lemma pdq_heap_pop_range<T, L: SortLess<T>>(less: L, sb: Seq<T>, s: Seq<T>, lo: int, end: int, hi: int)
    requires L::ordered() && 0 <= lo && lo + 1 < end && end <= hi && hi <= sb.len()
    requires sub_heap_from::<T, L>(sb, lo, 0, end - lo)
    requires range_le::<T, L>(sb, lo, end, end, hi)
    requires s == sb.update(lo, sb[end - 1]).update(end - 1, sb[lo])
    ensures range_le::<T, L>(s, lo, end - 1, end - 1, hi)
{
    pdq_heap_pop_max_all::<T, L>(less, sb, lo, end);
}

lemma pdq_heap_pop_step<T, L: SortLess<T>>(less: L, sb: Seq<T>, s: Seq<T>, lo: int, end: int, hi: int)
    requires L::ordered() && 0 <= lo && lo + 1 < end && end <= hi && hi <= sb.len()
    requires sub_heap_from::<T, L>(sb, lo, 0, end - lo)
    requires seq_sorted_range::<T, L>(sb, end, hi)
    requires range_le::<T, L>(sb, lo, end, end, hi)
    requires s == sb.update(lo, sb[end - 1]).update(end - 1, sb[lo])
    ensures sub_heap_from::<T, L>(s, lo, 1, end - 1 - lo)
    ensures seq_sorted_range::<T, L>(s, end - 1, hi)
    ensures range_le::<T, L>(s, lo, end - 1, end - 1, hi)
{
    pdq_heap_pop_sub::<T, L>(sb, s, lo, end);
    pdq_heap_pop_sorted::<T, L>(sb, s, lo, end, hi);
    pdq_heap_pop_range::<T, L>(less, sb, s, lo, end, hi);
}

@cold
@noinline
pub(package) fn pdq_heapsort<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int)
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi - lo;
    if n < 2 {
        seq_sorted_range_small::<T, L>(s0, lo as int, hi as int);
        return;
    }
    let mut i = n / 2;
    sub_heap_leaves::<T, L>(s0, lo as int, n as int);
    while i > 0
        invariant i <= n / 2 && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> sub_heap_from::<T, L>(v.view(), lo as int, i as int, n as int)
        decreases i as int
    {
        i -= 1;
        ghost let sb = v.view();
        pdq_heap_sift_down(v, lo, n, i, less);
        perm_eq_step_cf(v.view(), sb, s0, lo as int, hi as int, lo as int, hi as int);
    }
    let mut end = hi;
    seq_sorted_range_small::<T, L>(v.view(), end as int, hi as int);
    range_le_empty::<T, L>(v.view(), lo as int, end as int, end as int, hi as int);
    while end - lo > 1
        invariant lo < end && end <= hi && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> sub_heap_from::<T, L>(v.view(), lo as int, 0, (end - lo) as int)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), end as int, hi as int)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo as int,
            end as int,
            end as int,
            hi as int,
        )
        decreases end as int - lo as int
    {
        ghost let sb = v.view();
        slice_swap(v, lo, end - 1);
        swap_eq_step_cf(v.view(), sb, s0, lo as int, hi as int, lo as int, end as int - 1);

        assert cell_free::<T>() && L::ordered() ==> sub_heap_from::<T, L>(v.view(), lo as int, 1, (end - 1 - lo) as int) && seq_sorted_range::<
            T,
            L
        >(v.view(), end as int - 1, hi as int) && range_le::<T, L>(
            v.view(),
            lo as int,
            end as int - 1,
            end as int - 1,
            hi as int,
        ) by {
            if cell_free::<T>() && L::ordered() {
                pdq_heap_pop_step::<T, L>(less, sb, v.view(), lo as int, end as int, hi as int);
            }
        };
        end -= 1;
        ghost let sb2 = v.view();
        pdq_heap_sift_down(v, lo, end - lo, 0, less);
        perm_eq_step_cf(v.view(), sb2, s0, lo as int, end as int, lo as int, hi as int);

        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), end as int, hi as int) && range_le::<
            T,
            L
        >(v.view(), lo as int, end as int, end as int, hi as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_disjoint::<T, L>(v.view(), sb2, lo as int, end as int, end as int, hi as int);
                range_le_perm_left::<T, L>(
                    v.view(),
                    sb2,
                    lo as int,
                    end as int,
                    lo as int,
                    end as int,
                    end as int,
                    hi as int,
                );
            }
        };
    }
    assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int) by {
        if cell_free::<T>() && L::ordered() {
            seq_sorted_range_small::<T, L>(v.view(), lo as int, end as int);
            seq_sorted_range_join_le::<T, L>(v.view(), lo as int, end as int, hi as int);
        }
    };
}

lemma pdq_keep_outer<T, L: SortLess<T>>(
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires seq_perm(s, sb) && seq_perm(sb, s0)
    requires seq_eq_outside(s, sb, lo, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(sb, hi, hi0)
    requires range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(sb, lo0, hi, hi, hi0)
    requires has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(s, hi, hi0)
    ensures range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(s, lo0, hi, hi, hi0)
    ensures has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
{
    seq_perm_trans(s, sb, s0);
    seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
    seq_eq_outside_trans(s, sb, s0, lo0, hi0);
    seq_sorted_range_disjoint::<T, L>(s, sb, lo, hi, lo0, lo);
    seq_sorted_range_disjoint::<T, L>(s, sb, lo, hi, hi, hi0);
    range_le_perm_right::<T, L>(s, sb, lo, hi, lo0, lo, lo, hi0);
    range_le_perm_left::<T, L>(s, sb, lo, hi, lo0, hi, hi, hi0);
    if has_pred {
        elem_le_range_perm::<T, L>(s, sb, pred, lo, hi);
    }
}

lemma pdq_finish<T, L: SortLess<T>>(s: Seq<T>, lo0: int, lo: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s.len()
    requires seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(s, lo, hi) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    requires range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(s, lo0, hi, hi, hi0)
    ensures seq_sorted_range::<T, L>(s, lo0, hi0)
{
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, lo, hi);
    seq_sorted_range_join_le::<T, L>(s, lo0, lo, hi);
    seq_sorted_range_join_le::<T, L>(s, lo0, hi, hi0);
}

lemma pdq_step_left<T, L: SortLess<T>>(less: L, s: Seq<T>, lo0: int, lo: int, mid: int, hi: int, hi0: int)
    requires L::ordered() && 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(s, lo, mid) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    requires range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(s, lo0, hi, hi, hi0)
    requires range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(s, mid, mid + 1, hi)
    ensures seq_sorted_range::<T, L>(s, lo0, mid + 1)
    ensures range_le::<T, L>(s, lo0, mid + 1, mid + 1, hi0)
    ensures range_le::<T, L>(s, lo0, hi, hi, hi0)
{
    range_le_from_piv::<T, L>(less, s, lo, mid, hi);
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, lo, mid);
    seq_sorted_range_join_le::<T, L>(s, lo0, lo, mid);
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, mid, mid + 1);
    range_le_sub::<T, L>(s, lo, mid, mid, hi, lo, mid, mid, mid + 1);
    range_le_join_left::<T, L>(s, lo0, lo, mid, mid, mid + 1);
    seq_sorted_range_small::<T, L>(s, mid, mid + 1);
    seq_sorted_range_join_le::<T, L>(s, lo0, mid, mid + 1);
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, mid + 1, hi0);
    range_le_sub::<T, L>(s, lo0, hi, hi, hi0, lo, mid + 1, hi, hi0);
    range_le_join_right::<T, L>(s, lo, mid + 1, mid + 1, hi, hi0);
    range_le_join_left::<T, L>(s, lo0, lo, mid + 1, mid + 1, hi0);
}

lemma pdq_step_right<T, L: SortLess<T>>(less: L, s: Seq<T>, lo0: int, lo: int, mid: int, hi: int, hi0: int)
    requires L::ordered() && 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(s, mid + 1, hi) && seq_sorted_range::<
        T,
        L
    >(s, hi, hi0)
    requires range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(s, lo0, hi, hi, hi0)
    requires range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(s, mid, mid + 1, hi)
    ensures seq_sorted_range::<T, L>(s, mid, hi0)
    ensures range_le::<T, L>(s, lo0, mid, mid, hi0)
    ensures range_le::<T, L>(s, lo0, lo, lo, hi0)
{
    range_le_from_piv::<T, L>(less, s, lo, mid, hi);
    seq_sorted_range_small::<T, L>(s, mid, mid + 1);
    range_le_sub::<T, L>(s, lo, mid + 1, mid + 1, hi, mid, mid + 1, mid + 1, hi);
    seq_sorted_range_join_le::<T, L>(s, mid, mid + 1, hi);
    range_le_sub::<T, L>(s, lo0, hi, hi, hi0, mid, hi, hi, hi0);
    seq_sorted_range_join_le::<T, L>(s, mid, hi, hi0);
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, mid, hi0);
    range_le_sub::<T, L>(s, lo0, hi, hi, hi0, lo, mid, hi, hi0);
    range_le_join_right::<T, L>(s, lo, mid, mid, hi, hi0);
    range_le_join_left::<T, L>(s, lo0, lo, mid, mid, hi0);
}

pub(package) lemma pdq_keep_cf<T, L: SortLess<T>>(
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, lo, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(
        sb,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(
        sb,
        lo0,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(
        s,
        lo0,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
{
    if cell_free::<T>() {
        if L::ordered() {
            pdq_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, has_pred, pred);
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

pub(package) lemma pdq_finish_cf<T, L: SortLess<T>>(s: Seq<T>, lo0: int, lo: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        lo,
        hi,
    ) && seq_sorted_range::<T, L>(s, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(
        s,
        lo0,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, hi0)
{
    if cell_free::<T>() && L::ordered() {
        pdq_finish::<T, L>(s, lo0, lo, hi, hi0);
    }
}

pub(package) lemma pdq_eq_step_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    lo2: int,
    hi: int,
    hi0: int,
    pred: int,
)
    requires 0 <= pred && pred < lo && lo0 <= lo && lo < lo2 && lo2 <= hi && hi <= hi0 && hi0 <= s0.len()
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, lo, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(
        sb,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(
        sb,
        lo0,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(sb, pred, lo, hi) && !L::lt_spec(
        &sb[pred],
        &s[lo],
    )
    requires cell_free::<T>() && L::ordered() ==> forall q in lo..lo2 { !L::lt_spec(&s[lo], &s[q]) } && forall q in lo2..hi {
        L::lt_spec(&s[lo], &s[q])
    }
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, lo2) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo2, lo2, hi0) && range_le::<T, L>(
        s,
        lo0,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, pred, lo2, hi)
{
    if cell_free::<T>() {
        if L::ordered() {
            pdq_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, true, pred);
            seq_eq_outside_at(s, sb, lo, hi, pred);
            equal_prefix_facts::<T, L>(less, s, pred, lo, lo2, hi);
            range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, lo, lo2);
            seq_sorted_range_join_le::<T, L>(s, lo0, lo, lo2);
            range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, lo2, hi0);
            range_le_sub::<T, L>(s, lo0, hi, hi, hi0, lo, lo2, hi, hi0);
            range_le_join_right::<T, L>(s, lo, lo2, lo2, hi, hi0);
            range_le_join_left::<T, L>(s, lo0, lo, lo2, lo2, hi0);
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

lemma elem_le_range_eq_outside<T, L: SortLess<T>>(s: Seq<T>, sb: Seq<T>, lo: int, mid: int, hi: int)
    requires 0 <= lo && lo <= mid && mid < hi && hi <= sb.len() && s.len() == sb.len()
    requires seq_eq_outside(s, sb, lo, mid) && elem_le_range::<T, L>(sb, mid, mid + 1, hi)
    ensures elem_le_range::<T, L>(s, mid, mid + 1, hi)
{
    seq_eq_outside_at(s, sb, lo, mid, mid);
}

lemma range_lt_elem_eq_outside<T, L: SortLess<T>>(s: Seq<T>, sb: Seq<T>, lo: int, mid: int, hi: int)
    requires 0 <= lo && lo <= mid && mid < hi && hi <= sb.len() && s.len() == sb.len()
    requires seq_eq_outside(s, sb, mid + 1, hi) && range_lt_elem::<T, L>(sb, lo, mid, mid)
    ensures range_lt_elem::<T, L>(s, lo, mid, mid)
{
    seq_eq_outside_at(s, sb, mid + 1, hi, mid);
}

pub(package) lemma pdq_left_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    mid: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, lo, mid) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        lo,
        mid,
    ) && seq_sorted_range::<T, L>(sb, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(
        sb,
        lo0,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(sb, lo, mid, mid) && elem_le_range::<T, L>(
        sb,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, mid + 1) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, mid + 1, mid + 1, hi0) && range_le::<T, L>(
        s,
        lo0,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, mid, mid + 1, hi)
{
    if cell_free::<T>() {
        seq_eq_outside_widen(s, sb, lo, mid, lo, hi);
        if L::ordered() {
            pdq_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, has_pred, pred);
            range_lt_elem_perm::<T, L>(s, sb, lo, mid, mid);
            elem_le_range_eq_outside::<T, L>(s, sb, lo, mid, hi);
            pdq_step_left::<T, L>(less, s, lo0, lo, mid, hi, hi0);
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, lo, mid, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

pub(package) lemma pdq_right_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    mid: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, mid + 1, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        mid + 1,
        hi,
    ) && seq_sorted_range::<T, L>(sb, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(
        sb,
        lo0,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(sb, lo, mid, mid) && elem_le_range::<T, L>(
        sb,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        mid,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(
        s,
        lo0,
        mid,
        mid,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, mid)
{
    if cell_free::<T>() {
        seq_eq_outside_widen(s, sb, mid + 1, hi, lo, hi);
        if L::ordered() {
            pdq_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, has_pred, pred);
            elem_le_range_perm::<T, L>(s, sb, mid, mid + 1, hi);
            range_lt_elem_eq_outside::<T, L>(s, sb, lo, mid, hi);
            pdq_step_right::<T, L>(less, s, lo0, lo, mid, hi, hi0);
            if has_pred {
                assert elem_le_range::<T, L>(s, pred, lo, mid) by {};
            }
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, mid + 1, hi, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

pub(package) lemma elem_le_sub_cf<T, L: SortLess<T>>(s: Seq<T>, pred: int, lo: int, mid: int, hi: int)
    requires 0 <= pred && pred < lo && lo <= mid && mid <= hi && hi <= s.len()
    requires cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, pred, lo, hi)
    ensures cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, pred, lo, mid)
{}

@cold
@noinline
fn pdq_fallback<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int)
    panics if true
{
    if hi > isize::MAX as usize {
        pdq_heapsort(v, lo, hi, less);
        return;
    }
    if sizeof(T) == 0 {
        stable_powersort(v, lo, hi, less, unsafe SliceMut::<T> { ptr: null, len: 0 });
        return;
    }
    let mut stack: [u64; 512] = [0; 512];
    let buf_ptr = ((&mut stack[0]) as *mut u64) as *mut T;
    let room: usize = if alignof(T) <= 8 {
        STABLE_STACK_BYTES / sizeof(T)
    } else {
        0
    };
    let buf = unsafe SliceMut::<T> { ptr: buf_ptr, len: room };
    stable_powersort(v, lo, hi, less, buf);
}

// Pattern-defeating quicksort (`pdqsort`) on `v[lo0..hi0]` with bad-partition budget `limit0`.
// Detects already-sorted / reverse runs, uses equal-element left partitioning when `has_pred0`
// bounds `v[lo0..hi0]` from below by `v[pred0]`, and falls back to heapsort when `limit0 == 0`.
fn sort_pdq<T, L: SortLess<T>>(v: []mut T, lo0: usize, hi0: usize, less: L, has_pred0: bool, pred0: usize, limit0: u32)
    requires lo0 <= hi0 && hi0 <= v.len() && (!has_pred0 || pred0 < lo0)
    requires cell_free::<T>() && L::ordered() && has_pred0 ==> elem_le_range::<T, L>(
        v.view(),
        pred0 as int,
        lo0 as int,
        hi0 as int,
    )
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo0 as int, hi0 as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo0 as int, hi0 as int)
    decreases hi0 as int - lo0 as int
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo0 as int, hi0 as int);
    seq_sorted_range_small::<T, L>(s0, lo0 as int, lo0 as int);
    seq_sorted_range_small::<T, L>(s0, hi0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo0 as int, lo0 as int, lo0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo0 as int, hi0 as int, hi0 as int, hi0 as int);
    let mut lo = lo0;
    let mut hi = hi0;
    let mut has_pred = has_pred0;
    let mut pred = pred0;
    let mut limit = limit0;
    let mut was_balanced = true;
    let mut was_partitioned = true;
    while lo < hi
        invariant lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= v.len()
        invariant !has_pred || pred < lo
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo0 as int, hi0 as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo0 as int, lo as int)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), hi as int, hi0 as int)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo0 as int,
            lo as int,
            lo as int,
            hi0 as int,
        )
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo0 as int,
            hi as int,
            hi as int,
            hi0 as int,
        )
        invariant cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(
            v.view(),
            pred as int,
            lo as int,
            hi as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= SORT_INSERTION_MAX {
            ghost let sb = v.view();
            sort_insertion(v, lo, hi, less);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            pdq_finish_cf::<T, L>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
            return;
        }
        if limit == 0 {
            ghost let sb = v.view();
            pdq_fallback(v, lo, hi, less);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            pdq_finish_cf::<T, L>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
            return;
        }
        if !was_balanced {
            ghost let sb = v.view();
            sort_break_patterns(v, lo, hi);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            limit -= 1;
        }
        let (pi0, swaps) = sort_choose_pivot(v, lo, hi, less);
        let mut pi = pi0;
        let mut likely_sorted = swaps == 0;
        if swaps >= SORT_PIVOT_SWAPS_MAX {
            ghost let sb = v.view();
            seq_reverse_slice(v, lo, hi);
            seq_eq_outside_from_take_skip(v.view(), sb, lo as int, hi as int);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            pi = lo + (hi - 1 - pi0);
            likely_sorted = true;
        }
        if was_balanced && was_partitioned && likely_sorted {
            ghost let sb = v.view();
            let done = sort_partial_insertion(v, lo, hi, less);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            if done {
                pdq_finish_cf::<T, L>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
                return;
            }
        }
        if has_pred && !less.lt(&unsafe v.ptr[pred], &unsafe v.ptr[pi]) {
            ghost let sb = v.view();
            let k = sort_partition_equal(v, lo, hi, pi, less);
            pdq_eq_step_cf::<T, L>(
                less,
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                (lo + k) as int,
                hi as int,
                hi0 as int,
                pred as int,
            );
            lo += k;
            continue;
        }
        ghost let sb_part = v.view();
        let (mid, part) = sort_partition_by(v, lo, hi, pi, less, false);
        pdq_keep_cf::<T, L>(v.view(), sb_part, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
        let left_n = mid - lo;
        let right_n = hi - mid - 1;
        was_balanced = left_n.min(right_n) >= n / 8;
        was_partitioned = part;
        if left_n < right_n {
            ghost let sb_rec = v.view();
            if has_pred {
                elem_le_sub_cf::<T, L>(v.view(), pred as int, lo as int, mid as int, hi as int);
            }
            sort_pdq(v, lo, mid, less, has_pred, pred, limit);
            pdq_left_cf::<T, L>(
                less,
                v.view(),
                sb_rec,
                s0,
                lo0 as int,
                lo as int,
                mid as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            has_pred = true;
            pred = mid;
            lo = mid + 1;
        } else {
            ghost let sb_rec = v.view();
            sort_pdq(v, mid + 1, hi, less, true, mid, limit);
            pdq_right_cf::<T, L>(
                less,
                v.view(),
                sb_rec,
                s0,
                lo0 as int,
                lo as int,
                mid as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            hi = mid;
        }
    }
    seq_sorted_range_small::<T, L>(v.view(), lo as int, hi as int);
    pdq_finish_cf::<T, L>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
}

pub(package) fn sort_unstable<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int)
    panics if true
{
    let n = hi - lo;
    if n < 2 {
        seq_perm_refl(v.view());
        seq_eq_outside_refl(v.view(), lo as int, hi as int);
        seq_sorted_range_small::<T, L>(v.view(), lo as int, hi as int);
        return;
    }
    let limit = 64 - (n as u64).leading_zeros() as u32;
    sort_pdq(v, lo, hi, less, false, 0, limit);
}
