// Powersort, symmerge, and in-place stable sort implementations.
import std::spec::seq as *;
import std::spec::arith as arith;

pub(package) lemma merge_slice_finish_cf<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    v_mid: Seq<T>,
    v_fin: Seq<T>,
    a: int,
    b: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    ordered_ok: bool,
)
    requires 0 <= a && a <= out_lo && out_lo <= out_hi && out_hi <= b && b <= s0.len() && b - a == orig_a.len() + orig_b.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len() && (l == hl || r == hr)
    requires out_lo - a == l + r && b - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires cell_free::<T>() ==> orig_a.concat(orig_b) == s0.subrange(a, b)
    requires cell_free::<T>() ==> seq_eq_outside(v_mid, s0, a, b)
    requires cell_free::<T>() ==> merge_perm(orig_a, orig_b, v_mid, a, out_lo, out_hi, l, hl, r, hr)
    requires cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        v_mid,
        a,
        out_lo,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && seq_sorted_range::<T, L>(v_mid, a, out_lo) && seq_sorted_range::<T, L>(v_mid, out_hi, b) && merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        v_mid,
        a,
        out_lo,
        l,
        hl,
        r,
        hr,
    ) && merge_hi_ok::<T, L>(orig_a, orig_b, v_mid, a, out_hi, l, hl, r, hr) && (out_lo > a && out_hi < b ==> !L::lt_spec(
        &v_mid[out_hi],
        &v_mid[out_lo - 1],
    ))
    requires cell_free::<T>() ==> v_fin.len() == v_mid.len()
    requires cell_free::<T>() ==> forall k in 0..a { v_fin[k] == v_mid[k] } && forall k in b..s0.len() as int {
        v_fin[k] == v_mid[k]
    }
    requires cell_free::<T>() ==> forall k in a..out_lo { v_fin[k] == v_mid[k] }
    requires cell_free::<T>() ==> forall k in out_lo..out_lo + (hl - l) { v_fin[k] == orig_a[l + (k - out_lo)] }
    requires cell_free::<T>() ==> forall k in out_lo + (hl - l)..out_hi {
        v_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))]
    }
    requires cell_free::<T>() ==> forall k in out_hi..b { v_fin[k] == v_mid[k] }
    requires cell_free::<T>() && ordered_ok ==> L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<
        T,
        L
    >(orig_b, 0, orig_b.len())
    ensures cell_free::<T>() ==> seq_eq_outside(v_fin, s0, a, b) && seq_perm(v_fin, s0)
    ensures cell_free::<T>() && ordered_ok ==> seq_sorted_range::<T, L>(v_fin, a, b) && seq_stable_less::<T, L>(
        v_fin,
        s0,
    )
{
    if cell_free::<T>() {
        assert seq_eq_outside(v_fin, v_mid, a, b) by {};
        seq_eq_outside_trans(v_fin, v_mid, s0, a, b);
        merge_finish_perm(orig_a, orig_b, v_mid, v_fin, a, out_lo, out_hi, l, hl, r, hr);
        if ordered_ok {
            merge_finish_stable::<T, L>(orig_a, orig_b, v_mid, v_fin, a, out_lo, out_hi, l, hl, r, hr);
            merge_finish_ord::<T, L>(orig_a, orig_b, v_mid, v_fin, a, out_lo, out_hi, l, hl, r, hr);
        }
        assert forall q in 0..a { v_fin.take(a)[q] == s0.take(a)[q] } by {};
        assert v_fin.take(a) == s0.take(a) by {};
        assert forall k in 0..s0.len() - b { v_fin.skip(b)[k] == s0.skip(b)[k] } by {};
        assert v_fin.skip(b) == s0.skip(b) by {};
        seq_perm_sub(v_fin, s0, a, b);
        if ordered_ok {
            seq_stable_less_sub::<T, L>(less, v_fin, s0, a, b);
        }
    }
}

lemma seq_sorted_range_concat<T, L: SortLess<T>>(s: Seq<T>, a: int, m: int, b: int)
    requires 0 <= a && a < m && m < b && b <= s.len()
    requires seq_sorted_range::<T, L>(s, a, m) && seq_sorted_range::<T, L>(s, m, b)
    requires !L::lt_spec(&s[m], &s[m - 1])
    ensures seq_sorted_range::<T, L>(s, a, b)
{}

lemma merge_copy_back_cf<T, L: SortLess<T>>(less: L, s0: Seq<T>, buf: Seq<T>, v1: Seq<T>, a: int, m: int, b: int)
    requires 0 <= a && a <= m && m <= b && b <= s0.len() && b - a <= buf.len() && v1.len() == s0.len()
    requires cell_free::<T>() ==> seq_perm(buf.subrange(0, b - a), s0.subrange(a, b))
    requires cell_free::<T>() ==> forall k in 0..a { v1[k] == s0[k] } && forall k in a..b { v1[k] == buf[k - a] } && forall k in b..s0.len() as int {
        v1[k] == s0[k]
    }
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(
        s0,
        m,
        b,
    ) ==> seq_sorted_range::<T, L>(buf, 0, b - a) && seq_stable_less::<T, L>(buf.subrange(0, b - a), s0.subrange(a, b))
    ensures cell_free::<T>() ==> seq_eq_outside(v1, s0, a, b) && seq_perm(v1, s0)
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b) ==> seq_sorted_range::<
        T,
        L
    >(v1, a, b) && seq_stable_less::<T, L>(v1, s0)
{
    if cell_free::<T>() {
        assert v1.take(a) == s0.take(a) && v1.skip(b) == s0.skip(b) && v1.subrange(a, b) == buf.subrange(0, b - a) by {};
        seq_perm_sub(v1, s0, a, b);
        if L::ordered() && seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b) {
            seq_stable_less_sub::<T, L>(less, v1, s0, a, b);
            let mut i = a;
            while i < b - 1
                invariant a <= i && (b - 1 < a || i <= b - 1)
                invariant forall q in a..i { !L::lt_spec(&v1[q + 1], &v1[q]) }
                decreases b - i
            {
                assert v1[i] == buf[i - a] && v1[i + 1] == buf[i - a + 1] by {};
                i += 1;
            }
        }
    }
}

lemma symmerge_bsearch_lt_prefix<T, L: SortLess<T>>(less: L, s: Seq<T>, slo: int, shi: int, p: int, h: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, slo, shi)
    requires 0 <= p && p < s.len() && slo <= h && h < shi && L::lt_spec(&s[h], &s[p])
    ensures forall q in slo..h + 1 { L::lt_spec(&s[q], &s[p]) }
{
    let mut i = slo;
    while i < h + 1
        invariant slo <= i && i <= h + 1
        invariant forall q in slo..i { L::lt_spec(&s[q], &s[p]) }
        decreases h + 1 - i
    {
        seq_sorted_range_pair::<T, L>(less, s, slo, shi, i, h);
        if !L::lt_spec(&s[i], &s[p]) {
            less.lt_neg_trans(&s[h], &s[i], &s[p]);
        }
        i += 1;
    }
}

lemma symmerge_bsearch_ge_suffix<T, L: SortLess<T>>(less: L, s: Seq<T>, slo: int, shi: int, p: int, h: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, slo, shi)
    requires 0 <= p && p < s.len() && slo <= h && h < shi && !L::lt_spec(&s[h], &s[p])
    ensures forall q in h..shi { !L::lt_spec(&s[q], &s[p]) }
{
    let mut i = h;
    while i < shi
        invariant h <= i && i <= shi
        invariant forall q in h..i { !L::lt_spec(&s[q], &s[p]) }
        decreases shi - i
    {
        seq_sorted_range_pair::<T, L>(less, s, slo, shi, h, i);
        less.lt_neg_trans(&s[i], &s[h], &s[p]);
        i += 1;
    }
}

lemma symmerge_bsearch_le_prefix<T, L: SortLess<T>>(less: L, s: Seq<T>, slo: int, shi: int, p: int, h: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, slo, shi)
    requires 0 <= p && p < s.len() && slo <= h && h < shi && !L::lt_spec(&s[p], &s[h])
    ensures forall q in slo..h + 1 { !L::lt_spec(&s[p], &s[q]) }
{
    let mut i = slo;
    while i < h + 1
        invariant slo <= i && i <= h + 1
        invariant forall q in slo..i { !L::lt_spec(&s[p], &s[q]) }
        decreases h + 1 - i
    {
        seq_sorted_range_pair::<T, L>(less, s, slo, shi, i, h);
        less.lt_neg_trans(&s[p], &s[h], &s[i]);
        i += 1;
    }
}

lemma symmerge_bsearch_gt_suffix<T, L: SortLess<T>>(less: L, s: Seq<T>, slo: int, shi: int, p: int, h: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, slo, shi)
    requires 0 <= p && p < s.len() && slo <= h && h < shi && L::lt_spec(&s[p], &s[h])
    ensures forall q in h..shi { L::lt_spec(&s[p], &s[q]) }
{
    let mut i = h;
    while i < shi
        invariant h <= i && i <= shi
        invariant forall q in h..i { L::lt_spec(&s[p], &s[q]) }
        decreases shi - i
    {
        seq_sorted_range_pair::<T, L>(less, s, slo, shi, h, i);
        if !L::lt_spec(&s[p], &s[i]) {
            less.lt_neg_trans(&s[p], &s[i], &s[h]);
        }
        i += 1;
    }
}

lemma symmerge_one_left_sorted<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, a: int, b: int, lo: int)
    requires L::ordered() && 0 <= a && a + 1 <= lo && lo <= b && b <= s0.len() && s1.len() == s0.len()
    requires seq_sorted_range::<T, L>(s0, a + 1, b)
    requires forall q in a + 1..lo { L::lt_spec(&s0[q], &s0[a]) }
    requires lo < b ==> !L::lt_spec(&s0[lo], &s0[a])
    requires forall q in a..lo - 1 { s1[q] == s0[q + 1] }
    requires s1[lo - 1] == s0[a]
    requires forall q in lo..b { s1[q] == s0[q] }
    ensures seq_sorted_range::<T, L>(s1, a, b)
{
    let mut i = a;
    while i < b - 1
        invariant a <= i && i <= b - 1
        invariant forall q in a..i { !L::lt_spec(&s1[q + 1], &s1[q]) }
        decreases b - 1 - i
    {
        if i + 1 == lo - 1 {
            less.lt_irrefl(&s0[a]);
            if L::lt_spec(&s0[a], &s0[lo - 1]) {
                less.lt_trans(&s0[lo - 1], &s0[a], &s0[lo - 1]);
            }
        }
        i += 1;
    }
}

lemma symmerge_one_left_map<T>(s0: Seq<T>, s1: Seq<T>, a: int, b: int, lo: int)
    requires 0 <= a && a + 1 <= lo && lo <= b && b <= s0.len() && s1.len() == s0.len()
    requires s1.take(a) == s0.take(a) && s1.skip(lo) == s0.skip(lo)
    requires s1.subrange(a, lo) == s0.subrange(a, lo).skip(1).concat(s0.subrange(a, lo).take(1))
    ensures forall q in a..lo - 1 { s1[q] == s0[q + 1] }
    ensures s1[lo - 1] == s0[a]
    ensures forall q in lo..b { s1[q] == s0[q] }
{
    assert forall q in a..lo - 1 {
        s1[q] == s1.subrange(a, lo)[q - a] && s0.subrange(a, lo).skip(1)[q - a] == s0[q + 1]
    } by {};
    assert s1[lo - 1] == s1.subrange(a, lo)[lo - 1 - a] && s1[lo - 1] == s0[a] by {};
    assert forall q in lo..b { s1[q] == s1.skip(lo)[q - lo] && s0[q] == s0.skip(lo)[q - lo] } by {};
}

lemma symmerge_one_left_cf<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, a: int, b: int, lo: int, ord_ok: bool)
    requires 0 <= a && a + 1 <= lo && lo <= b && b <= s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> s1.take(a) == s0.take(a) && s1.skip(lo) == s0.skip(lo) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> s1.subrange(a, lo) == s0.subrange(a, lo).skip(1).concat(s0.subrange(a, lo).take(1))
    requires cell_free::<T>() && ord_ok ==> L::ordered() && seq_sorted_range::<T, L>(s0, a + 1, b)
    requires cell_free::<T>() && ord_ok ==> forall q in a + 1..lo { L::lt_spec(&s0[q], &s0[a]) } && (lo < b ==> !L::lt_spec(
        &s0[lo],
        &s0[a],
    ))
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, a, b) && seq_perm(s1, s0)
    ensures cell_free::<T>() && ord_ok ==> seq_sorted_range::<T, L>(s1, a, b) && seq_stable_less::<T, L>(s1, s0)
{
    if cell_free::<T>() {
        seq_eq_outside_from_take_skip(s1, s0, a, lo);
        seq_eq_outside_widen(s1, s0, a, lo, a, b);
        if ord_ok {
            assert s0.subrange(a, lo).skip(1) == s0.subrange(a + 1, lo) && s0.subrange(a, lo).take(1) == s0.subrange(
                a,
                a + 1,
            ) by {};
            seq_stable_less_swap_disjoint::<T, L>(less, s0, s1, a, a + 1, lo);
            symmerge_one_left_map(s0, s1, a, b, lo);
            symmerge_one_left_sorted::<T, L>(less, s0, s1, a, b, lo);
        }
    }
}

lemma symmerge_one_right_sorted<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, a: int, m: int, lo: int)
    requires L::ordered() && 0 <= a && a <= lo && lo <= m && m + 1 <= s0.len() && s1.len() == s0.len()
    requires seq_sorted_range::<T, L>(s0, a, m)
    requires lo > a ==> !L::lt_spec(&s0[m], &s0[lo - 1])
    requires forall q in lo..m { L::lt_spec(&s0[m], &s0[q]) }
    requires forall q in a..lo { s1[q] == s0[q] }
    requires s1[lo] == s0[m]
    requires forall q in lo + 1..m + 1 { s1[q] == s0[q - 1] }
    ensures seq_sorted_range::<T, L>(s1, a, m + 1)
{
    let mut i = a;
    while i < m
        invariant a <= i && i <= m
        invariant forall q in a..i { !L::lt_spec(&s1[q + 1], &s1[q]) }
        decreases m - i
    {
        if i + 1 < lo {
            assert s1[i] == s0[i] && s1[i + 1] == s0[i + 1] by {};
        } else if i + 1 == lo {
            assert s1[i] == s0[lo - 1] && s1[i + 1] == s0[m] by {};
        } else if i == lo {
            assert s1[i] == s0[m] && s1[i + 1] == s0[lo] by {};
            less.lt_irrefl(&s0[m]);
            if L::lt_spec(&s0[lo], &s0[m]) {
                less.lt_trans(&s0[m], &s0[lo], &s0[m]);
            }
        } else {
            assert s1[i] == s0[i - 1] && s1[i + 1] == s0[i] by {};
        }
        i += 1;
    }
}

lemma symmerge_one_right_map<T>(s0: Seq<T>, s1: Seq<T>, a: int, m: int, lo: int)
    requires 0 <= a && a <= lo && lo <= m && m + 1 <= s0.len() && s1.len() == s0.len()
    requires s1.take(lo) == s0.take(lo) && s1.skip(m + 1) == s0.skip(m + 1)
    requires s1.subrange(lo, m + 1) == s0.subrange(lo, m + 1).skip(m - lo).concat(s0.subrange(lo, m + 1).take(m - lo))
    ensures forall q in a..lo { s1[q] == s0[q] }
    ensures s1[lo] == s0[m]
    ensures forall q in lo + 1..m + 1 { s1[q] == s0[q - 1] }
{
    assert forall q in a..lo { s1[q] == s1.take(lo)[q] && s0[q] == s0.take(lo)[q] } by {};
    assert s1[lo] == s1.subrange(lo, m + 1)[0] && s1[lo] == s0[m] by {};

    assert forall q in lo + 1..m + 1 {
        s1[q] == s1.subrange(lo, m + 1)[q - lo] && s0.subrange(lo, m + 1).take(m - lo)[q - lo - 1] == s0[q - 1]
    } by {};
}

lemma symmerge_one_right_cf<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, a: int, m: int, lo: int, ord_ok: bool)
    requires 0 <= a && a <= lo && lo <= m && m + 1 <= s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> s1.take(lo) == s0.take(lo) && s1.skip(m + 1) == s0.skip(m + 1) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> s1.subrange(lo, m + 1) == s0.subrange(lo, m + 1).skip(m - lo).concat(
        s0.subrange(lo, m + 1).take(m - lo),
    )
    requires cell_free::<T>() && ord_ok ==> L::ordered() && seq_sorted_range::<T, L>(s0, a, m)
    requires cell_free::<T>() && ord_ok ==> (lo > a ==> !L::lt_spec(&s0[m], &s0[lo - 1])) && forall q in lo..m {
        L::lt_spec(&s0[m], &s0[q])
    }
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, a, m + 1) && seq_perm(s1, s0)
    ensures cell_free::<T>() && ord_ok ==> seq_sorted_range::<T, L>(s1, a, m + 1) && seq_stable_less::<T, L>(s1, s0)
{
    if cell_free::<T>() {
        seq_eq_outside_from_take_skip(s1, s0, lo, m + 1);
        seq_eq_outside_widen(s1, s0, lo, m + 1, a, m + 1);
        if ord_ok {
            assert s0.subrange(lo, m + 1).skip(m - lo) == s0.subrange(m, m + 1) && s0.subrange(lo, m + 1).take(m - lo) == s0.subrange(
                lo,
                m,
            ) by {};
            seq_stable_less_swap_disjoint::<T, L>(less, s0, s1, lo, m, m + 1);
            symmerge_one_right_map(s0, s1, a, m, lo);
            symmerge_one_right_sorted::<T, L>(less, s0, s1, a, m, lo);
        }
    }
}

lemma symmerge_split_index_map<T>(s0: Seq<T>, s1: Seq<T>, a: int, start: int, m: int, mid: int, end: int, b: int)
    requires 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires start < m && m < end ==> s1.take(start) == s0.take(start) && s1.skip(end) == s0.skip(end) && s1.subrange(
        start,
        end,
    ) == s0.subrange(start, end).skip(m - start).concat(s0.subrange(start, end).take(m - start))
    requires !(start < m && m < end) ==> s1 == s0
    ensures forall i in a..start { s1[i] == s0[i] }
    ensures forall i in start..mid { s1[i] == s0[m + (i - start)] }
    ensures forall i in mid..end { s1[i] == s0[start + (i - mid)] }
    ensures forall i in end..b { s1[i] == s0[i] }
{
    if start < m && m < end {
        assert forall q in a..start { s1[q] == s1.take(start)[q] && s0[q] == s0.take(start)[q] } by {};

        assert forall q in start..mid {
            s1[q] == s1.subrange(start, end)[q - start] && s0.subrange(start, end).skip(m - start)[q - start] == s0[m + (q - start)]
        } by {};

        assert forall q in mid..end {
            s1[q] == s1.subrange(start, end)[q - start] && s0.subrange(start, end).take(m - start)[q - mid] == s0[start + (q - mid)]
        } by {};
        assert forall q in end..b { s1[q] == s1.skip(end)[q - end] && s0[q] == s0.skip(end)[q - end] } by {};
    }
}

lemma seq_sorted_range_shift<T, L: SortLess<T>>(s0: Seq<T>, s1: Seq<T>, src_lo: int, dst_lo: int, len: int)
    requires 0 <= src_lo && 0 <= dst_lo && 0 <= len && src_lo + len <= s0.len() && dst_lo + len <= s1.len()
    requires seq_sorted_range::<T, L>(s0, src_lo, src_lo + len)
    requires forall i in dst_lo..dst_lo + len { s1[i] == s0[src_lo + (i - dst_lo)] }
    ensures seq_sorted_range::<T, L>(s1, dst_lo, dst_lo + len)
{
    assert forall q in dst_lo..dst_lo + len - 1 {
        s1[q] == s0[src_lo + (q - dst_lo)] && s1[q + 1] == s0[src_lo + (q - dst_lo) + 1] && !L::lt_spec(
            &s0[src_lo + (q - dst_lo) + 1],
            &s0[src_lo + (q - dst_lo)],
        )
    } by {};
}

lemma symmerge_split_sub_sorted<T, L: SortLess<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    a: int,
    start: int,
    m: int,
    mid: int,
    end: int,
    b: int,
)
    requires 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b)
    requires forall i in a..start { s1[i] == s0[i] }
    requires forall i in start..mid { s1[i] == s0[m + (i - start)] }
    requires forall i in mid..end { s1[i] == s0[start + (i - mid)] }
    requires forall i in end..b { s1[i] == s0[i] }
    ensures seq_sorted_range::<T, L>(s1, a, start) && seq_sorted_range::<T, L>(s1, start, mid) && seq_sorted_range::<
        T,
        L
    >(s1, mid, end) && seq_sorted_range::<T, L>(s1, end, b)
{
    seq_sorted_range_sub::<T, L>(s0, a, m, a, start);
    seq_sorted_range_sub::<T, L>(s0, m, b, m, end);
    seq_sorted_range_sub::<T, L>(s0, a, m, start, m);
    seq_sorted_range_sub::<T, L>(s0, m, b, end, b);
    seq_sorted_range_shift::<T, L>(s0, s1, a, a, start - a);
    seq_sorted_range_shift::<T, L>(s0, s1, m, start, mid - start);
    seq_sorted_range_shift::<T, L>(s0, s1, start, mid, end - mid);
    seq_sorted_range_shift::<T, L>(s0, s1, end, end, b - end);
}

lemma symmerge_split_lt_cross<T, L: SortLess<T>>(less: L, s0: Seq<T>, a: int, start: int, m: int, end: int, b: int)
    requires L::ordered() && 0 <= a && a <= start && start < m && m < end && end <= b && b <= s0.len()
    requires seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b)
    requires L::lt_spec(&s0[end - 1], &s0[start])
    ensures forall x in start..m { forall y in m..end { L::lt_spec(&s0[y], &s0[x]) } }
{
    let mut x = start;
    while x < m
        invariant start <= x && x <= m
        invariant forall p in start..x { forall y in m..end { L::lt_spec(&s0[y], &s0[p]) } }
        decreases m - x
    {
        seq_sorted_range_pair::<T, L>(less, s0, a, m, start, x);
        let mut y = m;
        while y < end
            invariant m <= y && y <= end
            invariant forall q in m..y { L::lt_spec(&s0[q], &s0[x]) }
            decreases end - y
        {
            seq_sorted_range_pair::<T, L>(less, s0, m, b, y, end - 1);
            if !L::lt_spec(&s0[y], &s0[start]) {
                less.lt_neg_trans(&s0[end - 1], &s0[y], &s0[start]);
            }
            if !L::lt_spec(&s0[y], &s0[x]) {
                less.lt_neg_trans(&s0[y], &s0[x], &s0[start]);
            }
            y += 1;
        }
        x += 1;
    }
}

lemma symmerge_split_pair<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    s1: Seq<T>,
    a: int,
    start: int,
    m: int,
    mid: int,
    end: int,
    b: int,
    x: int,
    y: int,
)
    requires L::ordered() && 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires a <= x && x < mid && mid <= y && y < b
    requires seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b)
    requires a < start && end < b ==> !L::lt_spec(&s0[end], &s0[start - 1])
    requires start < m && m < end ==> forall p in start..m { forall q in m..end { L::lt_spec(&s0[q], &s0[p]) } }
    requires forall i in a..start { s1[i] == s0[i] }
    requires forall i in start..mid { s1[i] == s0[m + (i - start)] }
    requires forall i in mid..end { s1[i] == s0[start + (i - mid)] }
    requires forall i in end..b { s1[i] == s0[i] }
    ensures !L::lt_spec(&s1[y], &s1[x])
{
    if x < start && y < end {
        seq_sorted_range_pair::<T, L>(less, s0, a, m, x, start + (y - mid));
    } else if x < start && y >= end {
        seq_sorted_range_pair::<T, L>(less, s0, a, m, x, start - 1);
        seq_sorted_range_pair::<T, L>(less, s0, m, b, end, y);
        less.lt_neg_trans(&s0[y], &s0[end], &s0[start - 1]);
        less.lt_neg_trans(&s0[y], &s0[start - 1], &s0[x]);
    } else if x >= start && y < end {
        let lx = m + (x - start);
        let ly = start + (y - mid);
        assert s1[x] == s0[lx] && s1[y] == s0[ly] && L::lt_spec(&s0[lx], &s0[ly]) by {};
        less.lt_irrefl(&s0[lx]);
        if L::lt_spec(&s0[ly], &s0[lx]) {
            less.lt_trans(&s0[lx], &s0[ly], &s0[lx]);
        }
    } else {
        seq_sorted_range_pair::<T, L>(less, s0, m, b, m + (x - start), y);
    }
}

lemma symmerge_split_range_le<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    s1: Seq<T>,
    a: int,
    start: int,
    m: int,
    mid: int,
    end: int,
    b: int,
)
    requires L::ordered() && 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b)
    requires a < start && end < b ==> !L::lt_spec(&s0[end], &s0[start - 1])
    requires start < m && m < end ==> forall x in start..m { forall y in m..end { L::lt_spec(&s0[y], &s0[x]) } }
    requires forall i in a..start { s1[i] == s0[i] }
    requires forall i in start..mid { s1[i] == s0[m + (i - start)] }
    requires forall i in mid..end { s1[i] == s0[start + (i - mid)] }
    requires forall i in end..b { s1[i] == s0[i] }
    ensures range_le::<T, L>(s1, a, mid, mid, b)
{
    let mut x = a;
    while x < mid
        invariant a <= x && x <= mid
        invariant forall p in a..x { forall q in mid..b { !L::lt_spec(&s1[q], &s1[p]) } }
        decreases mid - x
    {
        let mut y = mid;
        while y < b
            invariant mid <= y && y <= b
            invariant forall q in mid..y { !L::lt_spec(&s1[q], &s1[x]) }
            decreases b - y
        {
            symmerge_split_pair::<T, L>(less, s0, s1, a, start, m, mid, end, b, x, y);
            y += 1;
        }
        x += 1;
    }
}

lemma symmerge_split_cf<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    s1: Seq<T>,
    a: int,
    start: int,
    m: int,
    mid: int,
    end: int,
    b: int,
    ord_ok: bool,
)
    requires 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires cell_free::<T>() ==> seq_perm(s1, s0)
    requires cell_free::<T>() && start < m && m < end ==> s1.take(start) == s0.take(start) && s1.skip(end) == s0.skip(
        end,
    ) && s1.subrange(start, end) == s0.subrange(start, end).skip(m - start).concat(
        s0.subrange(start, end).take(m - start),
    )
    requires cell_free::<T>() && !(start < m && m < end) ==> s1 == s0
    requires cell_free::<T>() && ord_ok ==> L::ordered() && seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<
        T,
        L
    >(s0, m, b)
    requires cell_free::<T>() && ord_ok ==> (a < start && end < b ==> !L::lt_spec(&s0[end], &s0[start - 1])) && (start < m && m < end ==> L::lt_spec(
        &s0[end - 1],
        &s0[start],
    ))
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, a, b) && seq_perm(s1, s0)
    ensures cell_free::<T>() && ord_ok ==> seq_stable_less::<T, L>(s1, s0) && seq_sorted_range::<T, L>(s1, a, start) && seq_sorted_range::<
        T,
        L
    >(s1, start, mid) && seq_sorted_range::<T, L>(s1, mid, end) && seq_sorted_range::<T, L>(s1, end, b) && range_le::<
        T,
        L
    >(s1, a, mid, mid, b)
{
    if cell_free::<T>() {
        if start < m && m < end {
            seq_eq_outside_from_take_skip(s1, s0, start, end);
            seq_eq_outside_widen(s1, s0, start, end, a, b);
        } else {
            seq_eq_outside_refl(s0, a, b);
        }
        if ord_ok {
            if start < m && m < end {
                assert s0.subrange(start, end).skip(m - start) == s0.subrange(m, end) && s0.subrange(start, end).take(
                    m - start,
                ) == s0.subrange(start, m) by {};
                symmerge_split_lt_cross::<T, L>(less, s0, a, start, m, end, b);
                seq_stable_less_swap_disjoint::<T, L>(less, s0, s1, start, m, end);
            } else {
                seq_stable_less_refl::<T, L>(s0);
            }
            symmerge_split_index_map(s0, s1, a, start, m, mid, end, b);
            symmerge_split_sub_sorted::<T, L>(s0, s1, a, start, m, mid, end, b);
            symmerge_split_range_le::<T, L>(less, s0, s1, a, start, m, mid, end, b);
        }
    }
}

lemma symmerge_join_cf<T, L: SortLess<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    s3: Seq<T>,
    a: int,
    mid: int,
    b: int,
    ord_ok: bool,
)
    requires 0 <= a && a < mid && mid < b && b <= s0.len() && s1.len() == s0.len() && s2.len() == s0.len() && s3.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(s1, s0, a, b) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s2, s1, a, mid) && seq_perm(s2, s1)
    requires cell_free::<T>() ==> seq_eq_outside(s3, s2, mid, b) && seq_perm(s3, s2)
    requires cell_free::<T>() && ord_ok ==> L::ordered() && seq_stable_less::<T, L>(s1, s0) && seq_stable_less::<T, L>(
        s2,
        s1,
    ) && seq_stable_less::<T, L>(s3, s2)
    requires cell_free::<T>() && ord_ok ==> range_le::<T, L>(s1, a, mid, mid, b) && seq_sorted_range::<T, L>(s2, a, mid) && seq_sorted_range::<
        T,
        L
    >(s3, mid, b)
    ensures cell_free::<T>() ==> seq_eq_outside(s3, s0, a, b) && seq_perm(s3, s0)
    ensures cell_free::<T>() && ord_ok ==> seq_sorted_range::<T, L>(s3, a, b) && seq_stable_less::<T, L>(s3, s0)
{
    if cell_free::<T>() {
        seq_perm_trans(s2, s1, s0);
        seq_perm_trans(s3, s2, s0);
        seq_eq_outside_widen(s2, s1, a, mid, a, b);
        seq_eq_outside_widen(s3, s2, mid, b, a, b);
        seq_eq_outside_trans(s2, s1, s0, a, b);
        seq_eq_outside_trans(s3, s2, s0, a, b);
        if ord_ok {
            seq_stable_less_trans::<T, L>(s2, s1, s0);
            seq_stable_less_trans::<T, L>(s3, s2, s0);
            seq_sorted_range_disjoint::<T, L>(s3, s2, mid, b, a, mid);
            range_le_perm_left::<T, L>(s2, s1, a, mid, a, mid, mid, b);
            range_le_perm_right::<T, L>(s3, s2, mid, b, a, mid, mid, b);
            seq_sorted_range_join_le::<T, L>(s3, a, mid, b);
        }
    }
}

// Zero-allocation divide-and-conquer stable merge (SymMerge) of `v[a..m]` and `v[m..b]`.
// Splits at the median via binary search, rotates the middle block, and recurses; switches to
// buffered merge whenever the smaller run fits inside `buf`.
@noinline
fn stable_symmerge<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, less: L, buf: []mut T)
    requires a < m && m < b && b <= v.len() && b <= isize::MAX as usize && (buf.len() == 0 || sizeof(T) > 0)
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    decreases b as int - a as int
    panics if true
{
    ghost let s0 = v.view();
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    if sizeof(T) > 0 && (m - a).min(b - m) <= buf.len() {
        stable_merge_slice(v, a, m, b, buf, less);
        return;
    }
    if m - a == 1 {
        let mut lo = m;
        let mut hi = b;
        while lo < hi
            invariant m <= lo && lo <= hi && hi <= b && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && ord_ok ==> forall q in m as int..lo as int {
                L::lt_spec(&s0[q], &s0[a as int])
            } && forall q in hi as int..b as int { !L::lt_spec(&s0[q], &s0[a as int]) }
            decreases hi as int - lo as int
        {
            let h = lo + (hi - lo) / 2;
            if less.lt(&unsafe v.ptr[h], &unsafe v.ptr[a]) {
                assert cell_free::<T>() && ord_ok ==> forall q in m as int..h as int + 1 {
                    L::lt_spec(&s0[q], &s0[a as int])
                } by {
                    if cell_free::<T>() && ord_ok {
                        symmerge_bsearch_lt_prefix::<T, L>(less, s0, m as int, b as int, a as int, h as int);
                    }
                };
                lo = h + 1;
            } else {
                assert cell_free::<T>() && ord_ok ==> forall q in h as int..b as int {
                    !L::lt_spec(&s0[q], &s0[a as int])
                } by {
                    if cell_free::<T>() && ord_ok {
                        symmerge_bsearch_ge_suffix::<T, L>(less, s0, m as int, b as int, a as int, h as int);
                    }
                };
                hi = h;
            }
        }
        stable_rotate_slice(v, a, lo, 1, buf);
        symmerge_one_left_cf::<T, L>(less, s0, v.view(), a as int, b as int, lo as int, ord_ok);
        return;
    }
    if b - m == 1 {
        let mut lo = a;
        let mut hi = m;
        while lo < hi
            invariant a <= lo && lo <= hi && hi <= m && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && ord_ok ==> forall q in a as int..lo as int {
                !L::lt_spec(&s0[m as int], &s0[q])
            } && forall q in hi as int..m as int { L::lt_spec(&s0[m as int], &s0[q]) }
            decreases hi as int - lo as int
        {
            let h = lo + (hi - lo) / 2;
            if !less.lt(&unsafe v.ptr[m], &unsafe v.ptr[h]) {
                assert cell_free::<T>() && ord_ok ==> forall q in a as int..h as int + 1 {
                    !L::lt_spec(&s0[m as int], &s0[q])
                } by {
                    if cell_free::<T>() && ord_ok {
                        symmerge_bsearch_le_prefix::<T, L>(less, s0, a as int, m as int, m as int, h as int);
                    }
                };
                lo = h + 1;
            } else {
                assert cell_free::<T>() && ord_ok ==> forall q in h as int..m as int {
                    L::lt_spec(&s0[m as int], &s0[q])
                } by {
                    if cell_free::<T>() && ord_ok {
                        symmerge_bsearch_gt_suffix::<T, L>(less, s0, a as int, m as int, m as int, h as int);
                    }
                };
                hi = h;
            }
        }
        stable_rotate_slice(v, lo, m + 1, m - lo, buf);
        symmerge_one_right_cf::<T, L>(less, s0, v.view(), a as int, m as int, lo as int, ord_ok);
        return;
    }
    let mid = a + (b - a) / 2;
    let n = mid + m;
    let start0: usize = if m > mid {
        n - b
    } else {
        a
    };
    let r0: usize = if m > mid {
        mid
    } else {
        m
    };
    let mut start = start0;
    let mut r = r0;
    let p = n - 1;
    while start < r
        invariant start0 <= start && start <= r && r <= r0 && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() && ord_ok ==> (start > start0 ==> !L::lt_spec(
            &s0[p as int - (start as int - 1)],
            &s0[start as int - 1],
        )) && (r < r0 ==> L::lt_spec(&s0[p as int - r as int], &s0[r as int]))
        decreases r as int - start as int
    {
        let c = start + (r - start) / 2;
        if !less.lt(&unsafe v.ptr[p - c], &unsafe v.ptr[c]) {
            start = c + 1;
        } else {
            r = c;
        }
    }
    let end = n - start;
    if start < m && m < end {
        stable_rotate_slice(v, start, end, m - start, buf);
    } else {
        seq_perm_refl(s0);
    }
    ghost let s1 = v.view();
    symmerge_split_cf::<T, L>(less, s0, s1, a as int, start as int, m as int, mid as int, end as int, b as int, ord_ok);
    if a < start && start < mid {
        stable_symmerge(v, a, start, mid, less, buf);
    } else {
        seq_eq_outside_refl(s1, a as int, mid as int);
        seq_perm_refl(s1);
        seq_stable_less_refl::<T, L>(s1);
    }
    ghost let s2 = v.view();

    assert cell_free::<T>() && ord_ok ==> seq_sorted_range::<T, L>(s2, mid as int, end as int) && seq_sorted_range::<
        T,
        L
    >(s2, end as int, b as int) by {
        if cell_free::<T>() && ord_ok {
            seq_sorted_range_disjoint::<T, L>(s2, s1, a as int, mid as int, mid as int, end as int);
            seq_sorted_range_disjoint::<T, L>(s2, s1, a as int, mid as int, end as int, b as int);
        }
    };
    if mid < end && end < b {
        stable_symmerge(v, mid, end, b, less, buf);
    } else {
        seq_eq_outside_refl(s2, mid as int, b as int);
        seq_perm_refl(s2);
        seq_stable_less_refl::<T, L>(s2);
    }
    symmerge_join_cf::<T, L>(s0, s1, s2, v.view(), a as int, mid as int, b as int, ord_ok);
}

const fn powersort_power(n: usize, s1: usize, e1: usize, e2: usize) u32
    requires n > 0 && n <= isize::MAX as usize && s1 < e1 && e1 < e2 && e2 <= n
    ensures |r| r >= 1 && r <= 64
{
    let n64 = n as u64;
    let mut a = s1 as u64 + e1 as u64;
    let mut b = e1 as u64 + e2 as u64;
    let mut p: u32 = 0;
    while p < 64
        invariant p <= 64 && a < b && b < 2 * n64
    {
        p += 1;
        if a >= n64 {
            a -= n64;
            b -= n64;
        } else if b >= n64 {
            break;
        }
        a = a << 1;
        b = b << 1;
    }
    return p;
}

// Identify the next natural run starting at `v[start..hi]`: reverses a strictly descending run
// in place (preserving stability by requiring strict `<`), then extends short runs via insertion sort.
@noinline
fn stable_next_run<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, start: usize, less: L) usize
    requires lo <= start && start < hi && hi <= v.len()
    ensures |r| start < r && r <= hi && v.view().len() == old(v.view()).len()
    ensures |r| cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), start as int, r as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures |r| cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), start as int, r as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    let mut end = start + 1;
    if end >= hi {
        seq_eq_outside_refl(s0, start as int, hi as int);
        seq_perm_refl(s0);
        seq_sorted_range_small::<T, L>(s0, start as int, hi as int);
        seq_stable_less_refl::<T, L>(s0);
        return hi;
    }
    if less.lt(&unsafe v.ptr[end], &unsafe v.ptr[start]) {
        end += 1;
        while end < hi && less.lt(&unsafe v.ptr[end], &unsafe v.ptr[end - 1])
            invariant start + 2 <= end && end <= hi && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && L::ordered() ==> forall k in start as int..end as int - 1 {
                L::lt_spec(&s0[k + 1], &s0[k])
            }
            decreases hi as int - end as int
        {
            end += 1;
        }
        seq_reverse_slice(v, start, end);
        assert cell_free::<T>() ==> seq_eq_outside(v.view(), s0, start as int, end as int) by {
            if cell_free::<T>() {
                seq_eq_outside_from_take_skip(v.view(), s0, start as int, end as int);
            }
        };

        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), start as int, end as int) && seq_stable_less::<
            T,
            L
        >(v.view(), s0) by {
            if cell_free::<T>() && L::ordered() {
                seq_stable_less_strict_desc_rev::<T, L>(less, s0, v.view(), start as int, end as int);
            }
        };
    } else {
        end += 1;
        while end < hi && !less.lt(&unsafe v.ptr[end], &unsafe v.ptr[end - 1])
            invariant start + 2 <= end && end <= hi && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && L::ordered() ==> forall k in start as int..end as int - 1 {
                !L::lt_spec(&s0[k + 1], &s0[k])
            }
            decreases hi as int - end as int
        {
            end += 1;
        }
        seq_eq_outside_refl(s0, start as int, end as int);
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, L>(s0);
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s0, start as int, end as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_from_less::<T, L>(s0, start as int, end as int);
            }
        };
    }
    let min_end = if hi - start <= STABLE_BLOCK {
        hi
    } else {
        start + STABLE_BLOCK
    };
    if end < min_end {
        assert cell_free::<T>() ==> seq_eq_outside(v.view(), s0, start as int, min_end as int) by {
            if cell_free::<T>() {
                seq_eq_outside_widen(v.view(), s0, start as int, end as int, start as int, min_end as int);
            }
        };
        let mut i = end;
        while i < min_end
            invariant start < i && i <= min_end && min_end <= hi && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, start as int, min_end as int) && seq_perm(
                v.view(),
                s0,
            )
            invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), start as int, i as int) && seq_stable_less::<
                T,
                L
            >(v.view(), s0)
            decreases min_end as int - i as int
        {
            ghost let sb = v.view();
            sort_insert_tail(v, start, i, less);

            assert cell_free::<T>() ==> seq_eq_outside(v.view(), s0, start as int, min_end as int) && seq_perm(
                v.view(),
                s0,
            ) by {
                if cell_free::<T>() {
                    seq_perm_trans(v.view(), sb, s0);
                    seq_eq_outside_widen(v.view(), sb, start as int, i as int + 1, start as int, min_end as int);
                    seq_eq_outside_trans(v.view(), sb, s0, start as int, min_end as int);
                }
            };
            seq_stable_less_trans_cf::<T, L>(v.view(), sb, s0);
            i += 1;
        }
        end = min_end;
    }
    return end;
}

@noinline
fn stable_merge_runs<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, less: L, buf: []mut T)
    requires a < m && m < b && b <= v.len() && b <= isize::MAX as usize && (buf.len() == 0 || sizeof(T) > 0)
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    if !less.lt(&unsafe v.ptr[m], &unsafe v.ptr[m - 1]) {
        seq_eq_outside_refl(s0, a as int, b as int);
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, L>(s0);

        assert cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<
            T,
            L
        >(s0, m as int, b as int) ==> seq_sorted_range::<T, L>(s0, a as int, b as int) by {
            if cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<
                T,
                L
            >(s0, m as int, b as int) {
                seq_sorted_range_concat::<T, L>(s0, a as int, m as int, b as int);
            }
        };
        return;
    }
    let la = m - a;
    let lb = b - m;
    let room = buf.len();
    if sizeof(T) > 0 && la + lb <= room {
        stable_merge_bidir(v, a, m, b, buf, less);
        ghost let b_merged = buf.view();
        slice_copy(v, a, buf, 0, la + lb);
        merge_copy_back_cf::<T, L>(less, s0, b_merged, v.view(), a as int, m as int, b as int);
    } else if sizeof(T) > 0 && la.min(lb) <= room {
        stable_merge_slice(v, a, m, b, buf, less);
    } else {
        stable_symmerge(v, a, m, b, less, buf);
    }
}

lemma powersort_step_cf<T, L: SortLess<T>>(s0: Seq<T>, sb: Seq<T>, s1: Seq<T>, lo: int, hi: int, mlo: int, mhi: int)
    requires 0 <= lo && lo <= mlo && mlo <= mhi && mhi <= hi && hi <= s0.len() && sb.len() == s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, mlo, mhi) && seq_perm(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(sb, s0) && seq_stable_less::<T, L>(s1, sb)
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi) && seq_perm(s1, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0)
{
    if cell_free::<T>() {
        seq_perm_trans(s1, sb, s0);
        seq_eq_outside_widen(s1, sb, mlo, mhi, lo, hi);
        seq_eq_outside_trans(s1, sb, s0, lo, hi);
        if L::ordered() {
            seq_stable_less_trans::<T, L>(s1, sb, s0);
        }
    }
}

@opaque
spec fn powersort_stack_inv(starts: [usize; 65], powers: [u32; 65], top: int, lo: int, cur_s: int) bool
    requires 0 <= top && top <= 64
{
    return (top == 0 ==> cur_s == lo) && (top > 0 ==> starts[0] as int == lo && starts[top - 1] as int < cur_s && powers[top - 1] as int >= top && powers[top - 1] <= 64) && forall k in 0..top {
        lo <= starts[k] as int && starts[k] as int < cur_s && powers[k] as int >= k + 1 && powers[k] <= 64
    } && forall k in 0..top - 1 { starts[k] < starts[k + 1] && powers[k] < powers[k + 1] };
}

@opaque
spec fn powersort_stack_ok<T, L: SortLess<T>>(s: Seq<T>, starts: [usize; 65], top: int, cur_s: int) bool
    requires 0 <= top && top <= 64
{
    return forall k in 0..top {
        seq_sorted_range::<T, L>(
            s,
            starts[k] as int,
            if k + 1 < top {
                starts[k + 1] as int
            } else {
                cur_s
            },
        )
    };
}

lemma powersort_inv_empty(starts: [usize; 65], powers: [u32; 65], lo: int)
    ensures powersort_stack_inv(starts, powers, 0, lo, lo)
{}

lemma powersort_inv_top(starts: [usize; 65], powers: [u32; 65], top: int, lo: int, cur_s: int)
    requires 0 <= top && top <= 64 && powersort_stack_inv(starts, powers, top, lo, cur_s)
    ensures top == 0 ==> cur_s == lo
    ensures top > 0 ==> lo <= starts[top - 1] as int && starts[top - 1] as int < cur_s && powers[top - 1] as int >= top && powers[top - 1] <= 64
{}

lemma powersort_inv_pop(starts: [usize; 65], powers: [u32; 65], top: int, lo: int, cur_s: int)
    requires 0 < top && top <= 64 && powersort_stack_inv(starts, powers, top, lo, cur_s)
    ensures lo <= starts[top - 1] as int && starts[top - 1] as int < cur_s
    ensures powersort_stack_inv(starts, powers, top - 1, lo, starts[top - 1] as int)
{
    let t = top - 1;
    let mut k = t;
    while k > 0
        invariant 0 <= k && k <= t && forall q in k..t { starts[q] < starts[t] }
        decreases k
    {
        k -= 1;
    }
}

lemma powersort_inv_push(
    starts0: [usize; 65],
    powers0: [u32; 65],
    starts1: [usize; 65],
    powers1: [u32; 65],
    top: int,
    lo: int,
    cur_s: int,
    next_s: int,
    p: u32,
)
    requires 0 <= top && top <= 64 && lo <= cur_s && cur_s < next_s && p >= 1 && p <= 64
    requires powersort_stack_inv(starts0, powers0, top, lo, cur_s)
    requires top > 0 ==> powers0[top - 1] < p
    requires top < 64 ==> forall k in 0..top { starts1[k] == starts0[k] && powers1[k] == powers0[k] } && starts1[top] as int == cur_s && powers1[top] == p
    ensures top < 64
    ensures powersort_stack_inv(starts1, powers1, top + 1, lo, next_s)
{
    if top > 0 {
        assert top <= powers0[top - 1] as int && powers0[top - 1] < p && p <= 64 by {};
        assert starts1[0] == starts0[0] && starts1[top - 1] == starts0[top - 1] && powers1[top - 1] == powers0[top - 1] by {};
    } else {
        assert starts1[0] as int == cur_s && cur_s == lo by {};
    }

    assert forall q in 0..top + 1 {
        lo <= starts1[q] as int && starts1[q] as int < next_s && powers1[q] as int >= q + 1 && powers1[q] <= 64
    } by {};
    assert forall q in 0..top { starts1[q] < starts1[q + 1] && powers1[q] < powers1[q + 1] } by {};
}

lemma powersort_stack_empty<T, L: SortLess<T>>(s: Seq<T>, starts: [usize; 65], cur_s: int)
    ensures powersort_stack_ok::<T, L>(s, starts, 0, cur_s)
{}

lemma powersort_stack_push_cf<T, L: SortLess<T>>(
    s: Seq<T>,
    starts0: [usize; 65],
    starts1: [usize; 65],
    top: int,
    cur_s: int,
    cur_e: int,
)
    requires 0 <= top && top < 64
    requires forall k in 0..top { starts1[k] == starts0[k] }
    requires starts1[top] as int == cur_s
    requires cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(s, starts0, top, cur_s) && seq_sorted_range::<
        T,
        L
    >(s, cur_s, cur_e)
    ensures cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(s, starts1, top + 1, cur_e)
{
    if cell_free::<T>() && L::ordered() {
        assert forall q in 0..top {
            seq_sorted_range::<T, L>(
                s,
                starts1[q] as int,
                if q + 1 < top + 1 {
                    starts1[q + 1] as int
                } else {
                    cur_e
                },
            )
        } by {};
    }
}

lemma powersort_stack_pop_cf<T, L: SortLess<T>>(s: Seq<T>, starts: [usize; 65], top: int, cur_s: int)
    requires 0 <= top && top < 64
    requires cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(s, starts, top + 1, cur_s)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, starts[top] as int, cur_s) && powersort_stack_ok::<
        T,
        L
    >(s, starts, top, starts[top] as int)
{}

lemma powersort_inv_bounds(starts: [usize; 65], powers: [u32; 65], top: int, lo: int, cur_s: int)
    requires 0 <= top && top <= 64 && powersort_stack_inv(starts, powers, top, lo, cur_s)
    ensures forall k in 0..top { starts[k] as int < cur_s }
{}

lemma powersort_keep_stack_cf<T, L: SortLess<T>>(
    sb: Seq<T>,
    s1: Seq<T>,
    starts: [usize; 65],
    powers: [u32; 65],
    top: int,
    lo: int,
    cur_s: int,
    mlo: int,
    mhi: int,
)
    requires 0 <= top && top <= 64 && 0 <= mlo && mlo <= mhi && mhi <= sb.len() && s1.len() == sb.len() && cur_s <= mlo
    requires powersort_stack_inv(starts, powers, top, lo, cur_s)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, mlo, mhi)
    requires cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(sb, starts, top, cur_s)
    ensures cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(s1, starts, top, cur_s)
{
    if cell_free::<T>() && L::ordered() {
        powersort_inv_bounds(starts, powers, top, lo, cur_s);
        let mut k: int = 0;
        while k < top
            invariant 0 <= k && k <= top
            invariant forall q in 0..k {
                seq_sorted_range::<T, L>(
                    s1,
                    starts[q] as int,
                    if q + 1 < top {
                        starts[q + 1] as int
                    } else {
                        cur_s
                    },
                )
            }
            decreases top - k
        {
            let e = if k + 1 < top {
                starts[k + 1] as int
            } else {
                cur_s
            };
            seq_sorted_range_disjoint::<T, L>(s1, sb, mlo, mhi, starts[k] as int, e);
            k += 1;
        }
    }
}

fn stable_powersort_flush<T, L: SortLess<T>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    starts: [usize; 65],
    powers: [u32; 65],
    top0: usize,
    cur_s0: usize,
    less: L,
    buf: []mut T,
)
    requires lo <= cur_s0 && cur_s0 < hi && hi <= v.len() && hi <= isize::MAX as usize && top0 <= 64 && (buf.len() == 0 || sizeof(T) > 0)
    requires powersort_stack_inv(starts, powers, top0 as int, lo as int, cur_s0 as int)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), cur_s0 as int, hi as int) && powersort_stack_ok::<
        T,
        L
    >(v.view(), starts, top0 as int, cur_s0 as int)
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_perm_refl(s0);
    seq_stable_less_refl::<T, L>(s0);
    let mut top = top0;
    let mut cur_s = cur_s0;
    while top > 0
        invariant top <= 64 && lo <= cur_s && cur_s < hi
        invariant powersort_stack_inv(starts, powers, top as int, lo as int, cur_s as int)
        invariant v.view().len() == s0.len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0) && seq_sorted_range::<T, L>(
            v.view(),
            cur_s as int,
            hi as int,
        ) && powersort_stack_ok::<T, L>(v.view(), starts, top as int, cur_s as int)
        decreases top as int
    {
        powersort_inv_pop(starts, powers, top as int, lo as int, cur_s as int);
        top -= 1;
        let s = starts[top];
        ghost let sb_f = v.view();
        powersort_stack_pop_cf::<T, L>(sb_f, starts, top as int, cur_s as int);
        stable_merge_runs(v, s, cur_s, hi, less, buf);
        powersort_step_cf::<T, L>(s0, sb_f, v.view(), lo as int, hi as int, s as int, hi as int);
        powersort_keep_stack_cf::<T, L>(
            sb_f,
            v.view(),
            starts,
            powers,
            top as int,
            lo as int,
            s as int,
            s as int,
            hi as int,
        );
        cur_s = s;
    }
    powersort_inv_top(starts, powers, 0, lo as int, cur_s as int);
}

// Adaptive stable Powersort on `v[lo..hi]` using optional scratch buffer `buf`.
// Discovers natural runs via `stable_next_run`, computes Munro-Wild node powers to maintain a
// nearly optimal merge tree on a fixed stack, and merges via buffered merge or SymMerge fallback.
pub(package) fn stable_powersort<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L, buf: []mut T)
    requires lo <= hi && hi <= v.len() && hi <= isize::MAX as usize && (buf.len() == 0 || sizeof(T) > 0)
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    let n = hi - lo;
    if n < 2 {
        seq_eq_outside_refl(s0, lo as int, hi as int);
        seq_perm_refl(s0);
        seq_sorted_range_small::<T, L>(s0, lo as int, hi as int);
        seq_stable_less_refl::<T, L>(s0);
        return;
    }
    let mut starts: [usize; 65] = [0; 65];
    let mut powers: [u32; 65] = [0; 65];
    let mut top: usize = 0;
    let mut cur_s = lo;
    let mut cur_e = stable_next_run(v, lo, hi, lo, less);
    powersort_inv_empty(starts, powers, lo as int);
    powersort_stack_empty::<T, L>(v.view(), starts, cur_s as int);
    assert cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int) by {
        if cell_free::<T>() {
            seq_eq_outside_widen(v.view(), s0, lo as int, cur_e as int, lo as int, hi as int);
        }
    };
    while cur_e < hi
        invariant lo <= cur_s && cur_s < cur_e && cur_e <= hi && top <= 64
        invariant powersort_stack_inv(starts, powers, top as int, lo as int, cur_s as int)
        invariant v.view().len() == s0.len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0) && seq_sorted_range::<T, L>(
            v.view(),
            cur_s as int,
            cur_e as int,
        ) && powersort_stack_ok::<T, L>(v.view(), starts, top as int, cur_s as int)
        decreases hi as int - cur_e as int
    {
        let next_s = cur_e;
        ghost let sb_run = v.view();
        let next_e = stable_next_run(v, lo, hi, next_s, less);
        powersort_step_cf::<T, L>(s0, sb_run, v.view(), lo as int, hi as int, next_s as int, next_e as int);
        powersort_keep_stack_cf::<T, L>(
            sb_run,
            v.view(),
            starts,
            powers,
            top as int,
            lo as int,
            cur_s as int,
            next_s as int,
            next_e as int,
        );
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), cur_s as int, cur_e as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_disjoint::<T, L>(
                    v.view(),
                    sb_run,
                    next_s as int,
                    next_e as int,
                    cur_s as int,
                    cur_e as int,
                );
            }
        };
        let p = powersort_power(n, cur_s - lo, cur_e - lo, next_e - lo);
        while top > 0 && powers[top - 1] >= p
            invariant lo <= cur_s && cur_s < cur_e && cur_e == next_s && next_s < next_e && next_e <= hi && top <= 64
            invariant powersort_stack_inv(starts, powers, top as int, lo as int, cur_s as int)
            invariant v.view().len() == s0.len() && buf.view().len() == old(buf.view()).len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0)
            invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0) && seq_sorted_range::<
                T,
                L
            >(v.view(), cur_s as int, cur_e as int) && seq_sorted_range::<T, L>(v.view(), next_s as int, next_e as int) && powersort_stack_ok::<
                T,
                L
            >(v.view(), starts, top as int, cur_s as int)
            decreases top as int
        {
            powersort_inv_pop(starts, powers, top as int, lo as int, cur_s as int);
            top -= 1;
            let s = starts[top];
            ghost let sb_m = v.view();
            powersort_stack_pop_cf::<T, L>(sb_m, starts, top as int, cur_s as int);
            stable_merge_runs(v, s, cur_s, cur_e, less, buf);
            powersort_step_cf::<T, L>(s0, sb_m, v.view(), lo as int, hi as int, s as int, cur_e as int);
            powersort_keep_stack_cf::<T, L>(
                sb_m,
                v.view(),
                starts,
                powers,
                top as int,
                lo as int,
                s as int,
                s as int,
                cur_e as int,
            );
            assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), next_s as int, next_e as int) by {
                if cell_free::<T>() && L::ordered() {
                    seq_sorted_range_disjoint::<T, L>(
                        v.view(),
                        sb_m,
                        s as int,
                        cur_e as int,
                        next_s as int,
                        next_e as int,
                    );
                }
            };
            cur_s = s;
        }
        powersort_inv_top(starts, powers, top as int, lo as int, cur_s as int);
        ghost let starts0 = starts;
        ghost let powers0 = powers;
        starts[top] = cur_s;
        powers[top] = p;
        powersort_inv_push(starts0, powers0, starts, powers, top as int, lo as int, cur_s as int, next_s as int, p);
        powersort_stack_push_cf::<T, L>(v.view(), starts0, starts, top as int, cur_s as int, cur_e as int);
        top += 1;
        cur_s = next_s;
        cur_e = next_e;
    }
    ghost let sb_fl = v.view();
    stable_powersort_flush(v, lo, hi, starts, powers, top, cur_s, less, buf);
    powersort_step_cf::<T, L>(s0, sb_fl, v.view(), lo as int, hi as int, lo as int, hi as int);
}

fn has_natural_runs<T, L: SortLess<T>>(v: []mut T, n: usize, asc: usize, desc: usize, less: L) bool
    requires n <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    if asc >= 16 || desc >= 16 {
        return true;
    }
    if n < 128 {
        return false;
    }
    ghost let s0 = v.view();
    let mut mono: usize = 0;
    let stride = (n - 2) / 32;
    arith::div_mod((n - 2) as int, 32);
    for s in 0..32usize
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s0
    {
        arith::mul_le(s as int, 31, stride as int);
        let p = s * stride;
        let d0 = less.lt(&unsafe v.ptr[p + 1], &unsafe v.ptr[p]);
        let d1 = less.lt(&unsafe v.ptr[p + 2], &unsafe v.ptr[p + 1]);
        mono += (d0 == d1) as usize;
    }
    return mono >= 22;
}

pub(package) fn sort_stable_impl<T, A: Allocator, L: SortLess<T>>(v: []mut T, alloc0: A, less: L)
    requires sizeof(T) == 0 || v.len() as int <= isize::MAX as int / sizeof(T) as int
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), 0, v.view().len()) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    let n = v.len();
    if n < 2 {
        seq_perm_refl(s0);
        seq_sorted_range_small::<T, L>(s0, 0, n as int);
        seq_stable_less_refl::<T, L>(s0);
        return;
    }
    if n <= SORT_INSERTION_MAX {
        sort_insertion(v, 0, n, less);
        return;
    }
    let mut asc: usize = 1;
    while asc < n && !less.lt(&v[asc], &v[asc - 1])
        invariant 1 <= asc && asc <= n && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() && L::ordered() ==> forall k in 0..asc as int - 1 { !L::lt_spec(&s0[k + 1], &s0[k]) }
        decreases n as int - asc as int
    {
        asc += 1;
    }
    if asc == n {
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, L>(s0);
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s0, 0, n as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_from_less::<T, L>(s0, 0, n as int);
            }
        };
        return;
    }
    let mut desc: usize = 0;
    if asc == 1 {
        desc = 1;
        while desc < n && less.lt(&v[desc], &v[desc - 1])
            invariant 1 <= desc && desc <= n && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && L::ordered() ==> forall k in 0..desc as int - 1 {
                L::lt_spec(&s0[k + 1], &s0[k])
            }
            decreases n as int - desc as int
        {
            desc += 1;
        }
        if desc == n {
            seq_reverse_slice(v, 0, n);

            assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), 0, n as int) && seq_stable_less::<
                T,
                L
            >(v.view(), s0) by {
                if cell_free::<T>() && L::ordered() {
                    seq_eq_outside_from_take_skip(v.view(), s0, 0, n as int);
                    seq_stable_less_strict_desc_rev::<T, L>(less, s0, v.view(), 0, n as int);
                }
            };
            return;
        }
    }
    if sizeof(T) == 0 {
        if n <= isize::MAX as usize {
            stable_powersort(v, 0, n, less, unsafe SliceMut::<T> { ptr: null, len: 0 });
        } else {
            sort_insertion(v, 0, n, less);
        }
        return;
    }
    arith::mul_le(n as int, isize::MAX as int / sizeof(T) as int, sizeof(T) as int);
    arith::div_mod(isize::MAX as int, sizeof(T) as int);
    let mut alloc = alloc0;
    let buf_ptr = (unsafe alloc.alloc(n * sizeof(T), alignof(T))) as *mut T;
    let buf = unsafe SliceMut::<T> { ptr: buf_ptr, len: n };
    if sizeof(T) <= 64 && alignof(T) <= 8 && n > STABLE_QUICK_MIN && !has_natural_runs(v, n, asc, desc, less) {
        let depth = 2 * (64 - (n as u64).leading_zeros() as u32);
        stable_quick(v, 0, n, buf, less, depth);
    } else {
        stable_powersort(v, 0, n, less, buf);
    }
    unsafe alloc.dealloc(buf_ptr, n * sizeof(T), alignof(T));
}

@always_inline
pub(package) const fn slice_copy<T>(dst: []mut T, di: usize, src: []mut T, si: usize, count: usize)
    requires di <= dst.len() && count <= dst.len() - di && si <= src.len() && count <= src.len() - si
    requires count == 0 || sizeof(T) > 0
    ensures dst.view().len() == old(dst.view()).len()
    ensures forall k in 0..di as int { dst.view()[k] == old(dst.view())[k] }
    ensures forall k in di as int..di as int + count as int { dst.view()[k] == src.view()[si as int + (k - di as int)] }
    ensures forall k in di as int + count as int..old(dst.view()).len() as int { dst.view()[k] == old(dst.view())[k] }
    ensures src.view() == old(src.view())
    panics if false
{
    if count == 0 {
        return;
    }
    unsafe {
        memcpy(dst.ptr + di, src.ptr + si, count * sizeof(T));
    }
}

@always_inline
const fn slice_move<T>(v: []mut T, di: usize, si: usize, count: usize)
    requires di <= v.len() && count <= v.len() - di && si <= v.len() && count <= v.len() - si
    requires count == 0 || sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len()
    ensures forall k in 0..di as int { v.view()[k] == old(v.view())[k] }
    ensures forall k in di as int..di as int + count as int {
        v.view()[k] == old(v.view())[si as int + (k - di as int)]
    }
    ensures forall k in di as int + count as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    panics if false
{
    if count == 0 {
        return;
    }
    unsafe {
        memmove(v.ptr + di, v.ptr + si, count * sizeof(T));
    }
}

@opaque
spec fn rot_at<T>(s: Seq<T>, lo: int, hi: int, left: int, k: int) T
    requires 0 <= lo && lo <= hi && hi <= s.len() && 0 <= left && left <= hi - lo && 0 <= k && k < hi - lo
{
    let right = hi - lo - left;
    return if k < right {
        s[lo + left + k]
    } else {
        s[lo + k - right]
    };
}

lemma rot_at_lo<T>(s: Seq<T>, lo: int, hi: int, left: int, k: int)
    requires 0 <= lo && lo <= hi && hi <= s.len() && 0 <= left && left <= hi - lo && 0 <= k && k < hi - lo - left
    ensures rot_at(s, lo, hi, left, k) == s[lo + left + k]
{}

lemma rot_at_hi<T>(s: Seq<T>, lo: int, hi: int, left: int, k: int)
    requires 0 <= lo && lo <= hi && hi <= s.len() && 0 <= left && left <= hi - lo && hi - lo - left <= k && k < hi - lo
    ensures rot_at(s, lo, hi, left, k) == s[lo + k - (hi - lo - left)]
{}

lemma rot_finish_seq<T>(s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == s1.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    requires s1.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(s1, s0)
{
    let sub0 = s0.subrange(lo, hi);
    let a = sub0.take(left);
    let b = sub0.skip(left);
    assert sub0 == a.concat(b) by {};
    seq_perm_rotate(a, b);
    seq_perm_sym(a.concat(b), b.concat(a));
    seq_perm_sub(s1, s0, lo, hi);
}

lemma rot_finish_split<T>(s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == s1.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires forall k in 0..lo { s1[k] == s0[k] }
    requires forall k in hi..s0.len() as int { s1[k] == s0[k] }
    requires forall k in lo..hi - left { s1[k] == s0[k + left] }
    requires forall k in hi - left..hi { s1[k] == s0[k - (hi - lo - left)] }
    ensures s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    ensures s1.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(s1, s0)
{
    rot_finish_seq(s0, s1, lo, hi, left);
}

lemma rot_finish<T>(s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == s1.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires forall k in 0..lo { s1[k] == s0[k] }
    requires forall k in hi..s0.len() as int { s1[k] == s0[k] }
    requires forall k in lo..hi { s1[k] == rot_at(s0, lo, hi, left, k - lo) }
    ensures s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    ensures s1.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(s1, s0)
{
    rot_finish_seq(s0, s1, lo, hi, left);
}

lemma rot_trinity_after_rev<T>(s0: Seq<T>, sb: Seq<T>, s1: Seq<T>, lo: int, hi: int, left: int, a: int, d: int)
    requires s0.len() == sb.len() && sb.len() == s1.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires 0 <= a && a <= d && d <= hi - lo && a + d == hi - lo
    requires forall k in 0..lo { sb[k] == s0[k] }
    requires forall k in hi..s0.len() as int { sb[k] == s0[k] }
    requires forall k in lo..lo + a { sb[k] == rot_at(s0, lo, hi, left, k - lo) }
    requires forall k in lo + d..hi { sb[k] == rot_at(s0, lo, hi, left, k - lo) }
    requires forall k in lo + a..lo + d { sb[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
    requires s1.take(lo + a) == sb.take(lo + a) && s1.skip(lo + d) == sb.skip(lo + d)
    requires forall k in lo + a..lo + d { s1[k] == sb[2 * lo + a + d - 1 - k] }
    ensures s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    ensures s1.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(s1, s0)
{
    let mut k: int = 0;
    while k < lo
        invariant 0 <= k && k <= lo
        invariant forall q in 0..k { s1[q] == s0[q] }
        decreases lo - k
    {
        assert s1[k] == s1.take(lo + a)[k] && sb[k] == sb.take(lo + a)[k] by {};
        k += 1;
    }
    let mut r: int = hi;
    while r < s0.len() as int
        invariant hi <= r && r <= s0.len() as int
        invariant forall q in hi..r { s1[q] == s0[q] }
        decreases s0.len() as int - r
    {
        assert s1[r] == s1.skip(lo + d)[r - (lo + d)] && sb[r] == sb.skip(lo + d)[r - (lo + d)] by {};
        r += 1;
    }
    let mut j: int = lo;
    while j < hi
        invariant lo <= j && j <= hi
        invariant forall q in lo..j { s1[q] == rot_at(s0, lo, hi, left, q - lo) }
        decreases hi - j
    {
        if j < lo + a {
            assert s1[j] == s1.take(lo + a)[j] && sb[j] == sb.take(lo + a)[j] by {};
        } else if j >= lo + d {
            assert s1[j] == s1.skip(lo + d)[j - (lo + d)] && sb[j] == sb.skip(lo + d)[j - (lo + d)] by {};
        } else {
            let m = 2 * lo + a + d - 1 - j;
            assert m == lo + hi - 1 - j && hi - 1 - m == j - lo by {};
        }
        j += 1;
    }
    rot_finish(s0, s1, lo, hi, left);
}

lemma rot_buf_join<T>(s0: Seq<T>, b1: Seq<T>, v1: Seq<T>, v2: Seq<T>, lo: int, hi: int, left: int, left_shorter: bool)
    requires s0.len() == v1.len() && v1.len() == v2.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires left_shorter ==> left <= b1.len() && forall k in 0..left { b1[k] == s0[lo + k] } && forall k in 0..lo {
        v1[k] == s0[k]
    } && forall k in lo..hi - left { v1[k] == s0[k + left] } && forall k in hi - left..s0.len() as int {
        v1[k] == s0[k]
    } && forall k in 0..hi - left { v2[k] == v1[k] } && forall k in hi - left..hi { v2[k] == b1[k - (hi - left)] } && forall k in hi..s0.len() as int {
        v2[k] == v1[k]
    }
    requires !left_shorter ==> hi - lo - left <= b1.len() && forall k in 0..hi - lo - left {
        b1[k] == s0[lo + left + k]
    } && forall k in 0..hi - left { v1[k] == s0[k] } && forall k in hi - left..hi { v1[k] == s0[k - (hi - lo - left)] } && forall k in hi..s0.len() as int {
        v1[k] == s0[k]
    } && forall k in 0..lo { v2[k] == v1[k] } && forall k in lo..hi - left { v2[k] == b1[k - lo] } && forall k in hi - left..s0.len() as int {
        v2[k] == v1[k]
    }
    ensures v2.take(lo) == s0.take(lo) && v2.skip(hi) == s0.skip(hi)
    ensures v2.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(v2, s0)
{
    let right = hi - lo - left;
    let mut k: int = lo;
    while k < hi - left
        invariant lo <= k && k <= hi - left
        invariant forall q in lo..k { v2[q] == s0[q + left] }
        decreases hi - left - k
    {
        if !left_shorter {
            assert b1[k - lo] == s0[lo + left + (k - lo)] by {};
        }
        k += 1;
    }
    let mut j: int = hi - left;
    while j < hi
        invariant hi - left <= j && j <= hi
        invariant forall q in hi - left..j { v2[q] == s0[q - right] }
        decreases hi - j
    {
        if left_shorter {
            assert b1[j - (hi - left)] == s0[lo + (j - (hi - left))] by {};
        }
        j += 1;
    }
    rot_finish_split(s0, v2, lo, hi, left);
}

lemma rot_bridge_r_join<T>(s0: Seq<T>, b0: Seq<T>, v1: Seq<T>, v2: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == v1.len() && v1.len() == v2.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left < hi - lo - left
    requires hi - lo - 2 * left <= b0.len()
    requires forall k in 0..hi - lo - 2 * left { b0[k] == s0[lo + left + k] }
    requires forall k in 0..lo { v1[k] == s0[k] }
    requires forall k in hi..s0.len() as int { v1[k] == s0[k] }
    requires forall k in hi - 2 * left..hi - left { v1[k] == s0[k + left] }
    requires forall k in hi - left..hi { v1[k] == s0[k - (hi - lo - left)] }
    requires forall k in 0..lo { v2[k] == v1[k] }
    requires forall k in lo..hi - 2 * left { v2[k] == b0[k - lo] }
    requires forall k in hi - 2 * left..s0.len() as int { v2[k] == v1[k] }
    ensures v2.take(lo) == s0.take(lo) && v2.skip(hi) == s0.skip(hi)
    ensures v2.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(v2, s0)
{
    let mut k: int = lo;
    while k < hi - left
        invariant lo <= k && k <= hi - left
        invariant forall q in lo..k { v2[q] == s0[q + left] }
        decreases hi - left - k
    {
        if k < hi - 2 * left {
            assert b0[k - lo] == s0[lo + left + (k - lo)] by {};
        }
        k += 1;
    }
    rot_finish_split(s0, v2, lo, hi, left);
}

lemma rot_bridge_l_join<T>(s0: Seq<T>, b0: Seq<T>, v1: Seq<T>, v2: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == v1.len() && v1.len() == v2.len() && 0 <= lo && lo <= hi && hi <= s0.len() && hi - lo - left < left && left <= hi - lo
    requires 2 * left - (hi - lo) <= b0.len()
    requires forall k in 0..2 * left - (hi - lo) { b0[k] == s0[hi - left + k] }
    requires forall k in 0..lo { v1[k] == s0[k] }
    requires forall k in hi..s0.len() as int { v1[k] == s0[k] }
    requires forall k in lo..hi - left { v1[k] == s0[k + left] }
    requires forall k in hi - left..lo + 2 * (hi - lo - left) { v1[k] == s0[k - (hi - lo - left)] }
    requires forall k in 0..lo + 2 * (hi - lo - left) { v2[k] == v1[k] }
    requires forall k in lo + 2 * (hi - lo - left)..hi { v2[k] == b0[k - (lo + 2 * (hi - lo - left))] }
    requires forall k in hi..s0.len() as int { v2[k] == v1[k] }
    ensures v2.take(lo) == s0.take(lo) && v2.skip(hi) == s0.skip(hi)
    ensures v2.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(v2, s0)
{
    let right = hi - lo - left;
    let mid = lo + 2 * right;
    let mut k: int = hi - left;
    while k < hi
        invariant hi - left <= k && k <= hi
        invariant forall q in hi - left..k { v2[q] == s0[q - right] }
        decreases hi - k
    {
        if k >= mid {
            assert b0[k - mid] == s0[hi - left + (k - mid)] && hi - left + (k - mid) == k - right by {};
        }
        k += 1;
    }
    rot_finish_split(s0, v2, lo, hi, left);
}

lemma rot_trinity_mid_l<T>(s0: Seq<T>, s: Seq<T>, lo: int, hi: int, left: int, a: int, c: int, d: int)
    requires s0.len() == s.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires 0 <= a && a <= c && c <= d && d <= hi - lo && a + d == hi - lo && c == a + left && d - c <= 1
    requires forall k in lo + a..lo + c { s[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
    requires forall k in lo + c..lo + d { s[k] == s0[k] }
    ensures forall k in lo + a..lo + d { s[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
{
    if c < d {
        assert c + 1 == d && hi - 1 - (lo + c) == c - left && c - left < hi - lo - left by {};
        assert rot_at(s0, lo, hi, left, hi - 1 - (lo + c)) == s0[lo + c] by {};
    }
}

lemma rot_trinity_mid_r<T>(s0: Seq<T>, s: Seq<T>, lo: int, hi: int, left: int, a: int, b: int, d: int)
    requires s0.len() == s.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires 0 <= a && a <= b && b <= d && d <= hi - lo && a + d == hi - lo && d == b + (hi - lo - left) && b - a <= 1
    requires forall k in lo + a..lo + b { s[k] == s0[k] }
    requires forall k in lo + b..lo + d { s[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
    ensures forall k in lo + a..lo + d { s[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
{
    if a < b {
        let right = hi - lo - left;
        assert a + 1 == b && hi - 1 - (lo + a) == right + a && rot_at(s0, lo, hi, left, hi - 1 - (lo + a)) == s0[lo + a] by {};
    }
}

// In-place Trinity rotation (`v[lo..hi]` rotated left by `left`) when `left < right`:
// interleaves 4-pointer bridge swaps with a final reversal of the remaining suffix.
@noinline
const fn stable_rotate_trinity_l<T>(v: []mut T, lo: usize, hi: usize, left: usize)
    requires lo <= hi && hi <= v.len() && left <= hi - lo && left < hi - lo - left
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    let mut a: usize = 0;
    let mut b = left;
    let mut c = left;
    let mut d = n;
    let m1 = left / 2;
    for step in 0..m1
        invariant a == step && b == left - step && c == left + step && d == n - step
        invariant v.view().len() == s0.len()
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + d as int..hi as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + a as int..lo as int + b as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + b as int..lo as int + c as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
        }
        invariant forall k in lo as int + c as int..lo as int + d as int { v.view()[k] == s0[k] }
    {
        b -= 1;
        d -= 1;
        rot_at_lo(s0, lo as int, hi as int, left as int, a as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, d as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + b as int));
        rot_at_lo(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + c as int));
        unsafe {
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
        }
        a += 1;
        c += 1;
    }

    assert forall k in lo as int + a as int..lo as int + c as int {
        v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
    } by {
        if a < b {
            assert b as int == a as int + 1 && hi as int - 1 - (lo as int + a as int) == right as int + a as int by {};
            rot_at_hi(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + a as int));
        }
    };
    let m2 = (d - c) / 2;
    ghost let a0 = a;
    ghost let c0 = c;
    ghost let d0 = d;
    for step in 0..m2
        invariant a == a0 + step && c == c0 + step && d == d0 - step
        invariant a as int + d as int == n as int && c as int == a as int + left as int && c <= d
        invariant v.view().len() == s0.len()
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + d as int..hi as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + a as int..lo as int + c as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
        }
        invariant forall k in lo as int + c as int..lo as int + d as int { v.view()[k] == s0[k] }
    {
        d -= 1;
        rot_at_lo(s0, lo as int, hi as int, left as int, a as int);
        rot_at_lo(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + c as int));
        assert hi as int - 1 - (lo as int + a as int) == d as int by {};
        unsafe {
            let t = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = v.ptr[lo + a];
            v.ptr[lo + a] = t;
        }
        a += 1;
        c += 1;
    }
    ghost let sb = v.view();
    rot_trinity_mid_l(s0, sb, lo as int, hi as int, left as int, a as int, c as int, d as int);
    seq_reverse_slice(v, lo + a, lo + d);
    rot_trinity_after_rev(s0, sb, v.view(), lo as int, hi as int, left as int, a as int, d as int);
}

// In-place Trinity rotation (`v[lo..hi]` rotated left by `left`) when `right <= left`:
// symmetric 4-pointer bridge swaps favoring the shorter right segment, followed by a prefix reversal.
@noinline
const fn stable_rotate_trinity_r<T>(v: []mut T, lo: usize, hi: usize, left: usize)
    requires lo <= hi && hi <= v.len() && left <= hi - lo && hi - lo - left <= left
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    let mut a: usize = 0;
    let mut b = left;
    let mut c = left;
    let mut d = n;
    let m1 = right / 2;
    for step in 0..m1
        invariant a == step && b == left - step && c == left + step && d == n - step
        invariant v.view().len() == s0.len()
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + d as int..hi as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + a as int..lo as int + b as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + b as int..lo as int + c as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
        }
        invariant forall k in lo as int + c as int..lo as int + d as int { v.view()[k] == s0[k] }
    {
        b -= 1;
        d -= 1;
        rot_at_lo(s0, lo as int, hi as int, left as int, a as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, d as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + b as int));
        rot_at_lo(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + c as int));
        unsafe {
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
        }
        a += 1;
        c += 1;
    }

    assert forall k in lo as int + b as int..lo as int + d as int {
        v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
    } by {
        if c < d {
            assert d as int == c as int + 1 && hi as int - 1 - (lo as int + c as int) == c as int - left as int by {};
            rot_at_lo(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + c as int));
        }
    };
    let m2 = (b - a) / 2;
    ghost let a0 = a;
    ghost let b0 = b;
    ghost let d0 = d;
    for step in 0..m2
        invariant a == a0 + step && b == b0 - step && d == d0 - step
        invariant a as int + d as int == n as int && d as int == b as int + right as int && a <= b
        invariant v.view().len() == s0.len()
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + d as int..hi as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + a as int..lo as int + b as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + b as int..lo as int + d as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
        }
    {
        b -= 1;
        d -= 1;
        rot_at_hi(s0, lo as int, hi as int, left as int, d as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + b as int));
        assert hi as int - 1 - (lo as int + d as int) == a as int by {};
        unsafe {
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
        }
        a += 1;
    }
    ghost let sb = v.view();
    rot_trinity_mid_r(s0, sb, lo as int, hi as int, left as int, a as int, b as int, d as int);
    seq_reverse_slice(v, lo + a, lo + d);
    rot_trinity_after_rev(s0, sb, v.view(), lo as int, hi as int, left as int, a as int, d as int);
}

@noinline
const fn stable_rotate_bridge_r<T>(v: []mut T, lo: usize, hi: usize, left: usize, buf: []mut T)
    requires lo <= hi && hi <= v.len() && left <= hi - lo
    requires left < hi - lo - left && hi - lo - left - left <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    let bridge = right - left;
    slice_copy(buf, 0, v, lo + left, bridge);
    ghost let b0 = buf.view();
    let mut b = left;
    let mut c = right;
    let mut d = n;
    for step in 0..left
        invariant b == left - step && c == right - step && d == n - step
        invariant v.view().len() == s0.len() && buf.view() == b0
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + b as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + c as int..lo as int + right as int { v.view()[k] == s0[k + left as int] }
        invariant forall k in lo as int + right as int..lo as int + d as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + d as int..hi as int { v.view()[k] == s0[k - right as int] }
    {
        c -= 1;
        d -= 1;
        b -= 1;
        unsafe {
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = v.ptr[lo + b];
        }
    }
    ghost let v1 = v.view();
    slice_copy(v, lo, buf, 0, bridge);
    rot_bridge_r_join(s0, b0, v1, v.view(), lo as int, hi as int, left as int);
}

@noinline
const fn stable_rotate_bridge_l<T>(v: []mut T, lo: usize, hi: usize, left: usize, buf: []mut T)
    requires lo <= hi && hi <= v.len() && left <= hi - lo
    requires hi - lo - left < left && left - (hi - lo - left) <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    let bridge = left - right;
    slice_copy(buf, 0, v, lo + right, bridge);
    ghost let b0 = buf.view();
    let mut a: usize = 0;
    let mut b = left;
    let mut c = right;
    for step in 0..right
        invariant a == step && b == left + step && c == right + step
        invariant v.view().len() == s0.len() && buf.view() == b0
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int { v.view()[k] == s0[k + left as int] }
        invariant forall k in lo as int + a as int..lo as int + right as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + right as int..lo as int + c as int { v.view()[k] == s0[k - right as int] }
        invariant forall k in lo as int + b as int..hi as int { v.view()[k] == s0[k] }
    {
        unsafe {
            v.ptr[lo + c] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + b];
        }
        a += 1;
        b += 1;
        c += 1;
    }
    ghost let v1 = v.view();
    slice_copy(v, lo + (n - bridge), buf, 0, bridge);
    rot_bridge_l_join(s0, b0, v1, v.view(), lo as int, hi as int, left as int);
}

pub(package) const fn stable_rotate_slice<T>(v: []mut T, lo: usize, hi: usize, left: usize, buf: []mut T)
    requires lo <= hi && hi <= v.len() && left <= hi - lo
    requires buf.len() == 0 || sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    if left == 0 || right == 0 {
        rot_finish_seq(s0, v.view(), lo as int, hi as int, left as int);
        return;
    }
    let room = buf.len();
    if left <= right && left <= room {
        slice_copy(buf, 0, v, lo, left);
        ghost let b1 = buf.view();
        slice_move(v, lo, lo + left, right);
        ghost let v1 = v.view();
        slice_copy(v, lo + right, buf, 0, left);
        rot_buf_join(s0, b1, v1, v.view(), lo as int, hi as int, left as int, true);
        return;
    }
    if right < left && right <= room {
        slice_copy(buf, 0, v, lo + left, right);
        ghost let b1 = buf.view();
        slice_move(v, lo + right, lo, left);
        ghost let v1 = v.view();
        slice_copy(v, lo, buf, 0, right);
        rot_buf_join(s0, b1, v1, v.view(), lo as int, hi as int, left as int, false);
        return;
    }
    if left < right && right - left <= room {
        stable_rotate_bridge_r(v, lo, hi, left, buf);
        return;
    }
    if right < left && left - right <= room {
        stable_rotate_bridge_l(v, lo, hi, left, buf);
        return;
    }
    if left < right {
        stable_rotate_trinity_l(v, lo, hi, left);
    } else {
        stable_rotate_trinity_r(v, lo, hi, left);
    }
}

@opaque
spec fn seq_filter_pred<T, P: SortPivotPred<T>>(s: Seq<T>, piv: T, keep: bool) Seq<T>
    decreases s.len()
{
    if s.len() == 0 {
        return Seq::<T>::empty();
    }
    let rest = seq_filter_pred::<T, P>(s.skip(1), piv, keep);
    if P::holds(&s[0], &piv) == keep {
        return Seq::<T>::empty().push(s[0]).concat(rest);
    }
    return rest;
}

lemma seq_filter_pred_empty<T, P: SortPivotPred<T>>(piv: T, keep: bool)
    ensures seq_filter_pred::<T, P>(Seq::<T>::empty(), piv, keep) == Seq::<T>::empty()
{}

lemma seq_filter_pred_concat<T, P: SortPivotPred<T>>(a: Seq<T>, b: Seq<T>, piv: T, keep: bool)
    ensures seq_filter_pred::<T, P>(a.concat(b), piv, keep) == seq_filter_pred::<T, P>(a, piv, keep).concat(
        seq_filter_pred::<T, P>(b, piv, keep),
    )
    decreases a.len()
{
    if a.len() == 0 {
        assert a.concat(b) == b by {};
    } else {
        assert a.concat(b).skip(1) == a.skip(1).concat(b) && a.concat(b)[0] == a[0] by {};
        seq_filter_pred_concat::<T, P>(a.skip(1), b, piv, keep);
        let ra = seq_filter_pred::<T, P>(a.skip(1), piv, keep);
        let rb = seq_filter_pred::<T, P>(b, piv, keep);
        if P::holds(&a[0], &piv) == keep {
            let one = Seq::<T>::empty().push(a[0]);
            assert one.concat(ra.concat(rb)) == one.concat(ra).concat(rb) by {};
        }
    }
}

lemma seq_filter_pred_push<T, P: SortPivotPred<T>>(a: Seq<T>, x: T, piv: T, keep: bool)
    ensures seq_filter_pred::<T, P>(a.push(x), piv, keep) == if P::holds(&x, &piv) == keep {
        seq_filter_pred::<T, P>(a, piv, keep).push(x)
    } else {
        seq_filter_pred::<T, P>(a, piv, keep)
    }
{
    let one = Seq::<T>::empty().push(x);
    assert a.push(x) == a.concat(one) && one[0] == x && one.skip(1) == Seq::<T>::empty() by {};
    seq_filter_pred_empty::<T, P>(piv, keep);
    seq_filter_pred_concat::<T, P>(a, one, piv, keep);
    if P::holds(&x, &piv) == keep {
        assert seq_filter_pred::<T, P>(one, piv, keep) == one && seq_filter_pred::<T, P>(a, piv, keep).concat(one) == seq_filter_pred::<
            T,
            P
        >(a, piv, keep).push(x) by {};
    } else {
        assert seq_filter_pred::<T, P>(one, piv, keep) == Seq::<T>::empty() && seq_filter_pred::<T, P>(a, piv, keep).concat(
            Seq::<T>::empty(),
        ) == seq_filter_pred::<T, P>(a, piv, keep) by {};
    }
}

lemma seq_filter_pred_all<T, P: SortPivotPred<T>>(s: Seq<T>, piv: T, keep: bool)
    ensures forall i in 0..seq_filter_pred::<T, P>(s, piv, keep).len() as int {
        P::holds(&seq_filter_pred::<T, P>(s, piv, keep)[i], &piv) == keep
    }
    decreases s.len()
{
    if s.len() > 0 {
        seq_filter_pred_all::<T, P>(s.skip(1), piv, keep);
    }
}

lemma seq_filter_pred_perm<T, P: SortPivotPred<T>>(s: Seq<T>, piv: T)
    ensures seq_perm(seq_filter_pred::<T, P>(s, piv, true).concat(seq_filter_pred::<T, P>(s, piv, false)), s)
    decreases s.len()
{
    if s.len() == 0 {
        seq_perm_refl(s);
    } else {
        let rest = s.skip(1);
        let one = Seq::<T>::empty().push(s[0]);
        assert s == one.concat(rest) by {};
        seq_filter_pred_perm::<T, P>(rest, piv);
        let rt = seq_filter_pred::<T, P>(rest, piv, true);
        let rf = seq_filter_pred::<T, P>(rest, piv, false);
        seq_perm_refl(one);
        seq_perm_concat(one, rt.concat(rf), one, rest);
        if P::holds(&s[0], &piv) {
            assert one.concat(rt).concat(rf) == one.concat(rt.concat(rf)) by {};
        } else {
            seq_perm_rotate(one, rt);
            seq_perm_sym(one.concat(rt), rt.concat(one));
            seq_perm_refl(rf);
            seq_perm_concat(rt.concat(one), rf, one.concat(rt), rf);

            assert rt.concat(one.concat(rf)) == rt.concat(one).concat(rf) && one.concat(rt).concat(rf) == one.concat(
                rt.concat(rf),
            ) by {};
            seq_perm_trans(rt.concat(one.concat(rf)), one.concat(rt.concat(rf)), s);
        }
    }
}

lemma seq_filter_pred_below_x<T, L: SortLess<T>>(less: L, s: Seq<T>, piv: T, x: T)
    requires L::ordered()
    ensures L::lt_spec(&x, &piv) ==> seq_filter_less::<T, L>(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, true), x) == seq_filter_less::<
        T,
        L
    >(s, x) && seq_filter_less::<T, L>(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, false), x) == Seq::<T>::empty()
    ensures !L::lt_spec(&x, &piv) ==> seq_filter_less::<T, L>(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, true), x) == Seq::<
        T
    >::empty() && seq_filter_less::<T, L>(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, false), x) == seq_filter_less::<
        T,
        L
    >(s, x)
    decreases s.len()
{
    if s.len() > 0 {
        seq_filter_pred_below_x::<T, L>(less, s.skip(1), piv, x);
        let ft = seq_filter_pred::<T, BelowLess<T, L>>(s.skip(1), piv, true);
        let ff = seq_filter_pred::<T, BelowLess<T, L>>(s.skip(1), piv, false);
        let one = Seq::<T>::empty().push(s[0]);
        if less_equiv::<T, L>(&s[0], &x) {
            if L::lt_spec(&x, &piv) && !L::lt_spec(&s[0], &piv) {
                less.lt_neg_trans(&x, &s[0], &piv);
            }
            if !L::lt_spec(&x, &piv) && L::lt_spec(&s[0], &piv) {
                less.lt_neg_trans(&s[0], &x, &piv);
            }
        }
        if L::lt_spec(&s[0], &piv) {
            seq_filter_less_concat::<T, L>(one, ft, x);
            seq_filter_less_head::<T, L>(one, x);
            seq_filter_less_head::<T, L>(s, x);
            assert one[0] == s[0] && one.skip(1) == Seq::<T>::empty() by {};
        } else {
            seq_filter_less_concat::<T, L>(one, ff, x);
            seq_filter_less_head::<T, L>(one, x);
            seq_filter_less_head::<T, L>(s, x);
            assert one[0] == s[0] && one.skip(1) == Seq::<T>::empty() by {};
        }
    }
}

lemma seq_filter_pred_below_stable<T, L: SortLess<T>>(less: L, s: Seq<T>, piv: T)
    requires L::ordered()
    ensures seq_stable_less::<T, L>(
        seq_filter_pred::<T, BelowLess<T, L>>(s, piv, true).concat(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, false)),
        s,
    )
{
    let ft = seq_filter_pred::<T, BelowLess<T, L>>(s, piv, true);
    let ff = seq_filter_pred::<T, BelowLess<T, L>>(s, piv, false);
    seq_filter_pred_perm::<T, BelowLess<T, L>>(s, piv);
    let n = s.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { seq_filter_less::<T, L>(ft.concat(ff), s[q]) == seq_filter_less::<T, L>(s, s[q]) }
        decreases n - i
    {
        seq_filter_less_concat::<T, L>(ft, ff, s[i]);
        seq_filter_pred_below_x::<T, L>(less, s, piv, s[i]);
        i += 1;
    }
}

lemma seq_filter_pred_upto_x<T, L: SortLess<T>>(less: L, s: Seq<T>, piv: T, x: T)
    requires L::ordered()
    ensures !L::lt_spec(&piv, &x) ==> seq_filter_less::<T, L>(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, true), x) == seq_filter_less::<
        T,
        L
    >(s, x) && seq_filter_less::<T, L>(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, false), x) == Seq::<T>::empty()
    ensures L::lt_spec(&piv, &x) ==> seq_filter_less::<T, L>(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, true), x) == Seq::<
        T
    >::empty() && seq_filter_less::<T, L>(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, false), x) == seq_filter_less::<
        T,
        L
    >(s, x)
    decreases s.len()
{
    if s.len() > 0 {
        seq_filter_pred_upto_x::<T, L>(less, s.skip(1), piv, x);
        let ft = seq_filter_pred::<T, UpToLess<T, L>>(s.skip(1), piv, true);
        let ff = seq_filter_pred::<T, UpToLess<T, L>>(s.skip(1), piv, false);
        let one = Seq::<T>::empty().push(s[0]);
        if less_equiv::<T, L>(&s[0], &x) {
            if !L::lt_spec(&piv, &x) && L::lt_spec(&piv, &s[0]) {
                less.lt_neg_trans(&piv, &x, &s[0]);
            }
            if L::lt_spec(&piv, &x) && !L::lt_spec(&piv, &s[0]) {
                less.lt_neg_trans(&piv, &s[0], &x);
            }
        }
        if !L::lt_spec(&piv, &s[0]) {
            seq_filter_less_concat::<T, L>(one, ft, x);
            seq_filter_less_head::<T, L>(one, x);
            seq_filter_less_head::<T, L>(s, x);
            assert one[0] == s[0] && one.skip(1) == Seq::<T>::empty() by {};
        } else {
            seq_filter_less_concat::<T, L>(one, ff, x);
            seq_filter_less_head::<T, L>(one, x);
            seq_filter_less_head::<T, L>(s, x);
            assert one[0] == s[0] && one.skip(1) == Seq::<T>::empty() by {};
        }
    }
}

lemma seq_filter_pred_upto_stable<T, L: SortLess<T>>(less: L, s: Seq<T>, piv: T)
    requires L::ordered()
    ensures seq_stable_less::<T, L>(
        seq_filter_pred::<T, UpToLess<T, L>>(s, piv, true).concat(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, false)),
        s,
    )
{
    let ft = seq_filter_pred::<T, UpToLess<T, L>>(s, piv, true);
    let ff = seq_filter_pred::<T, UpToLess<T, L>>(s, piv, false);
    seq_filter_pred_perm::<T, UpToLess<T, L>>(s, piv);
    let n = s.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { seq_filter_less::<T, L>(ft.concat(ff), s[q]) == seq_filter_less::<T, L>(s, s[q]) }
        decreases n - i
    {
        seq_filter_less_concat::<T, L>(ft, ff, s[i]);
        seq_filter_pred_upto_x::<T, L>(less, s, piv, s[i]);
        i += 1;
    }
}

lemma part_base_step_perm<T>(vl: Seq<T>, br: Seq<T>, tail: Seq<T>, go: bool)
    requires tail.len() > 0
    ensures go ==> seq_perm(vl.push(tail[0]).concat(br).concat(tail.skip(1)), vl.concat(br).concat(tail))
    ensures !go ==> vl.concat(br.push(tail[0])).concat(tail.skip(1)) == vl.concat(br).concat(tail)
{
    let one = Seq::<T>::empty().push(tail[0]);
    assert tail == one.concat(tail.skip(1)) by {};
    if go {
        assert vl.push(tail[0]).concat(br).concat(tail.skip(1)) == vl.concat(one.concat(br)).concat(tail.skip(1)) by {};
        assert vl.concat(br).concat(tail) == vl.concat(br.concat(one)).concat(tail.skip(1)) by {};
        seq_perm_rotate(br, one);
        seq_perm_sym(br.concat(one), one.concat(br));
        seq_perm_refl(vl);
        seq_perm_refl(tail.skip(1));
        seq_perm_concat(vl, one.concat(br), vl, br.concat(one));
        seq_perm_concat(vl.concat(one.concat(br)), tail.skip(1), vl.concat(br.concat(one)), tail.skip(1));
    } else {
        assert br.push(tail[0]).concat(tail.skip(1)) == br.concat(tail) by {};
    }
}

lemma part_base_step_subranges<T>(
    s0: Seq<T>,
    v0: Seq<T>,
    v1: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
    go: bool,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i < hi - lo && hi - lo <= b0.len()
    requires v0.len() == s0.len() && v1.len() == s0.len() && b1.len() == b0.len()
    requires v0[lo + i] == s0[lo + i] && b1 == b0.update(i - m, v0[lo + i]) && v1 == v0.update(lo + m, b1[i - m])
    ensures go ==> v1.subrange(lo, lo + m + 1) == v0.subrange(lo, lo + m).push(s0[lo + i]) && b1.subrange(0, i - m) == b0.subrange(
        0,
        i - m,
    )
    ensures !go ==> v1.subrange(lo, lo + m) == v0.subrange(lo, lo + m) && b1.subrange(0, i + 1 - m) == b0.subrange(
        0,
        i - m,
    ).push(s0[lo + i])
{
    assert b1[i - m] == s0[lo + i] by {};
    if go {
        let lhs = v1.subrange(lo, lo + m + 1);
        let rhs = v0.subrange(lo, lo + m).push(s0[lo + i]);
        assert lhs.len() == m + 1 && rhs.len() == m + 1 && forall q in 0..m + 1 { lhs[q] == rhs[q] } by {};

        assert b1.subrange(0, i - m).len() == i - m && b0.subrange(0, i - m).len() == i - m && forall q in 0..i - m {
            b1.subrange(0, i - m)[q] == b0.subrange(0, i - m)[q]
        } by {};
    } else {
        assert v1.subrange(lo, lo + m).len() == m && v0.subrange(lo, lo + m).len() == m && forall q in 0..m {
            v1.subrange(lo, lo + m)[q] == v0.subrange(lo, lo + m)[q]
        } by {};
        let lhs = b1.subrange(0, i + 1 - m);
        let rhs = b0.subrange(0, i - m).push(s0[lo + i]);
        assert lhs.len() == i + 1 - m && rhs.len() == i + 1 - m && forall q in 0..i + 1 - m { lhs[q] == rhs[q] } by {};
    }
}

@opaque
spec fn part_split<T, P: SortPivotPred<T>>(v: Seq<T>, s0: Seq<T>, pv: Seq<T>, lo: int, r: int, hi: int) bool
    requires 0 <= lo && lo <= r && r <= hi && hi <= s0.len() && v.len() == s0.len() && pv.len() >= 1
{
    return v.subrange(lo, r) == seq_filter_pred::<T, P>(s0.subrange(lo, hi), pv[0], true) && v.subrange(r, hi) == seq_filter_pred::<
        T,
        P
    >(s0.subrange(lo, hi), pv[0], false);
}

@opaque
spec fn part_base_perm<T>(v: Seq<T>, buf: Seq<T>, s0: Seq<T>, lo: int, hi: int, i: int, m: int) bool
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i <= hi - lo && hi - lo <= buf.len() && v.len() == s0.len()
{
    return seq_perm(
        v.subrange(lo, lo + m).concat(buf.subrange(0, i - m)).concat(s0.subrange(lo + i, hi)),
        s0.subrange(lo, hi),
    );
}

@opaque
spec fn part_base_inv<T, P: SortPivotPred<T>>(
    v: Seq<T>,
    buf: Seq<T>,
    s0: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
) bool
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i <= hi - lo && hi - lo <= buf.len() && v.len() == s0.len() && pv.len() >= 1
{
    return v.subrange(lo, lo + m) == seq_filter_pred::<T, P>(s0.subrange(lo, lo + i), pv[0], true) && buf.subrange(
        0,
        i - m,
    ) == seq_filter_pred::<T, P>(s0.subrange(lo, lo + i), pv[0], false);
}

lemma part_base_init<T, P: SortPivotPred<T>>(s0: Seq<T>, buf: Seq<T>, pv: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && hi - lo <= buf.len() && pv.len() >= 1
    ensures part_base_perm(s0, buf, s0, lo, hi, 0, 0)
    ensures part_base_inv::<T, P>(s0, buf, s0, pv, lo, hi, 0, 0)
{
    seq_filter_pred_empty::<T, P>(pv[0], true);
    seq_filter_pred_empty::<T, P>(pv[0], false);
    assert s0.subrange(lo, lo) == Seq::<T>::empty() && buf.subrange(0, 0) == Seq::<T>::empty() by {};
    assert Seq::<T>::empty().concat(Seq::<T>::empty()).concat(s0.subrange(lo, hi)) == s0.subrange(lo, hi) by {};
    seq_perm_refl(s0.subrange(lo, hi));
}

lemma part_base_step_perm_state<T>(
    s0: Seq<T>,
    v0: Seq<T>,
    v1: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
    go: bool,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i < hi - lo && hi - lo <= b0.len()
    requires v0.len() == s0.len() && v1.len() == s0.len() && b1.len() == b0.len()
    requires v0[lo + i] == s0[lo + i] && b1 == b0.update(i - m, v0[lo + i]) && v1 == v0.update(lo + m, b1[i - m])
    requires part_base_perm(v0, b0, s0, lo, hi, i, m)
    ensures part_base_perm(
        v1,
        b1,
        s0,
        lo,
        hi,
        i + 1,
        m + if go {
            1
        } else {
            0
        },
    )
{
    part_base_step_subranges(s0, v0, v1, b0, b1, lo, hi, i, m, go);
    let vl = v0.subrange(lo, lo + m);
    let br = b0.subrange(0, i - m);
    let tail = s0.subrange(lo + i, hi);
    assert tail[0] == s0[lo + i] && tail.skip(1) == s0.subrange(lo + i + 1, hi) by {};
    part_base_step_perm(vl, br, tail, go);
    if go {
        seq_perm_trans(
            vl.push(tail[0]).concat(br).concat(tail.skip(1)),
            vl.concat(br).concat(tail),
            s0.subrange(lo, hi),
        );
    }
}

lemma part_base_step_inv_state<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    v0: Seq<T>,
    v1: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
    go: bool,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i < hi - lo && hi - lo <= b0.len() && pv.len() >= 1
    requires v0.len() == s0.len() && v1.len() == s0.len() && b1.len() == b0.len()
    requires v0[lo + i] == s0[lo + i] && b1 == b0.update(i - m, v0[lo + i]) && v1 == v0.update(lo + m, b1[i - m])
    requires go == P::holds(&s0[lo + i], &pv[0]) && part_base_inv::<T, P>(v0, b0, s0, pv, lo, hi, i, m)
    ensures part_base_inv::<T, P>(
        v1,
        b1,
        s0,
        pv,
        lo,
        hi,
        i + 1,
        m + if go {
            1
        } else {
            0
        },
    )
{
    part_base_step_subranges(s0, v0, v1, b0, b1, lo, hi, i, m, go);
    assert s0.subrange(lo, lo + i + 1) == s0.subrange(lo, lo + i).push(s0[lo + i]) by {};
    seq_filter_pred_push::<T, P>(s0.subrange(lo, lo + i), s0[lo + i], pv[0], true);
    seq_filter_pred_push::<T, P>(s0.subrange(lo, lo + i), s0[lo + i], pv[0], false);
}

lemma part_base_step_cf<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    v0: Seq<T>,
    v1: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
    go: bool,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i < hi - lo && hi - lo <= b0.len() && pv.len() >= 1
    requires v0.len() == s0.len() && v1.len() == s0.len() && b1.len() == b0.len()
    requires cell_free::<T>() ==> seq_eq_outside(v0, s0, lo, hi)
    requires cell_free::<T>() ==> forall q in lo + i..hi { v0[q] == s0[q] }
    requires cell_free::<T>() ==> b1 == b0.update(i - m, v0[lo + i]) && v1 == v0.update(lo + m, b1[i - m])
    requires cell_free::<T>() ==> part_base_perm(v0, b0, s0, lo, hi, i, m)
    requires cell_free::<T>() && P::pure() ==> go == P::holds(&s0[lo + i], &pv[0]) && part_base_inv::<T, P>(
        v0,
        b0,
        s0,
        pv,
        lo,
        hi,
        i,
        m,
    )
    ensures cell_free::<T>() ==> seq_eq_outside(v1, s0, lo, hi) && forall q in lo + i + 1..hi { v1[q] == s0[q] }
    ensures cell_free::<T>() ==> part_base_perm(
        v1,
        b1,
        s0,
        lo,
        hi,
        i + 1,
        m + if go {
            1
        } else {
            0
        },
    )
    ensures cell_free::<T>() && P::pure() ==> part_base_inv::<T, P>(
        v1,
        b1,
        s0,
        pv,
        lo,
        hi,
        i + 1,
        m + if go {
            1
        } else {
            0
        },
    )
{
    if cell_free::<T>() {
        seq_eq_outside_update(v0, s0, lo, hi, lo + m, b1[i - m]);
        part_base_step_perm_state(s0, v0, v1, b0, b1, lo, hi, i, m, go);
        if P::pure() {
            part_base_step_inv_state::<T, P>(s0, v0, v1, b0, b1, pv, lo, hi, i, m, go);
        }
    }
}

lemma part_base_finish_perm<T>(s0: Seq<T>, v_mid: Seq<T>, b_fin: Seq<T>, v_fin: Seq<T>, lo: int, hi: int, m: int)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= hi - lo && hi - lo <= b_fin.len()
    requires v_mid.len() == s0.len() && v_fin.len() == s0.len()
    requires seq_eq_outside(v_mid, s0, lo, hi) && part_base_perm(v_mid, b_fin, s0, lo, hi, hi - lo, m)
    requires forall k in 0..lo + m { v_fin[k] == v_mid[k] } && forall k in lo + m..hi {
        v_fin[k] == b_fin[k - (lo + m)]
    } && forall k in hi..s0.len() as int { v_fin[k] == v_mid[k] }
    ensures seq_eq_outside(v_fin, s0, lo, hi) && seq_perm(v_fin, s0)
{
    assert seq_eq_outside(v_fin, v_mid, lo, hi) by {};
    seq_eq_outside_trans(v_fin, v_mid, s0, lo, hi);
    let vl = v_mid.subrange(lo, lo + m);
    let br = b_fin.subrange(0, hi - lo - m);
    assert v_fin.subrange(lo, lo + m) == vl && v_fin.subrange(lo + m, hi) == br by {};
    assert v_fin.subrange(lo, hi) == vl.concat(br) && vl.concat(br).concat(s0.subrange(hi, hi)) == vl.concat(br) by {};
    let mut k: int = 0;
    while k < lo
        invariant 0 <= k && k <= lo && forall q in 0..k { v_fin.take(lo)[q] == s0.take(lo)[q] }
        decreases lo - k
    {
        seq_eq_outside_at(v_fin, s0, lo, hi, k);
        k += 1;
    }
    assert v_fin.take(lo) == s0.take(lo) by {};
    let tail = s0.len() - hi;
    let mut j: int = 0;
    while j < tail
        invariant 0 <= j && j <= tail && forall q in 0..j { v_fin.skip(hi)[q] == s0.skip(hi)[q] }
        decreases tail - j
    {
        seq_eq_outside_at(v_fin, s0, lo, hi, hi + j);
        j += 1;
    }
    assert v_fin.skip(hi) == s0.skip(hi) by {};
    seq_perm_sub(v_fin, s0, lo, hi);
}

lemma part_base_finish_split<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    v_mid: Seq<T>,
    b_fin: Seq<T>,
    v_fin: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    m: int,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= hi - lo && hi - lo <= b_fin.len() && pv.len() >= 1
    requires v_mid.len() == s0.len() && v_fin.len() == s0.len()
    requires part_base_inv::<T, P>(v_mid, b_fin, s0, pv, lo, hi, hi - lo, m)
    requires forall k in 0..lo + m { v_fin[k] == v_mid[k] } && forall k in lo + m..hi {
        v_fin[k] == b_fin[k - (lo + m)]
    }
    ensures part_split::<T, P>(v_fin, s0, pv, lo, lo + m, hi)
{
    assert v_fin.subrange(lo, lo + m) == v_mid.subrange(lo, lo + m) && v_fin.subrange(lo + m, hi) == b_fin.subrange(
        0,
        hi - lo - m,
    ) by {};
}

lemma part_base_finish_cf<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    v_mid: Seq<T>,
    b_fin: Seq<T>,
    v_fin: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    m: int,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= hi - lo && hi - lo <= b_fin.len() && pv.len() >= 1
    requires v_mid.len() == s0.len() && v_fin.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(v_mid, s0, lo, hi)
    requires cell_free::<T>() ==> forall k in 0..lo + m { v_fin[k] == v_mid[k] } && forall k in lo + m..hi {
        v_fin[k] == b_fin[k - (lo + m)]
    } && forall k in hi..s0.len() as int { v_fin[k] == v_mid[k] }
    requires cell_free::<T>() ==> part_base_perm(v_mid, b_fin, s0, lo, hi, hi - lo, m)
    requires cell_free::<T>() && P::pure() ==> part_base_inv::<T, P>(v_mid, b_fin, s0, pv, lo, hi, hi - lo, m)
    ensures cell_free::<T>() ==> seq_eq_outside(v_fin, s0, lo, hi) && seq_perm(v_fin, s0)
    ensures cell_free::<T>() && P::pure() ==> part_split::<T, P>(v_fin, s0, pv, lo, lo + m, hi)
{
    if cell_free::<T>() {
        part_base_finish_perm(s0, v_mid, b_fin, v_fin, lo, hi, m);
        if P::pure() {
            part_base_finish_split::<T, P>(s0, v_mid, b_fin, v_fin, pv, lo, hi, m);
        }
    }
}

lemma part_join_lhs1<T>(s1: Seq<T>, s2: Seq<T>, s3: Seq<T>, lo: int, l: int, h: int, r: int, hi: int)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s1.len() && s2.len() == s1.len() && s3.len() == s1.len()
    requires forall q in lo..h { s2[q] == s1[q] }
    requires s3.take(l) == s2.take(l) && s3.subrange(l, r) == s2.subrange(l, r).skip(h - l).concat(
        s2.subrange(l, r).take(h - l),
    )
    ensures s3.subrange(lo, l + (r - h)) == s1.subrange(lo, l).concat(s2.subrange(h, r))
{
    let m = l + (r - h);
    let a1 = s1.subrange(lo, l);
    let a2 = s2.subrange(h, r);
    assert s2.subrange(l, r).skip(h - l) == a2 by {};
    let lhs1 = s3.subrange(lo, m);
    let rhs1 = a1.concat(a2);
    let mut i1: int = 0;
    while i1 < m - lo
        invariant 0 <= i1 && i1 <= m - lo && forall q in 0..i1 { lhs1[q] == rhs1[q] }
        decreases m - lo - i1
    {
        if lo + i1 < l {
            assert lhs1[i1] == s3.take(l)[lo + i1] && s2.take(l)[lo + i1] == s2[lo + i1] && rhs1[i1] == s1[lo + i1] by {};
        } else {
            let off = lo + i1 - l;
            assert lhs1[i1] == s3.subrange(l, r)[off] && rhs1[i1] == a2[off] by {};
        }
        i1 += 1;
    }
    assert lhs1.len() == m - lo && rhs1.len() == m - lo by {};
}

lemma part_join_lhs2<T>(s1: Seq<T>, s2: Seq<T>, s3: Seq<T>, lo: int, l: int, h: int, r: int, hi: int)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s1.len() && s2.len() == s1.len() && s3.len() == s1.len()
    requires forall q in lo..h { s2[q] == s1[q] }
    requires s3.skip(r) == s2.skip(r) && s3.subrange(l, r) == s2.subrange(l, r).skip(h - l).concat(
        s2.subrange(l, r).take(h - l),
    )
    ensures s3.subrange(l + (r - h), hi) == s1.subrange(l, h).concat(s2.subrange(r, hi))
{
    let m = l + (r - h);
    let b1 = s1.subrange(l, h);
    let b2 = s2.subrange(r, hi);
    assert s2.subrange(l, r).take(h - l) == b1 by {};
    let lhs2 = s3.subrange(m, hi);
    let rhs2 = b1.concat(b2);
    let mut i2: int = 0;
    while i2 < hi - m
        invariant 0 <= i2 && i2 <= hi - m && forall q in 0..i2 { lhs2[q] == rhs2[q] }
        decreases hi - m - i2
    {
        if m + i2 < r {
            let off = m + i2 - l;
            assert lhs2[i2] == s3.subrange(l, r)[off] && off == r - h + i2 && rhs2[i2] == b1[i2] by {};
        } else {
            let off = m + i2 - r;
            assert lhs2[i2] == s3.skip(r)[off] && s2.skip(r)[off] == s2[r + off] && rhs2[i2] == b2[off] by {};
        }
        i2 += 1;
    }
    assert lhs2.len() == hi - m && rhs2.len() == hi - m by {};
}

lemma part_join_subranges<T>(s0: Seq<T>, s1: Seq<T>, s2: Seq<T>, s3: Seq<T>, lo: int, l: int, h: int, r: int, hi: int)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s0.len()
    requires s1.len() == s0.len() && s2.len() == s0.len() && s3.len() == s0.len()
    requires seq_eq_outside(s1, s0, lo, h) && seq_eq_outside(s2, s1, h, hi)
    requires s3.take(l) == s2.take(l) && s3.skip(r) == s2.skip(r)
    requires s3.subrange(l, r) == s2.subrange(l, r).skip(h - l).concat(s2.subrange(l, r).take(h - l))
    ensures s1.subrange(h, hi) == s0.subrange(h, hi)
    ensures s3.subrange(lo, l + (r - h)) == s1.subrange(lo, l).concat(s2.subrange(h, r))
    ensures s3.subrange(l + (r - h), hi) == s1.subrange(l, h).concat(s2.subrange(r, hi))
{
    let mut k = h;
    while k < hi
        invariant h <= k && k <= hi && forall q in h..k { s1[q] == s0[q] }
        decreases hi - k
    {
        seq_eq_outside_at(s1, s0, lo, h, k);
        k += 1;
    }
    assert s1.subrange(h, hi) == s0.subrange(h, hi) by {};
    let mut j = lo;
    while j < h
        invariant lo <= j && j <= h && forall q in lo..j { s2[q] == s1[q] }
        decreases h - j
    {
        seq_eq_outside_at(s2, s1, h, hi, j);
        j += 1;
    }
    part_join_lhs1(s1, s2, s3, lo, l, h, r, hi);
    part_join_lhs2(s1, s2, s3, lo, l, h, r, hi);
}

lemma part_join_split<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    s3: Seq<T>,
    pv: Seq<T>,
    lo: int,
    l: int,
    h: int,
    r: int,
    hi: int,
)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s0.len() && pv.len() >= 1
    requires s1.len() == s0.len() && s2.len() == s0.len() && s3.len() == s0.len()
    requires s1.subrange(h, hi) == s0.subrange(h, hi)
    requires s3.subrange(lo, l + (r - h)) == s1.subrange(lo, l).concat(s2.subrange(h, r))
    requires s3.subrange(l + (r - h), hi) == s1.subrange(l, h).concat(s2.subrange(r, hi))
    requires part_split::<T, P>(s1, s0, pv, lo, l, h) && part_split::<T, P>(s2, s1, pv, h, r, hi)
    ensures part_split::<T, P>(s3, s0, pv, lo, l + (r - h), hi)
{
    assert s0.subrange(lo, hi) == s0.subrange(lo, h).concat(s0.subrange(h, hi)) by {};
    seq_filter_pred_concat::<T, P>(s0.subrange(lo, h), s0.subrange(h, hi), pv[0], true);
    seq_filter_pred_concat::<T, P>(s0.subrange(lo, h), s0.subrange(h, hi), pv[0], false);
}

lemma part_join_cf<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    s3: Seq<T>,
    pv: Seq<T>,
    lo: int,
    l: int,
    h: int,
    r: int,
    hi: int,
)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s0.len() && pv.len() >= 1
    requires s1.len() == s0.len() && s2.len() == s0.len() && s3.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, h) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s2, s1, h, hi) && seq_perm(s2, s1)
    requires cell_free::<T>() ==> s3.take(l) == s2.take(l) && s3.skip(r) == s2.skip(r) && seq_perm(s3, s2)
    requires cell_free::<T>() ==> s3.subrange(l, r) == s2.subrange(l, r).skip(h - l).concat(
        s2.subrange(l, r).take(h - l),
    )
    requires cell_free::<T>() && P::pure() ==> part_split::<T, P>(s1, s0, pv, lo, l, h) && part_split::<T, P>(
        s2,
        s1,
        pv,
        h,
        r,
        hi,
    )
    ensures cell_free::<T>() ==> seq_eq_outside(s3, s0, lo, hi) && seq_perm(s3, s0)
    ensures cell_free::<T>() && P::pure() ==> part_split::<T, P>(s3, s0, pv, lo, l + (r - h), hi)
{
    if cell_free::<T>() {
        seq_perm_trans(s2, s1, s0);
        seq_perm_trans(s3, s2, s0);
        seq_eq_outside_from_take_skip(s3, s2, l, r);
        seq_eq_outside_widen(s1, s0, lo, h, lo, hi);
        seq_eq_outside_widen(s2, s1, h, hi, lo, hi);
        seq_eq_outside_widen(s3, s2, l, r, lo, hi);
        seq_eq_outside_trans(s2, s1, s0, lo, hi);
        seq_eq_outside_trans(s3, s2, s0, lo, hi);
        if P::pure() {
            part_join_subranges(s0, s1, s2, s3, lo, l, h, r, hi);
            part_join_split::<T, P>(s0, s1, s2, s3, pv, lo, l, h, r, hi);
        }
    }
}

@always_inline
fn stable_partition_base<T, P: SortPivotPred<T>>(v: []mut T, lo: usize, hi: usize, piv: []mut T, left: P, buf: []mut T) usize
    requires lo <= hi && hi <= v.len() && hi - lo <= buf.len() && piv.len() >= 1 && sizeof(T) > 0
    ensures |r| lo <= r && r <= hi && v.view().len() == old(v.view()).len() && piv.view().len() == old(piv.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures |r| cell_free::<T>() ==> piv.view() == old(piv.view()) && seq_eq_outside(
        v.view(),
        old(v.view()),
        lo as int,
        hi as int,
    ) && seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && P::pure() ==> part_split::<T, P>(
        v.view(),
        old(v.view()),
        old(piv.view()),
        lo as int,
        r as int,
        hi as int,
    )
    panics if true
{
    ghost let s0 = v.view();
    ghost let p0 = piv.view();
    seq_eq_outside_refl(s0, lo as int, hi as int);
    part_base_init::<T, P>(s0, buf.view(), p0, lo as int, hi as int);
    let mut l: usize = lo;
    let mut r: usize = 0;
    let mut k: usize = lo;
    while k < hi
        invariant lo <= l && l <= k && k <= hi && r == k - l
        invariant v.view().len() == s0.len() && piv.view().len() == p0.len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> piv.view() == p0 && seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> forall q in k as int..hi as int { v.view()[q] == s0[q] }
        invariant cell_free::<T>() ==> part_base_perm(
            v.view(),
            buf.view(),
            s0,
            lo as int,
            hi as int,
            (k - lo) as int,
            (l - lo) as int,
        )
        invariant cell_free::<T>() && P::pure() ==> part_base_inv::<T, P>(
            v.view(),
            buf.view(),
            s0,
            p0,
            lo as int,
            hi as int,
            (k - lo) as int,
            (l - lo) as int,
        )
        decreases hi as int - k as int
    {
        let go = left.test(&unsafe v.ptr[k], &unsafe piv.ptr[0]);
        ghost let v_pre = v.view();
        ghost let b_pre = buf.view();
        slice_copy_one(buf, r, v, k);
        slice_copy_one(v, l, buf, r);
        part_base_step_cf::<T, P>(
            s0,
            v_pre,
            v.view(),
            b_pre,
            buf.view(),
            p0,
            lo as int,
            hi as int,
            (k - lo) as int,
            (l - lo) as int,
            go,
        );
        l = l.wrapping_add(go as usize);
        r = r.wrapping_add((!go) as usize);
        k = k.wrapping_add(1);
    }
    ghost let v_mid = v.view();
    slice_copy(v, l, buf, 0, r);
    part_base_finish_cf::<T, P>(s0, v_mid, buf.view(), v.view(), p0, lo as int, hi as int, (l - lo) as int);
    return l;
}

fn stable_partition_pivot<T, P: SortPivotPred<T>>(v: []mut T, lo: usize, hi: usize, piv: []mut T, left: P, buf: []mut T) usize
    requires lo <= hi && hi <= v.len() && piv.len() >= 1 && buf.len() >= 1 && sizeof(T) > 0
    ensures |r| lo <= r && r <= hi && v.view().len() == old(v.view()).len() && piv.view().len() == old(piv.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures |r| cell_free::<T>() ==> piv.view() == old(piv.view()) && seq_eq_outside(
        v.view(),
        old(v.view()),
        lo as int,
        hi as int,
    ) && seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && P::pure() ==> part_split::<T, P>(
        v.view(),
        old(v.view()),
        old(piv.view()),
        lo as int,
        r as int,
        hi as int,
    )
    decreases hi as int - lo as int
    panics if true
{
    let n = hi - lo;
    if n > buf.len() {
        ghost let s0 = v.view();
        ghost let p0 = piv.view();
        let h = lo + n / 2;
        let l = stable_partition_pivot(v, lo, h, piv, left, buf);
        ghost let s1 = v.view();
        let r = stable_partition_pivot(v, h, hi, piv, left, buf);
        ghost let s2 = v.view();
        stable_rotate_slice(v, l, r, h - l, buf);
        part_join_cf::<T, P>(s0, s1, s2, v.view(), p0, lo as int, l as int, h as int, r as int, hi as int);
        return l + (r - h);
    }
    return stable_partition_base(v, lo, hi, piv, left, buf);
}

fn stable_pivot<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, piv: []mut T, buf: []mut T, less: L) bool
    requires lo < hi && hi <= v.len() && hi - lo > STABLE_QUICK_MIN && piv.len() >= 1 && buf.len() >= 32 && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && piv.view().len() == old(piv.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    let n = hi - lo;
    let room = buf.len();
    let mut s: usize = 9;
    if n > STABLE_SAMPLE_MIN {
        s = 32;
        while s <= 2048 && s <= room / 2 && s as u64 * s as u64 * s as u64 < n as u64
            invariant 32 <= s && s <= room && s <= n
            decreases room as int - s as int
        {
            s = s * 2;
        }
    }
    let d = n / s;
    arith::div_mod(n as int, s as int);
    for k in 0..s
        invariant v.view().len() == old(v.view()).len() && piv.view().len() == old(piv.view()).len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> v.view() == old(v.view())
    {
        arith::mul_le(k as int, s as int - 1, d as int);
        slice_copy_one(buf, k, v, lo + k * d);
    }
    sort_unstable(buf, 0, s, less);
    slice_copy_one(piv, 0, buf, s / 2);
    return s == 9 || less.lt(&unsafe buf.ptr[0], &unsafe buf.ptr[s - 1]);
}

lemma quick_part_below_ord<T, L: SortLess<T>>(
    less: L,
    sb: Seq<T>,
    s1: Seq<T>,
    piv0: T,
    lo: int,
    a: int,
    hi: int,
    has_max: bool,
    mx0: T,
)
    requires L::ordered() && 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len()
    requires seq_perm(s1.subrange(lo, hi), sb.subrange(lo, hi))
    requires forall q in lo..a { L::lt_spec(&s1[q], &piv0) }
    requires forall q in a..hi { !L::lt_spec(&s1[q], &piv0) }
    requires has_max ==> !L::lt_spec(&piv0, &mx0) && forall q in lo..hi { !L::lt_spec(&mx0, &sb[q]) }
    requires !has_max ==> forall q in lo..hi { !L::lt_spec(&piv0, &sb[q]) }
    ensures seq_sorted_range::<T, L>(s1, a, hi) && range_le::<T, L>(s1, lo, a, a, hi)
{
    let mut k = a;
    while k < hi
        invariant a <= k && k <= hi
        invariant forall q in a..k { !L::lt_spec(&piv0, &s1[q]) && !L::lt_spec(&s1[q], &piv0) }
        decreases hi - k
    {
        seq_perm_sub_has(s1, sb, lo, hi, k);
        if has_max {
            less.lt_neg_trans(&piv0, &mx0, &s1[k]);
        }
        k += 1;
    }
    let mut i = a;
    while i < hi - 1
        invariant a <= i && (hi - 1 < a || i <= hi - 1)
        invariant forall q in a..i { !L::lt_spec(&s1[q + 1], &s1[q]) }
        decreases hi - i
    {
        less.lt_neg_trans(&s1[i + 1], &piv0, &s1[i]);
        i += 1;
    }
    let mut x = lo;
    while x < a
        invariant lo <= x && x <= a
        invariant forall p in lo..x { forall q in a..hi { !L::lt_spec(&s1[q], &s1[p]) } }
        decreases a - x
    {
        let mut y = a;
        while y < hi
            invariant a <= y && y <= hi
            invariant forall q in a..y { !L::lt_spec(&s1[q], &s1[x]) }
            decreases hi - y
        {
            if L::lt_spec(&s1[y], &s1[x]) {
                less.lt_trans(&s1[y], &s1[x], &piv0);
            }
            y += 1;
        }
        x += 1;
    }
}

lemma part_split_below_stable<T, L: SortLess<T>>(less: L, sb: Seq<T>, s1: Seq<T>, pv: Seq<T>, lo: int, a: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len() && pv.len() >= 1
    requires seq_eq_outside(s1, sb, lo, hi) && part_split::<T, BelowLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures seq_stable_less::<T, L>(s1, sb)
{
    let sub = sb.subrange(lo, hi);
    assert s1.subrange(lo, hi) == s1.subrange(lo, a).concat(s1.subrange(a, hi)) by {};
    seq_filter_pred_below_stable::<T, L>(less, sub, pv[0]);
    seq_stable_less_sub::<T, L>(less, s1, sb, lo, hi);
}

lemma part_split_below_bounds<T, L: SortLess<T>>(sb: Seq<T>, s1: Seq<T>, pv: Seq<T>, lo: int, a: int, hi: int)
    requires 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len() && pv.len() >= 1
    requires part_split::<T, BelowLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures forall q in lo..a { L::lt_spec(&s1[q], &pv[0]) }
    ensures forall q in a..hi { !L::lt_spec(&s1[q], &pv[0]) }
{
    let sub = sb.subrange(lo, hi);
    seq_filter_pred_all::<T, BelowLess<T, L>>(sub, pv[0], true);
    seq_filter_pred_all::<T, BelowLess<T, L>>(sub, pv[0], false);
    let mut k = lo;
    while k < a
        invariant lo <= k && k <= a && forall q in lo..k { L::lt_spec(&s1[q], &pv[0]) }
        decreases a - k
    {
        assert s1[k] == s1.subrange(lo, a)[k - lo] by {};
        k += 1;
    }
    let mut j = a;
    while j < hi
        invariant a <= j && j <= hi && forall q in a..j { !L::lt_spec(&s1[q], &pv[0]) }
        decreases hi - j
    {
        assert s1[j] == s1.subrange(a, hi)[j - a] by {};
        j += 1;
    }
}

lemma part_split_upto_stable<T, L: SortLess<T>>(less: L, sb: Seq<T>, s1: Seq<T>, pv: Seq<T>, lo: int, a: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len() && pv.len() >= 1
    requires seq_eq_outside(s1, sb, lo, hi) && part_split::<T, UpToLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures seq_stable_less::<T, L>(s1, sb)
{
    let sub = sb.subrange(lo, hi);
    assert s1.subrange(lo, hi) == s1.subrange(lo, a).concat(s1.subrange(a, hi)) by {};
    seq_filter_pred_upto_stable::<T, L>(less, sub, pv[0]);
    seq_stable_less_sub::<T, L>(less, s1, sb, lo, hi);
}

lemma part_split_upto_bounds<T, L: SortLess<T>>(sb: Seq<T>, s1: Seq<T>, pv: Seq<T>, lo: int, a: int, hi: int)
    requires 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len() && pv.len() >= 1
    requires part_split::<T, UpToLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures forall q in lo..a { !L::lt_spec(&pv[0], &s1[q]) }
    ensures forall q in a..hi { L::lt_spec(&pv[0], &s1[q]) }
{
    let sub = sb.subrange(lo, hi);
    seq_filter_pred_all::<T, UpToLess<T, L>>(sub, pv[0], true);
    seq_filter_pred_all::<T, UpToLess<T, L>>(sub, pv[0], false);
    let mut k = lo;
    while k < a
        invariant lo <= k && k <= a && forall q in lo..k { !L::lt_spec(&pv[0], &s1[q]) }
        decreases a - k
    {
        assert s1[k] == s1.subrange(lo, a)[k - lo] by {};
        k += 1;
    }
    let mut j = a;
    while j < hi
        invariant a <= j && j <= hi && forall q in a..j { L::lt_spec(&pv[0], &s1[q]) }
        decreases hi - j
    {
        assert s1[j] == s1.subrange(a, hi)[j - a] by {};
        j += 1;
    }
}

lemma quick_part_below_cf<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    sb: Seq<T>,
    s1: Seq<T>,
    pv: Seq<T>,
    lo: int,
    a: int,
    hi: int,
    hi0: int,
    has_max: bool,
    mv: Seq<T>,
)
    requires 0 <= lo && lo <= a && a <= hi && hi <= hi0 && hi0 <= s0.len() && sb.len() == s0.len() && s1.len() == s0.len() && pv.len() >= 1 && mv.len() >= 1
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi0) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, lo, hi) && seq_perm(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(sb, s0) && seq_sorted_range::<T, L>(
        sb,
        hi,
        hi0,
    ) && range_le::<T, L>(sb, lo, hi, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> part_split::<T, BelowLess<T, L>>(s1, sb, pv, lo, a, hi)
    requires cell_free::<T>() && L::ordered() && has_max ==> !L::lt_spec(&pv[0], &mv[0]) && forall q in lo..hi {
        !L::lt_spec(&mv[0], &sb[q])
    }
    requires cell_free::<T>() && L::ordered() && !has_max ==> forall q in lo..hi { !L::lt_spec(&pv[0], &sb[q]) }
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi0) && seq_perm(s1, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0) && seq_sorted_range::<T, L>(s1, a, hi0) && range_le::<
        T,
        L
    >(s1, lo, a, a, hi0)
{
    if cell_free::<T>() {
        seq_perm_trans(s1, sb, s0);
        seq_eq_outside_widen(s1, sb, lo, hi, lo, hi0);
        seq_eq_outside_trans(s1, sb, s0, lo, hi0);
        if L::ordered() {
            part_split_below_stable::<T, L>(less, sb, s1, pv, lo, a, hi);
            part_split_below_bounds::<T, L>(sb, s1, pv, lo, a, hi);
            seq_stable_less_trans::<T, L>(s1, sb, s0);
            seq_eq_outside_perm_sub(s1, sb, lo, hi);
            quick_part_below_ord::<T, L>(less, sb, s1, pv[0], lo, a, hi, has_max, mv[0]);
            seq_sorted_range_disjoint::<T, L>(s1, sb, lo, hi, hi, hi0);
            range_le_perm_left::<T, L>(s1, sb, lo, hi, lo, hi, hi, hi0);
            range_le_sub::<T, L>(s1, lo, hi, hi, hi0, a, hi, hi, hi0);
            seq_sorted_range_join_le::<T, L>(s1, a, hi, hi0);
            range_le_sub::<T, L>(s1, lo, hi, hi, hi0, lo, a, hi, hi0);
            range_le_join_right::<T, L>(s1, lo, a, a, hi, hi0);
        }
    }
}

lemma quick_part_upto_ord<T, L: SortLess<T>>(less: L, s1: Seq<T>, piv0: T, lo: int, a: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= a && a <= hi && hi <= s1.len()
    requires forall q in lo..a { !L::lt_spec(&piv0, &s1[q]) }
    requires forall q in a..hi { L::lt_spec(&piv0, &s1[q]) }
    ensures range_le::<T, L>(s1, lo, a, a, hi)
{
    let mut x = lo;
    while x < a
        invariant lo <= x && x <= a
        invariant forall p in lo..x { forall q in a..hi { !L::lt_spec(&s1[q], &s1[p]) } }
        decreases a - x
    {
        let mut y = a;
        while y < hi
            invariant a <= y && y <= hi
            invariant forall q in a..y { !L::lt_spec(&s1[q], &s1[x]) }
            decreases hi - y
        {
            if L::lt_spec(&s1[y], &s1[x]) {
                less.lt_trans(&piv0, &s1[y], &s1[x]);
            }
            y += 1;
        }
        x += 1;
    }
}

lemma quick_part_upto_cf<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    sb: Seq<T>,
    s1: Seq<T>,
    pv: Seq<T>,
    lo: int,
    a: int,
    hi: int,
    hi0: int,
)
    requires 0 <= lo && lo <= a && a <= hi && hi <= hi0 && hi0 <= s0.len() && sb.len() == s0.len() && s1.len() == s0.len() && pv.len() >= 1
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi0) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, lo, hi) && seq_perm(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(sb, s0) && seq_sorted_range::<T, L>(
        sb,
        hi,
        hi0,
    ) && range_le::<T, L>(sb, lo, hi, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> part_split::<T, UpToLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi0) && seq_perm(s1, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0) && seq_sorted_range::<T, L>(
        s1,
        hi,
        hi0,
    ) && range_le::<T, L>(s1, lo, hi, hi, hi0) && range_le::<T, L>(s1, lo, a, a, hi) && forall q in lo..a {
        !L::lt_spec(&pv[0], &s1[q])
    }
{
    if cell_free::<T>() {
        seq_perm_trans(s1, sb, s0);
        seq_eq_outside_widen(s1, sb, lo, hi, lo, hi0);
        seq_eq_outside_trans(s1, sb, s0, lo, hi0);
        if L::ordered() {
            part_split_upto_stable::<T, L>(less, sb, s1, pv, lo, a, hi);
            part_split_upto_bounds::<T, L>(sb, s1, pv, lo, a, hi);
            seq_stable_less_trans::<T, L>(s1, sb, s0);
            seq_sorted_range_disjoint::<T, L>(s1, sb, lo, hi, hi, hi0);
            range_le_perm_left::<T, L>(s1, sb, lo, hi, lo, hi, hi, hi0);
            quick_part_upto_ord::<T, L>(less, s1, pv[0], lo, a, hi);
        }
    }
}

lemma range_le_disjoint<T, L: SortLess<T>>(
    s2: Seq<T>,
    s1: Seq<T>,
    mlo: int,
    mhi: int,
    a0: int,
    a1: int,
    b0: int,
    b1: int,
)
    requires seq_eq_outside(s2, s1, mlo, mhi) && range_le::<T, L>(s1, a0, a1, b0, b1)
    requires (a1 <= mlo || mhi <= a0) && (b1 <= mlo || mhi <= b0)
    ensures range_le::<T, L>(s2, a0, a1, b0, b1)
{
    let mut x = a0;
    while x < a1
        invariant a0 <= x && x <= a1
        invariant forall p in a0..x { forall q in b0..b1 { !L::lt_spec(&s2[q], &s2[p]) } }
        decreases a1 - x
    {
        seq_eq_outside_at(s2, s1, mlo, mhi, x);
        let mut y = b0;
        while y < b1
            invariant b0 <= y && y <= b1 && forall q in b0..y { !L::lt_spec(&s2[q], &s2[x]) }
            decreases b1 - y
        {
            seq_eq_outside_at(s2, s1, mlo, mhi, y);
            y += 1;
        }
        x += 1;
    }
}

lemma quick_join_right_cf<T, L: SortLess<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    piv0: T,
    lo: int,
    a: int,
    hi: int,
    hi0: int,
)
    requires 0 <= lo && lo <= a && a <= hi && hi <= hi0 && hi0 <= s0.len() && s1.len() == s0.len() && s2.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi0) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s2, s1, a, hi) && seq_perm(s2, s1)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0) && seq_stable_less::<T, L>(s2, s1)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s1, hi, hi0) && seq_sorted_range::<T, L>(
        s2,
        a,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s1, lo, hi, hi, hi0) && range_le::<T, L>(
        s1,
        lo,
        a,
        a,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> forall q in lo..a { !L::lt_spec(&piv0, &s1[q]) }
    ensures cell_free::<T>() ==> seq_eq_outside(s2, s0, lo, hi0) && seq_perm(s2, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s2, s0) && seq_sorted_range::<T, L>(s2, a, hi0) && range_le::<
        T,
        L
    >(s2, lo, a, a, hi0) && forall q in lo..a { !L::lt_spec(&piv0, &s2[q]) }
{
    if cell_free::<T>() {
        seq_perm_trans(s2, s1, s0);
        seq_eq_outside_widen(s2, s1, a, hi, lo, hi0);
        seq_eq_outside_trans(s2, s1, s0, lo, hi0);
        if L::ordered() {
            seq_stable_less_trans::<T, L>(s2, s1, s0);
            seq_sorted_range_disjoint::<T, L>(s2, s1, a, hi, hi, hi0);
            range_le_perm_right::<T, L>(s2, s1, a, hi, lo, a, a, hi);
            range_le_sub::<T, L>(s1, lo, hi, hi, hi0, a, hi, hi, hi0);
            range_le_perm_left::<T, L>(s2, s1, a, hi, a, hi, hi, hi0);
            seq_sorted_range_join_le::<T, L>(s2, a, hi, hi0);
            range_le_sub::<T, L>(s1, lo, hi, hi, hi0, lo, a, hi, hi0);
            range_le_disjoint::<T, L>(s2, s1, a, hi, lo, a, hi, hi0);
            range_le_join_right::<T, L>(s2, lo, a, a, hi, hi0);
            let mut k = lo;
            while k < a
                invariant lo <= k && k <= a && forall q in lo..k { !L::lt_spec(&piv0, &s2[q]) }
                decreases a - k
            {
                seq_eq_outside_at(s2, s1, a, hi, k);
                k += 1;
            }
        }
    }
}

lemma quick_finish_prefix_cf<T, L: SortLess<T>>(s0: Seq<T>, sb: Seq<T>, s1: Seq<T>, lo: int, hi: int, hi0: int)
    requires 0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s0.len() && sb.len() == s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi0) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, lo, hi) && seq_perm(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(sb, s0) && seq_stable_less::<T, L>(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, hi, hi0) && seq_sorted_range::<T, L>(
        s1,
        lo,
        hi,
    ) && range_le::<T, L>(sb, lo, hi, hi, hi0)
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi0) && seq_perm(s1, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0) && seq_sorted_range::<T, L>(
        s1,
        lo,
        hi0,
    )
{
    if cell_free::<T>() {
        seq_perm_trans(s1, sb, s0);
        seq_eq_outside_widen(s1, sb, lo, hi, lo, hi0);
        seq_eq_outside_trans(s1, sb, s0, lo, hi0);
        if L::ordered() {
            seq_stable_less_trans::<T, L>(s1, sb, s0);
            seq_sorted_range_disjoint::<T, L>(s1, sb, lo, hi, hi, hi0);
            range_le_perm_left::<T, L>(s1, sb, lo, hi, lo, hi, hi, hi0);
            seq_sorted_range_join_le::<T, L>(s1, lo, hi, hi0);
        }
    }
}

// Depth-bounded stable quicksort loop (`glidesort`-style) over `v[lo..hi0]` using scratch `buf`
// to stably partition around a pivot; drops into `stable_powersort` when recursion budget `depth0` hits 0.
@always_inline
fn stable_quick_loop<T, L: SortLess<T>>(
    v: []mut T,
    lo: usize,
    hi0: usize,
    buf: []mut T,
    piv: []mut T,
    mx: []mut T,
    less: L,
    depth0: u32,
)
    requires lo <= hi0 && hi0 <= v.len() && hi0 <= isize::MAX as usize && sizeof(T) > 0 && sizeof(T) <= 64 && buf.len() >= 64 && piv.len() >= 1 && mx.len() >= 1
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len() && piv.view().len() == old(piv.view()).len() && mx.view().len() == old(mx.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi0 as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi0 as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    decreases 2 * depth0 as int
    panics if true
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, lo as int, hi0 as int);
    seq_perm_refl(s0);
    seq_stable_less_refl::<T, L>(s0);
    seq_sorted_range_small::<T, L>(s0, hi0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo as int, hi0 as int, hi0 as int, hi0 as int);
    let mut hi = hi0;
    let mut depth = depth0;
    let mut has_max = false;
    while hi - lo > 1
        invariant lo <= hi && hi <= hi0 && depth <= depth0
        invariant v.view().len() == s0.len() && buf.view().len() == old(buf.view()).len() && piv.view().len() == old(piv.view()).len() && mx.view().len() == old(mx.view()).len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi0 as int) && seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0) && seq_sorted_range::<T, L>(
            v.view(),
            hi as int,
            hi0 as int,
        ) && range_le::<T, L>(v.view(), lo as int, hi as int, hi as int, hi0 as int)
        invariant cell_free::<T>() && L::ordered() && has_max ==> forall q in lo as int..hi as int {
            !L::lt_spec(&mx.view()[0], &v.view()[q])
        }
        decreases depth as int
    {
        if hi - lo <= STABLE_QUICK_MIN || depth == 0 || !stable_pivot(v, lo, hi, piv, buf, less) {
            ghost let sb_p = v.view();
            stable_powersort(v, lo, hi, less, buf);
            quick_finish_prefix_cf::<T, L>(s0, sb_p, v.view(), lo as int, hi as int, hi0 as int);
            return;
        }
        depth -= 1;
        ghost let pv = piv.view();
        if has_max && !less.lt(&unsafe piv.ptr[0], &unsafe mx.ptr[0]) {
            ghost let sb_b = v.view();
            ghost let mv = mx.view();
            let a = if hi - lo <= buf.len() {
                stable_partition_base(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf)
            } else {
                stable_partition_pivot(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf)
            };
            quick_part_below_cf::<T, L>(
                less,
                s0,
                sb_b,
                v.view(),
                pv,
                lo as int,
                a as int,
                hi as int,
                hi0 as int,
                true,
                mv,
            );
            hi = a;
            has_max = false;
            continue;
        }
        ghost let sb_u = v.view();
        let a = if hi - lo <= buf.len() {
            stable_partition_base(v, lo, hi, piv, UpToLess::<T, L> { less: less }, buf)
        } else {
            stable_partition_pivot(v, lo, hi, piv, UpToLess::<T, L> { less: less }, buf)
        };
        ghost let s1 = v.view();
        quick_part_upto_cf::<T, L>(less, s0, sb_u, s1, pv, lo as int, a as int, hi as int, hi0 as int);
        if a == hi {
            let a2 = if hi - lo <= buf.len() {
                stable_partition_base(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf)
            } else {
                stable_partition_pivot(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf)
            };
            quick_part_below_cf::<T, L>(
                less,
                s0,
                s1,
                v.view(),
                pv,
                lo as int,
                a2 as int,
                hi as int,
                hi0 as int,
                false,
                pv,
            );
            hi = a2;
            has_max = false;
            continue;
        }
        stable_quick(v, a, hi, buf, less, depth);
        quick_join_right_cf::<T, L>(s0, s1, v.view(), pv[0], lo as int, a as int, hi as int, hi0 as int);
        hi = a;
        slice_copy_one(mx, 0, piv, 0);
        has_max = true;
    }
    ghost let sb_end = v.view();
    seq_eq_outside_refl(sb_end, lo as int, hi as int);
    seq_perm_refl(sb_end);
    seq_stable_less_refl::<T, L>(sb_end);
    seq_sorted_range_small::<T, L>(sb_end, lo as int, hi as int);
    quick_finish_prefix_cf::<T, L>(s0, sb_end, sb_end, lo as int, hi as int, hi0 as int);
}

fn stable_quick<T, L: SortLess<T>>(v: []mut T, lo: usize, hi0: usize, buf: []mut T, less: L, depth0: u32)
    requires lo <= hi0 && hi0 <= v.len() && hi0 <= isize::MAX as usize && sizeof(T) > 0 && sizeof(T) <= 64 && buf.len() >= 64
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi0 as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi0 as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    decreases 2 * depth0 as int + 1
    panics if true
{
    let mut ps: [u64; 8] = [0; 8];
    let mut ms: [u64; 8] = [0; 8];
    let piv = unsafe SliceMut::<T> { ptr: ((&mut ps[0]) as *mut u64) as *mut T, len: 1 };
    let mx = unsafe SliceMut::<T> { ptr: ((&mut ms[0]) as *mut u64) as *mut T, len: 1 };
    stable_quick_loop(v, lo, hi0, buf, piv, mx, less, depth0);
}

pub(package) fn sort_stable_in_place_impl<T, L: SortLess<T>>(v: []mut T, less: L)
    requires sizeof(T) == 0 || v.len() as int <= isize::MAX as int / sizeof(T) as int
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), 0, v.view().len()) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    let n = v.len();
    if n < 2 {
        seq_perm_refl(s0);
        seq_sorted_range_small::<T, L>(s0, 0, n as int);
        seq_stable_less_refl::<T, L>(s0);
        return;
    }
    let mut i: usize = 1;
    while i < n && !less.lt(&v[i], &v[i - 1])
        invariant 1 <= i && i <= n && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() && L::ordered() ==> forall k in 0..i as int - 1 { !L::lt_spec(&s0[k + 1], &s0[k]) }
        decreases n as int - i as int
    {
        i += 1;
    }
    if i == n {
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, L>(s0);
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s0, 0, n as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_from_less::<T, L>(s0, 0, n as int);
            }
        };
        return;
    }
    if i == 1 {
        let mut j: usize = 2;
        while j < n && less.lt(&v[j], &v[j - 1])
            invariant 2 <= j && j <= n && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && L::ordered() ==> forall k in 0..j as int - 1 {
                L::lt_spec(&s0[k + 1], &s0[k])
            }
            decreases n as int - j as int
        {
            j += 1;
        }
        if j == n {
            seq_reverse_slice(v, 0, n);

            assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), 0, n as int) && seq_stable_less::<
                T,
                L
            >(v.view(), s0) by {
                if cell_free::<T>() && L::ordered() {
                    seq_eq_outside_from_take_skip(v.view(), s0, 0, n as int);
                    seq_stable_less_strict_desc_rev::<T, L>(less, s0, v.view(), 0, n as int);
                }
            };
            return;
        }
    }
    if sizeof(T) == 0 {
        if n <= isize::MAX as usize {
            stable_powersort(v, 0, n, less, unsafe SliceMut::<T> { ptr: null, len: 0 });
        } else {
            sort_insertion(v, 0, n, less);
        }
        return;
    }
    arith::mul_le(n as int, isize::MAX as int / sizeof(T) as int, sizeof(T) as int);
    arith::div_mod(isize::MAX as int, sizeof(T) as int);
    let mut stack: [u64; 512] = [0; 512];
    let buf_ptr = ((&mut stack[0]) as *mut u64) as *mut T;
    let room: usize = if alignof(T) <= 8 {
        STABLE_STACK_BYTES / sizeof(T)
    } else {
        0
    };
    let buf = unsafe SliceMut::<T> { ptr: buf_ptr, len: room };
    if sizeof(T) <= 64 && room >= 64 && n > STABLE_QUICK_MIN {
        let depth = 2 * (64 - (n as u64).leading_zeros() as u32);
        stable_quick(v, 0, n, buf, less, depth);
    } else {
        stable_powersort(v, 0, n, less, buf);
    }
}
