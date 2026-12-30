// SIMD 4-lane bitonic sort, merge networks, and small-slice sorting.
import std::spec::seq as *;

pub(package) spec fn seq_bitonic_up_to<K: SimdMax>(s: Seq<K>, k: nat) bool
    decreases k
{
    return if k == 0 {
        true
    } else {
        seq_bitonic_up_to(s, k - 1) && (k as int - 1 < s.len() ==> seq_bitonic_at(s, s[k as int - 1]))
    };
}

pub(package) lemma seq_bitonic_up_to_get<K: SimdMax>(s: Seq<K>, m: nat, j: int)
    requires seq_bitonic_up_to(s, m) && 0 <= j && j < m as int && j < s.len()
    ensures seq_bitonic_at(s, s[j])
    decreases m
{
    if j < m as int - 1 {
        seq_bitonic_up_to_get(s, m - 1, j);
    }
}

pub(package) lemma bitonic_up_to_from_sorted_rev<K: SimdMax>(a: Seq<K>, b: Seq<K>, rb: Seq<K>)
    requires seq_sorted(a) && seq_sorted(b) && seq_is_rev(rb, b)
    ensures seq_bitonic_up_to(a.concat(rb), a.len() + rb.len())
{
    let s = a.concat(rb);
    let tot = s.len() as int;
    let mut k: int = 0;
    while k < tot
        invariant 0 <= k && k <= tot
        invariant seq_bitonic_up_to(s, k as nat)
        decreases tot - k
    {
        bitonic_from_sorted_rev(a, b, rb, s[k]);
        k += 1;
    }
}

lemma bitonic_half_clean_le_all<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == b.len() && lo.len() == a.len() && hi.len() == a.len()
    requires seq_bitonic_up_to(a.concat(b), a.len() + b.len())
    requires seq_cx_pair(a, b, lo, hi)
    ensures forall i in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[i]) } }
{
    let m = a.len() as int;
    let s = a.concat(b);
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall i in 0..k { forall j in 0..m { !K::less(&hi[j], &lo[i]) } }
        decreases m - k
    {
        if K::less(&a[k], &b[k]) {
            assert lo[k] == a[k] && s[k] == a[k] by {};
            seq_bitonic_up_to_get(s, (2 * m) as nat, k);
        } else {
            if !K::less(&b[k], &a[k]) {
                K::max_antisym(a[k], b[k]);
            }
            assert lo[k] == b[k] && s[m + k] == b[k] by {};
            seq_bitonic_up_to_get(s, (2 * m) as nat, m + k);
        }
        bitonic_half_le_at(a, b, lo, hi, k);
        k += 1;
    }
}

pub(package) lemma bitonic_half_clean_up_to<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == b.len() && lo.len() == a.len() && hi.len() == a.len()
    requires seq_bitonic_up_to(a.concat(b), a.len() + b.len())
    requires seq_cx_pair(a, b, lo, hi)
    ensures seq_bitonic_up_to(lo, lo.len())
    ensures seq_bitonic_up_to(hi, hi.len())
    ensures seq_perm(lo.concat(hi), a.concat(b))
    ensures forall i in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[i]) } }
{
    let m = a.len() as int;
    let s = a.concat(b);
    seq_cx_pair_perm(a, b, lo, hi);
    bitonic_half_clean_le_all(a, b, lo, hi);
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant seq_bitonic_up_to(lo, k as nat)
        invariant seq_bitonic_up_to(hi, k as nat)
        decreases m - k
    {
        if K::less(&a[k], &b[k]) {
            assert lo[k] == a[k] && hi[k] == b[k] && s[k] == a[k] && s[m + k] == b[k] by {};
            seq_bitonic_up_to_get(s, (2 * m) as nat, k);
            seq_bitonic_up_to_get(s, (2 * m) as nat, m + k);
        } else {
            if !K::less(&b[k], &a[k]) {
                K::max_antisym(a[k], b[k]);
            }
            assert lo[k] == b[k] && hi[k] == a[k] && s[k] == a[k] && s[m + k] == b[k] by {};
            seq_bitonic_up_to_get(s, (2 * m) as nat, m + k);
            seq_bitonic_up_to_get(s, (2 * m) as nat, k);
        }
        bitonic_half_clean(a, b, lo, hi, lo[k]);
        bitonic_half_clean(a, b, lo, hi, hi[k]);
        k += 1;
    }
}

pub(package) lemma bitonic_combine_cleaned<K: SimdMax>(
    a: Seq<K>,
    b: Seq<K>,
    lo: Seq<K>,
    hi: Seq<K>,
    r_lo: Seq<K>,
    r_hi: Seq<K>,
)
    requires a.len() == b.len() && lo.len() == a.len() && hi.len() == a.len()
    requires seq_perm(lo.concat(hi), a.concat(b))
    requires forall i in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[i]) } }
    requires seq_perm(r_lo, lo) && seq_sorted(r_lo)
    requires seq_perm(r_hi, hi) && seq_sorted(r_hi)
    ensures seq_perm(r_lo.concat(r_hi), a.concat(b))
    ensures seq_sorted(r_lo.concat(r_hi))
{
    seq_perm_concat(r_lo, r_hi, lo, hi);
    perm_trans_cf(r_lo.concat(r_hi), lo.concat(hi), a.concat(b));
    seq_le_across_perms(lo, hi, r_lo, r_hi);
    seq_sorted_concat_le(r_lo, r_hi);
}

lemma ord_le_trans<K: Ord>(a: &K, b: &K, c: &K)
    requires !K::less(b, a) && !K::less(c, b)
    ensures !K::less(c, a)
{
    if K::less(c, a) {
        K::less_total(a, b);
        if K::less(a, b) {
            K::less_trans(c, a, b);
        } else {
            K::less_equiv(a, b, c);
        }
    }
}

pub(package) lemma cx2_pair_ok<K: SimdMax>(x: K, y: K, lo: K, hi: K)
    requires lo == if K::less(&x, &y) {
        x
    } else {
        y
    }
    requires hi == if K::less(&y, &x) {
        x
    } else {
        y
    } || hi == if K::less(&x, &y) {
        y
    } else {
        x
    }
    ensures hi == if K::less(&x, &y) {
        y
    } else {
        x
    }
    ensures !K::less(&hi, &lo)
    ensures seq_perm(Seq::<K>::empty().push(lo).push(hi), Seq::<K>::empty().push(x).push(y))
    ensures seq_sorted(Seq::<K>::empty().push(lo).push(hi))
{
    let s0 = Seq::<K>::empty().push(x).push(y);
    let s1 = Seq::<K>::empty().push(lo).push(hi);
    if K::less(&x, &y) {
        K::less_irrefl(&x);
        if K::less(&y, &x) {
            K::less_trans(&x, &y, &x);
        }
        assert hi == y && s1 == s0 by {};
        seq_perm_refl(s0);
    } else if K::less(&y, &x) {
        assert hi == x && s1 == s0.update(0, y).update(1, x) by {};
        seq_perm_swap(s0, 0, 1);
    } else {
        K::max_antisym(x, y);
        assert hi == x && s1 == s0 by {};
        seq_perm_refl(s0);
    }
}

lemma seq_count_4<K>(x0: K, x1: K, x2: K, x3: K, t: K)
    ensures seq_count(Seq::<K>::empty().push(x0).push(x1).push(x2).push(x3), t) as int == if x0 == t {
        1 as int
    } else {
        0 as int
    } + if x1 == t {
        1
    } else {
        0
    } + if x2 == t {
        1
    } else {
        0
    } + if x3 == t {
        1
    } else {
        0
    }
{
    let e = Seq::<K>::empty();
    seq_count_push(e, x0, t);
    seq_count_push(e.push(x0), x1, t);
    seq_count_push(e.push(x0).push(x1), x2, t);
    seq_count_push(e.push(x0).push(x1).push(x2), x3, t);
}

lemma sort4_step_counts<K: SimdMax>(
    x0: K,
    x1: K,
    x2: K,
    x3: K,
    a0: K,
    a1: K,
    a2: K,
    a3: K,
    b0: K,
    b1: K,
    b2: K,
    b3: K,
    c1: K,
    c2: K,
    t: K,
)
    requires a0 == if K::less(&x0, &x1) {
        x0
    } else {
        x1
    } && a1 == if K::less(&x0, &x1) {
        x1
    } else {
        x0
    }
    requires a2 == if K::less(&x2, &x3) {
        x2
    } else {
        x3
    } && a3 == if K::less(&x2, &x3) {
        x3
    } else {
        x2
    }
    requires b0 == if K::less(&a0, &a2) {
        a0
    } else {
        a2
    } && b2 == if K::less(&a0, &a2) {
        a2
    } else {
        a0
    }
    requires b1 == if K::less(&a1, &a3) {
        a1
    } else {
        a3
    } && b3 == if K::less(&a1, &a3) {
        a3
    } else {
        a1
    }
    requires c1 == if K::less(&b1, &b2) {
        b1
    } else {
        b2
    } && c2 == if K::less(&b1, &b2) {
        b2
    } else {
        b1
    }
    ensures seq_count(Seq::<K>::empty().push(b0).push(c1).push(c2).push(b3), t) == seq_count(
        Seq::<K>::empty().push(x0).push(x1).push(x2).push(x3),
        t,
    )
{
    seq_count_4(x0, x1, x2, x3, t);
    seq_count_4(b0, c1, c2, b3, t);
}

lemma sort4_net_lane<K: SimdMax>(
    x0: K,
    x1: K,
    x2: K,
    x3: K,
    a0: K,
    a1: K,
    a2: K,
    a3: K,
    b0: K,
    b1: K,
    b2: K,
    b3: K,
    c1: K,
    c2: K,
)
    requires a0 == if K::less(&x0, &x1) {
        x0
    } else {
        x1
    } && a1 == if K::less(&x0, &x1) {
        x1
    } else {
        x0
    }
    requires a2 == if K::less(&x2, &x3) {
        x2
    } else {
        x3
    } && a3 == if K::less(&x2, &x3) {
        x3
    } else {
        x2
    }
    requires b0 == if K::less(&a0, &a2) {
        a0
    } else {
        a2
    } && b2 == if K::less(&a0, &a2) {
        a2
    } else {
        a0
    }
    requires b1 == if K::less(&a1, &a3) {
        a1
    } else {
        a3
    } && b3 == if K::less(&a1, &a3) {
        a3
    } else {
        a1
    }
    requires c1 == if K::less(&b1, &b2) {
        b1
    } else {
        b2
    } && c2 == if K::less(&b1, &b2) {
        b2
    } else {
        b1
    }
    ensures seq_sorted(Seq::<K>::empty().push(b0).push(c1).push(c2).push(b3))
    ensures seq_perm(
        Seq::<K>::empty().push(b0).push(c1).push(c2).push(b3),
        Seq::<K>::empty().push(x0).push(x1).push(x2).push(x3),
    )
{
    cx2_pair_ok(x0, x1, a0, a1);
    cx2_pair_ok(x2, x3, a2, a3);
    cx2_pair_ok(a0, a2, b0, b2);
    cx2_pair_ok(a1, a3, b1, b3);
    cx2_pair_ok(b1, b2, c1, c2);
    assert !K::less(&a0, &b0) && !K::less(&a2, &b0) by {
        if K::less(&a0, &a2) {
            K::less_irrefl(&a0);
        } else {
            K::less_irrefl(&a2);
        }
    };
    ord_le_trans(&b0, &a0, &a1);
    ord_le_trans(&b0, &a2, &a3);
    assert !K::less(&b1, &b0) && !K::less(&b2, &b0) by {};
    assert !K::less(&c1, &b0) by {};
    assert !K::less(&b3, &a1) && !K::less(&b3, &a3) by {
        if K::less(&a1, &a3) {
            K::less_irrefl(&a3);
        } else {
            K::less_irrefl(&a1);
        }
    };
    ord_le_trans(&a0, &a1, &b3);
    ord_le_trans(&a2, &a3, &b3);
    assert !K::less(&b3, &b1) && !K::less(&b3, &b2) by {};
    assert !K::less(&b3, &c2) by {};
    ord_le_trans(&b0, &c1, &c2);
    ord_le_trans(&b0, &c2, &b3);
    ord_le_trans(&c1, &c2, &b3);
    let sx = Seq::<K>::empty().push(x0).push(x1).push(x2).push(x3);
    let sr = Seq::<K>::empty().push(b0).push(c1).push(c2).push(b3);
    assert seq_sorted(sr) by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k {
            seq_count(sr, sr[q]) == seq_count(sx, sr[q]) && seq_count(sr, sx[q]) == seq_count(sx, sx[q])
        }
        decreases 4 - k
    {
        sort4_step_counts(x0, x1, x2, x3, a0, a1, a2, a3, b0, b1, b2, b3, c1, c2, sr[k]);
        sort4_step_counts(x0, x1, x2, x3, a0, a1, a2, a3, b0, b1, b2, b3, c1, c2, sx[k]);
        k += 1;
    }
}

lemma seq_count_v4<K: SimdElement>(v: Simd<K, 4>, t: K)
    ensures seq_count(simd_seq(v), t) as int == if v[0] == t {
        1 as int
    } else {
        0 as int
    } + if v[1] == t {
        1
    } else {
        0
    } + if v[2] == t {
        1
    } else {
        0
    } + if v[3] == t {
        1
    } else {
        0
    }
{
    simd_seq_props(v);
    assert simd_seq(v) == Seq::<K>::empty().push(v[0]).push(v[1]).push(v[2]).push(v[3]) by {};
    seq_count_4(v[0], v[1], v[2], v[3], t);
}

spec fn eq_bit<T>(a: T, b: T) int {
    return if a == b {
        1
    } else {
        0
    };
}

lemma eq_bit_sum4<K>(a: K, b: K, c: K, d: K, t: K)
    ensures seq_count(Seq::<K>::empty().push(a).push(b).push(c).push(d), t) as int == eq_bit(a, t) + eq_bit(b, t) + eq_bit(
        c,
        t,
    ) + eq_bit(d, t)
{
    seq_count_4(a, b, c, d, t);
}

lemma eq_bit_sum_v4<K: SimdElement>(v: Simd<K, 4>, t: K)
    ensures seq_count(simd_seq(v), t) as int == eq_bit(v[0], t) + eq_bit(v[1], t) + eq_bit(v[2], t) + eq_bit(v[3], t)
{
    seq_count_v4(v, t);
}

lemma transpose4_count<K: SimdMax>(
    v0: Simd<K, 4>,
    v1: Simd<K, 4>,
    v2: Simd<K, 4>,
    v3: Simd<K, 4>,
    s0: Simd<K, 4>,
    s1: Simd<K, 4>,
    s2: Simd<K, 4>,
    s3: Simd<K, 4>,
    t: K,
)
    requires seq_perm(simd_seq(s0), Seq::<K>::empty().push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]))
    requires seq_perm(simd_seq(s1), Seq::<K>::empty().push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]))
    requires seq_perm(simd_seq(s2), Seq::<K>::empty().push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]))
    requires seq_perm(simd_seq(s3), Seq::<K>::empty().push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]))
    ensures seq_count(simd_seq(s0).concat(simd_seq(s1)).concat(simd_seq(s2).concat(simd_seq(s3))), t) == seq_count(
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
        t,
    )
{
    let sv0 = simd_seq(v0);
    let sv1 = simd_seq(v1);
    let sv2 = simd_seq(v2);
    let sv3 = simd_seq(v3);
    let ss0 = simd_seq(s0);
    let ss1 = simd_seq(s1);
    let ss2 = simd_seq(s2);
    let ss3 = simd_seq(s3);
    seq_count_concat(ss0, ss1, t);
    seq_count_concat(ss2, ss3, t);
    seq_count_concat(ss0.concat(ss1), ss2.concat(ss3), t);
    seq_count_concat(sv0, sv1, t);
    seq_count_concat(sv2, sv3, t);
    seq_count_concat(sv0.concat(sv1), sv2.concat(sv3), t);
    eq_bit_sum_v4(v0, t);
    eq_bit_sum_v4(v1, t);
    eq_bit_sum_v4(v2, t);
    eq_bit_sum_v4(v3, t);
    let e = Seq::<K>::empty();
    let c0 = e.push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]);
    let c1 = e.push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]);
    let c2 = e.push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]);
    let c3 = e.push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]);
    seq_perm_count(ss0, c0, t);
    seq_perm_count(ss1, c1, t);
    seq_perm_count(ss2, c2, t);
    seq_perm_count(ss3, c3, t);
    eq_bit_sum4(v0[0], v1[0], v2[0], v3[0], t);
    eq_bit_sum4(v0[1], v1[1], v2[1], v3[1], t);
    eq_bit_sum4(v0[2], v1[2], v2[2], v3[2], t);
    eq_bit_sum4(v0[3], v1[3], v2[3], v3[3], t);
}

lemma simd_rev4<K: SimdElement>(br: Simd<K, 4>, b: Simd<K, 4>)
    requires br[0] == b[3] && br[1] == b[2] && br[2] == b[1] && br[3] == b[0]
    ensures seq_is_rev(simd_seq(br), simd_seq(b))
{
    simd_seq_props(b);
    simd_seq_props(br);
    let sb = simd_seq(b);
    let sbr = simd_seq(br);
    assert sbr[0] == sb[3] && sbr[1] == sb[2] && sbr[2] == sb[1] && sbr[3] == sb[0] by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { sbr[q] == sb[3 - q] }
        decreases 4 - k
    {
        if k == 0 {
            assert sbr[0] == sb[3] by {};
        } else if k == 1 {
            assert sbr[1] == sb[2] by {};
        } else if k == 2 {
            assert sbr[2] == sb[1] by {};
        } else {
            assert sbr[3] == sb[0] by {};
        }
        k += 1;
    }
}

lemma transpose4_perm<K: SimdMax>(
    v0: Simd<K, 4>,
    v1: Simd<K, 4>,
    v2: Simd<K, 4>,
    v3: Simd<K, 4>,
    s0: Simd<K, 4>,
    s1: Simd<K, 4>,
    s2: Simd<K, 4>,
    s3: Simd<K, 4>,
)
    requires seq_perm(simd_seq(s0), Seq::<K>::empty().push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]))
    requires seq_perm(simd_seq(s1), Seq::<K>::empty().push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]))
    requires seq_perm(simd_seq(s2), Seq::<K>::empty().push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]))
    requires seq_perm(simd_seq(s3), Seq::<K>::empty().push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]))
    ensures seq_perm(
        simd_seq(s0).concat(simd_seq(s1)).concat(simd_seq(s2).concat(simd_seq(s3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    )
{
    simd_seq_props(v0);
    simd_seq_props(v1);
    simd_seq_props(v2);
    simd_seq_props(v3);
    simd_seq_props(s0);
    simd_seq_props(s1);
    simd_seq_props(s2);
    simd_seq_props(s3);
    let lhs = simd_seq(s0).concat(simd_seq(s1)).concat(simd_seq(s2).concat(simd_seq(s3)));
    let rhs = simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3)));
    let mut k: int = 0;
    while k < 16
        invariant 0 <= k && k <= 16
        invariant forall q in 0..k {
            seq_count(lhs, lhs[q]) == seq_count(rhs, lhs[q]) && seq_count(lhs, rhs[q]) == seq_count(rhs, rhs[q])
        }
        decreases 16 - k
    {
        transpose4_count(v0, v1, v2, v3, s0, s1, s2, s3, lhs[k]);
        transpose4_count(v0, v1, v2, v3, s0, s1, s2, s3, rhs[k]);
        k += 1;
    }
    seq_perm_intro(lhs, rhs);
}

pub(package) lemma seq_count_eq<T>(a: Seq<T>, b: Seq<T>, x: T)
    requires a == b
    ensures seq_count(a, x) == seq_count(b, x)
    decreases a.len()
{
    if a.len() > 0 {
        assert a.take(a.len() - 1) == b.take(b.len() - 1) by {};
        seq_count_eq(a.take(a.len() - 1), b.take(b.len() - 1), x);
    }
}

pub(package) lemma seq_eq_sorted_perm<K: Ord>(a: Seq<K>, b: Seq<K>, oa: Seq<K>, ob: Seq<K>)
    requires a == b
    requires oa == ob
    requires seq_sorted(b)
    requires seq_perm(b, ob)
    ensures seq_sorted(a)
    ensures seq_perm(a, oa)
{
    assert forall i in 0..a.len() as int { a[i] == b[i] } by {};
    assert forall i in 0..oa.len() as int { oa[i] == ob[i] } by {};
    let mut k: int = 0;
    while k < a.len() as int
        invariant 0 <= k && k <= a.len() as int
        invariant forall q in 0..k {
            seq_count(a, a[q]) == seq_count(oa, a[q]) && seq_count(a, oa[q]) == seq_count(oa, oa[q])
        }
        decreases a.len() as int - k
    {
        seq_count_eq(a, b, a[k]);
        seq_count_eq(oa, ob, a[k]);
        seq_perm_count(b, ob, a[k]);
        seq_count_eq(a, b, oa[k]);
        seq_count_eq(oa, ob, oa[k]);
        seq_perm_count(b, ob, oa[k]);
        k += 1;
    }
    seq_perm_intro(a, oa);
}

lemma seq_eq_outside_preserve4<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, k: int)
    requires seq_eq_outside(a, b, lo, hi) && 0 <= k && k + 4 <= lo
    ensures a[k] == b[k] && a[k + 1] == b[k + 1] && a[k + 2] == b[k + 2] && a[k + 3] == b[k + 3]
{
    seq_eq_outside_at(a, b, lo, hi, k);
    seq_eq_outside_at(a, b, lo, hi, k + 1);
    seq_eq_outside_at(a, b, lo, hi, k + 2);
    seq_eq_outside_at(a, b, lo, hi, k + 3);
}

lemma simd_v4_cat2_sorted_perm<K: SimdElement + Ord>(
    r: Simd<K, 4>,
    v: Simd<K, 4>,
    r_lo: Seq<K>,
    r_hi: Seq<K>,
    v_lo: Seq<K>,
    v_hi: Seq<K>,
)
    requires r_lo.len() == 2 && r_hi.len() == 2 && v_lo.len() == 2 && v_hi.len() == 2
    requires r_lo[0] == r[0] && r_lo[1] == r[1] && r_hi[0] == r[2] && r_hi[1] == r[3]
    requires v_lo[0] == v[0] && v_lo[1] == v[1] && v_hi[0] == v[2] && v_hi[1] == v[3]
    requires seq_sorted(r_lo.concat(r_hi))
    requires seq_perm(r_lo.concat(r_hi), v_lo.concat(v_hi))
    ensures seq_sorted(simd_seq(r))
    ensures seq_perm(simd_seq(r), simd_seq(v))
{
    simd_seq_props(r);
    simd_seq_props(v);
    let sr = simd_seq(r);
    let sv = simd_seq(v);
    let rr = r_lo.concat(r_hi);
    let vv = v_lo.concat(v_hi);
    assert sr.len() == 4 && rr.len() == 4 && sv.len() == 4 && vv.len() == 4 by {};
    assert sr[0] == rr[0] && sr[1] == rr[1] && sr[2] == rr[2] && sr[3] == rr[3] by {};
    assert sv[0] == vv[0] && sv[1] == vv[1] && sv[2] == vv[2] && sv[3] == vv[3] by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { sr[q] == rr[q] && sv[q] == vv[q] }
        decreases 4 - k
    {
        if k == 0 {
            assert sr[0] == rr[0] && sv[0] == vv[0] by {};
        } else if k == 1 {
            assert sr[1] == rr[1] && sv[1] == vv[1] by {};
        } else if k == 2 {
            assert sr[2] == rr[2] && sv[2] == vv[2] by {};
        } else {
            assert sr[3] == rr[3] && sv[3] == vv[3] by {};
        }
        k += 1;
    }
    assert sr == rr by {};
    assert sv == vv by {};
    seq_eq_sorted_perm(sr, rr, sv, vv);
}

pub(package) lemma seq_bitonic_up_to_eq<K: SimdMax>(s1: Seq<K>, s2: Seq<K>, k: nat)
    requires s1 == s2
    requires seq_bitonic_up_to(s1, k)
    ensures seq_bitonic_up_to(s2, k)
{}

pub(package) lemma seq_take_skip_from_eq_outside<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires seq_eq_outside(a, b, lo, hi) && 0 <= lo && lo <= hi && hi <= a.len()
    ensures a.take(lo) == b.take(lo) && a.skip(hi) == b.skip(hi)
{
    assert a.take(lo) == b.take(lo) by {
        assert a.take(lo).len() == b.take(lo).len() by {};
        assert forall k in 0..lo { a.take(lo)[k] == b.take(lo)[k] } by {};
    };
    assert a.skip(hi) == b.skip(hi) by {
        assert a.skip(hi).len() == b.skip(hi).len() by {};
        assert forall k in 0..a.len() - hi { a.skip(hi)[k] == b.skip(hi)[k] } by {};
    };
}

@always_inline
const fn simd_clean_v4<K: SimdMax>(v: Simd<K, 4>) Simd<K, 4>
    requires seq_bitonic_up_to(simd_seq(v), 4)
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let m2 = Mask::<4>::from_array([false, false, true, true]);
    let m1 = Mask::<4>::from_array([false, true, false, true]);
    let s2 = swizzle(v, [2, 3, 0, 1]);
    let v1 = m2.choose(v.max(s2), v.min(s2));
    let s1 = swizzle(v1, [1, 0, 3, 2]);
    let r = m1.choose(v1.max(s1), v1.min(s1));
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(r);
        let a = Seq::<K>::empty().push(v[0]).push(v[1]);
        let b = Seq::<K>::empty().push(v[2]).push(v[3]);
        let lo = Seq::<K>::empty().push(v1[0]).push(v1[1]);
        let hi = Seq::<K>::empty().push(v1[2]).push(v1[3]);
        let r_lo = Seq::<K>::empty().push(r[0]).push(r[1]);
        let r_hi = Seq::<K>::empty().push(r[2]).push(r[3]);
        assert simd_seq(v) == a.concat(b) by {};
        assert simd_seq(r) == r_lo.concat(r_hi) by {};
        assert a.len() + b.len() == 4 by {};
        seq_bitonic_up_to_eq(simd_seq(v), a.concat(b), 4);
        cx2_pair_ok(v[0], v[2], v1[0], v1[2]);
        cx2_pair_ok(v[1], v[3], v1[1], v1[3]);
        assert seq_cx_pair(a, b, lo, hi) by {};
        bitonic_half_clean_up_to(a, b, lo, hi);
        cx2_pair_ok(v1[0], v1[1], r[0], r[1]);
        cx2_pair_ok(v1[2], v1[3], r[2], r[3]);
        bitonic_combine_cleaned(a, b, lo, hi, r_lo, r_hi);
        simd_v4_cat2_sorted_perm(r, v, r_lo, r_hi, a, b);
    };
    return r;
}

@always_inline
const fn simd_sort_v4<K: SimdMax>(v: Simd<K, 4>) Simd<K, 4>
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let m1 = Mask::<4>::from_array([false, true, false, true]);
    let m2 = Mask::<4>::from_array([false, false, true, true]);
    let s1 = swizzle(v, [1, 0, 3, 2]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    let s2 = swizzle(v1, [3, 2, 1, 0]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    let s3 = swizzle(v2, [1, 0, 3, 2]);
    let r = m1.choose(v2.max(s3), v2.min(s3));
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(r);
        let p0 = Seq::<K>::empty().push(v[0]).push(v[1]);
        let p1 = Seq::<K>::empty().push(v[2]).push(v[3]);
        let a = Seq::<K>::empty().push(v1[0]).push(v1[1]);
        let b = Seq::<K>::empty().push(v1[2]).push(v1[3]);
        let rb = Seq::<K>::empty().push(v1[3]).push(v1[2]);
        let lo = Seq::<K>::empty().push(v2[0]).push(v2[1]);
        let hi = Seq::<K>::empty().push(v2[3]).push(v2[2]);
        let hi_sw = Seq::<K>::empty().push(v2[2]).push(v2[3]);
        let r_lo = Seq::<K>::empty().push(r[0]).push(r[1]);
        let r_hi = Seq::<K>::empty().push(r[2]).push(r[3]);
        assert simd_seq(v) == p0.concat(p1) by {};
        assert simd_seq(r) == r_lo.concat(r_hi) by {};
        cx2_pair_ok(v[0], v[1], v1[0], v1[1]);
        cx2_pair_ok(v[2], v[3], v1[2], v1[3]);
        assert seq_is_rev(rb, b) by {};
        seq_rev_perm(rb, b);
        perm_trans_cf(rb, b, p1);
        seq_perm_concat(a, rb, p0, p1);
        cx2_pair_ok(v1[0], v1[3], v2[0], v2[3]);
        cx2_pair_ok(v1[1], v1[2], v2[1], v2[2]);
        assert seq_cx_pair(a, rb, lo, hi) by {};
        bitonic_up_to_from_sorted_rev(a, b, rb);
        bitonic_half_clean_up_to(a, rb, lo, hi);
        cx2_pair_ok(v2[0], v2[1], r[0], r[1]);
        cx2_pair_ok(v2[2], v2[3], r[2], r[3]);
        assert seq_is_rev(hi_sw, hi) by {};
        seq_rev_perm(hi_sw, hi);
        perm_trans_cf(r_hi, hi_sw, hi);
        bitonic_combine_cleaned(a, rb, lo, hi, r_lo, r_hi);
        perm_trans_cf(r_lo.concat(r_hi), a.concat(rb), p0.concat(p1));
        simd_v4_cat2_sorted_perm(r, v, r_lo, r_hi, p0, p1);
    };
    return r;
}

pub(package) interface SimdBitonic<K: SimdMax, const N: usize> {
    const fn rev(v: Simd<K, N>) Simd<K, N>
        ensures |r| seq_is_rev(simd_seq(r), simd_seq(v))
        panics if false;

    const fn clean(v: Simd<K, N>) Simd<K, N>
        requires seq_bitonic_up_to(simd_seq(v), N as nat)
        ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
        panics if false;
}

// 4-lane `SimdBitonic` lane-reversal and intra-vector bitonic sort primitives.
struct SimdBitonic4 {}

extend<K: SimdMax> SimdBitonic4 as SimdBitonic<K, 4> {
    @always_inline
    pub const fn rev(v: Simd<K, 4>) Simd<K, 4> {
        let r = swizzle(v, [3, 2, 1, 0]);
        simd_rev4(r, v);
        return r;
    }

    @always_inline
    pub const fn clean(v: Simd<K, 4>) Simd<K, 4> {
        return simd_clean_v4(v);
    }
}

@always_inline
pub(package) const fn simd_merge2<K: SimdMax, const N: usize, B: SimdBitonic<K, N>>(a: Simd<K, N>, b: Simd<K, N>) (
    Simd<K, N>,
    Simd<K, N>
)
    requires seq_sorted(simd_seq(a)) && seq_sorted(simd_seq(b))
    ensures |r| seq_perm(simd_seq(r.0).concat(simd_seq(r.1)), simd_seq(a).concat(simd_seq(b)))
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)))
    panics if false
{
    let br = B::rev(b);
    let x = a.min(br);
    let y = a.max(br);

    assert seq_bitonic_up_to(simd_seq(x), N as nat) && seq_bitonic_up_to(simd_seq(y), N as nat) && seq_perm(
        simd_seq(x).concat(simd_seq(y)),
        simd_seq(a).concat(simd_seq(br)),
    ) && seq_perm(simd_seq(a).concat(simd_seq(br)), simd_seq(a).concat(simd_seq(b))) && forall i in 0..N as int {
        forall j in 0..N as int { !K::less(&simd_seq(y)[j], &simd_seq(x)[i]) }
    } by {
        simd_seq_props(a);
        simd_seq_props(b);
        simd_seq_props(br);
        simd_seq_props(x);
        simd_seq_props(y);
        seq_rev_perm(simd_seq(br), simd_seq(b));
        seq_perm_refl(simd_seq(a));
        seq_perm_concat(simd_seq(a), simd_seq(br), simd_seq(a), simd_seq(b));
        simd_minmax_cx(a, br, x, y);
        bitonic_up_to_from_sorted_rev(simd_seq(a), simd_seq(b), simd_seq(br));
        bitonic_half_clean_up_to(simd_seq(a), simd_seq(br), simd_seq(x), simd_seq(y));
    };
    let r0 = B::clean(x);
    let r1 = B::clean(y);

    assert seq_perm(simd_seq(r0).concat(simd_seq(r1)), simd_seq(a).concat(simd_seq(b))) && seq_sorted(
        simd_seq(r0).concat(simd_seq(r1)),
    ) by {
        bitonic_combine_cleaned(simd_seq(a), simd_seq(br), simd_seq(x), simd_seq(y), simd_seq(r0), simd_seq(r1));
        perm_trans_cf(
            simd_seq(r0).concat(simd_seq(r1)),
            simd_seq(a).concat(simd_seq(br)),
            simd_seq(a).concat(simd_seq(b)),
        );
    };
    return (r0, r1);
}

// Verified generic `N`-lane SIMD bitonic merge combining two sorted 2-vector sequences `(a0, a1)` and
// `(b0, b1)` into 4 sorted vectors via cross-vector compare-exchange and `B::clean2`.
@always_inline
pub(package) const fn simd_merge4<K: SimdMax, const N: usize, B: SimdBitonic<K, N>>(
    a0: Simd<K, N>,
    a1: Simd<K, N>,
    b0: Simd<K, N>,
    b1: Simd<K, N>,
) (Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>)
    requires seq_sorted(simd_seq(a0).concat(simd_seq(a1)))
    requires seq_sorted(simd_seq(b0).concat(simd_seq(b1)))
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
    )
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))))
    panics if false
{
    let rb0 = B::rev(b1);
    let rb1 = B::rev(b0);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    let u0 = x0.min(x1);
    let u1 = x0.max(x1);
    let u2 = y0.min(y1);
    let u3 = y0.max(y1);

    assert seq_bitonic_up_to(simd_seq(u0), N as nat) && seq_bitonic_up_to(simd_seq(u1), N as nat) && seq_bitonic_up_to(
        simd_seq(u2),
        N as nat,
    ) && seq_bitonic_up_to(simd_seq(u3), N as nat) && seq_perm(
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(y0).concat(simd_seq(y1))),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
    ) && seq_perm(simd_seq(u0).concat(simd_seq(u1)), simd_seq(x0).concat(simd_seq(x1))) && seq_perm(
        simd_seq(u2).concat(simd_seq(u3)),
        simd_seq(y0).concat(simd_seq(y1)),
    ) && forall i in 0..simd_seq(x0).concat(simd_seq(x1)).len() as int {
        forall j in 0..simd_seq(y0).concat(simd_seq(y1)).len() as int {
            !K::less(&simd_seq(y0).concat(simd_seq(y1))[j], &simd_seq(x0).concat(simd_seq(x1))[i])
        }
    } && forall i in 0..N as int { forall j in 0..N as int { !K::less(&simd_seq(u1)[j], &simd_seq(u0)[i]) } } && forall i in 0..N as int {
        forall j in 0..N as int { !K::less(&simd_seq(u3)[j], &simd_seq(u2)[i]) }
    } by {
        simd_seq_props(a0);
        simd_seq_props(a1);
        simd_seq_props(b0);
        simd_seq_props(b1);
        simd_seq_props(rb0);
        simd_seq_props(rb1);
        simd_seq_props(x0);
        simd_seq_props(x1);
        simd_seq_props(y0);
        simd_seq_props(y1);
        simd_seq_props(u0);
        simd_seq_props(u1);
        simd_seq_props(u2);
        simd_seq_props(u3);
        let sa = simd_seq(a0).concat(simd_seq(a1));
        let sb = simd_seq(b0).concat(simd_seq(b1));
        let srb = simd_seq(rb0).concat(simd_seq(rb1));
        let sx = simd_seq(x0).concat(simd_seq(x1));
        let sy = simd_seq(y0).concat(simd_seq(y1));
        seq_is_rev_concat(simd_seq(rb0), simd_seq(rb1), simd_seq(b0), simd_seq(b1));
        seq_rev_perm(srb, sb);
        seq_perm_refl(sa);
        seq_perm_concat(sa, srb, sa, sb);
        simd_minmax_cx(a0, rb0, x0, y0);
        simd_minmax_cx(a1, rb1, x1, y1);
        seq_cx_pair_concat(
            simd_seq(a0),
            simd_seq(a1),
            simd_seq(rb0),
            simd_seq(rb1),
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(y0),
            simd_seq(y1),
        );
        bitonic_up_to_from_sorted_rev(sa, sb, srb);
        bitonic_half_clean_up_to(sa, srb, sx, sy);
        perm_trans_cf(sx.concat(sy), sa.concat(srb), sa.concat(sb));
        simd_minmax_cx(x0, x1, u0, u1);
        simd_minmax_cx(y0, y1, u2, u3);
        bitonic_half_clean_up_to(simd_seq(x0), simd_seq(x1), simd_seq(u0), simd_seq(u1));
        bitonic_half_clean_up_to(simd_seq(y0), simd_seq(y1), simd_seq(u2), simd_seq(u3));
    };
    let r0 = B::clean(u0);
    let r1 = B::clean(u1);
    let r2 = B::clean(u2);
    let r3 = B::clean(u3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
    ) && seq_sorted(simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))) by {
        let sx = simd_seq(x0).concat(simd_seq(x1));
        let sy = simd_seq(y0).concat(simd_seq(y1));
        let sr01 = simd_seq(r0).concat(simd_seq(r1));
        let sr23 = simd_seq(r2).concat(simd_seq(r3));
        bitonic_combine_cleaned(simd_seq(x0), simd_seq(x1), simd_seq(u0), simd_seq(u1), simd_seq(r0), simd_seq(r1));
        bitonic_combine_cleaned(simd_seq(y0), simd_seq(y1), simd_seq(u2), simd_seq(u3), simd_seq(r2), simd_seq(r3));
        seq_perm_concat(sr01, sr23, sx, sy);
        perm_trans_cf(
            sr01.concat(sr23),
            sx.concat(sy),
            simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
        );
        seq_le_across_perms(sx, sy, sr01, sr23);
        seq_sorted_concat_le(sr01, sr23);
    };
    return (r0, r1, r2, r3);
}

@always_inline
const fn simd_sort16_v4_cols<K: SimdMax>(v0: Simd<K, 4>, v1: Simd<K, 4>, v2: Simd<K, 4>, v3: Simd<K, 4>) (
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>
)
    ensures |r| seq_sorted(simd_seq(r.0)) && seq_sorted(simd_seq(r.1)) && seq_sorted(simd_seq(r.2)) && seq_sorted(
        simd_seq(r.3),
    )
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    )
    panics if false
{
    let a0 = v0.min(v1);
    let a1 = v0.max(v1);
    let a2 = v2.min(v3);
    let a3 = v2.max(v3);
    let b0 = a0.min(a2);
    let b2 = a0.max(a2);
    let b1 = a1.min(a3);
    let b3 = a1.max(a3);
    let c1 = b1.min(b2);
    let c2 = b1.max(b2);
    let t0 = shuffle(b0, c1, [0, 4, 1, 5]);
    let t1 = shuffle(b0, c1, [2, 6, 3, 7]);
    let t2 = shuffle(c2, b3, [0, 4, 1, 5]);
    let t3 = shuffle(c2, b3, [2, 6, 3, 7]);
    let s0 = shuffle(t0, t2, [0, 1, 4, 5]);
    let s1 = shuffle(t0, t2, [2, 3, 6, 7]);
    let s2 = shuffle(t1, t3, [0, 1, 4, 5]);
    let s3 = shuffle(t1, t3, [2, 3, 6, 7]);

    assert seq_sorted(simd_seq(s0)) && seq_perm(
        simd_seq(s0),
        Seq::<K>::empty().push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]),
    ) by {
        simd_seq_props(s0);
        let c0 = Seq::<K>::empty().push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]);
        let r0 = Seq::<K>::empty().push(b0[0]).push(c1[0]).push(c2[0]).push(b3[0]);
        assert simd_seq(s0) == r0 by {};
        sort4_net_lane(v0[0], v1[0], v2[0], v3[0], a0[0], a1[0], a2[0], a3[0], b0[0], b1[0], b2[0], b3[0], c1[0], c2[0]);
        seq_eq_sorted_perm(simd_seq(s0), r0, c0, c0);
    };

    assert seq_sorted(simd_seq(s1)) && seq_perm(
        simd_seq(s1),
        Seq::<K>::empty().push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]),
    ) by {
        simd_seq_props(s1);
        let c1_in = Seq::<K>::empty().push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]);
        let r1 = Seq::<K>::empty().push(b0[1]).push(c1[1]).push(c2[1]).push(b3[1]);
        assert simd_seq(s1) == r1 by {};
        sort4_net_lane(v0[1], v1[1], v2[1], v3[1], a0[1], a1[1], a2[1], a3[1], b0[1], b1[1], b2[1], b3[1], c1[1], c2[1]);
        seq_eq_sorted_perm(simd_seq(s1), r1, c1_in, c1_in);
    };

    assert seq_sorted(simd_seq(s2)) && seq_perm(
        simd_seq(s2),
        Seq::<K>::empty().push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]),
    ) by {
        simd_seq_props(s2);
        let c2_in = Seq::<K>::empty().push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]);
        let r2 = Seq::<K>::empty().push(b0[2]).push(c1[2]).push(c2[2]).push(b3[2]);
        assert simd_seq(s2) == r2 by {};
        sort4_net_lane(v0[2], v1[2], v2[2], v3[2], a0[2], a1[2], a2[2], a3[2], b0[2], b1[2], b2[2], b3[2], c1[2], c2[2]);
        seq_eq_sorted_perm(simd_seq(s2), r2, c2_in, c2_in);
    };

    assert seq_sorted(simd_seq(s3)) && seq_perm(
        simd_seq(s3),
        Seq::<K>::empty().push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]),
    ) by {
        simd_seq_props(s3);
        let c3_in = Seq::<K>::empty().push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]);
        let r3 = Seq::<K>::empty().push(b0[3]).push(c1[3]).push(c2[3]).push(b3[3]);
        assert simd_seq(s3) == r3 by {};
        sort4_net_lane(v0[3], v1[3], v2[3], v3[3], a0[3], a1[3], a2[3], a3[3], b0[3], b1[3], b2[3], b3[3], c1[3], c2[3]);
        seq_eq_sorted_perm(simd_seq(s3), r3, c3_in, c3_in);
    };

    assert seq_perm(
        simd_seq(s0).concat(simd_seq(s1)).concat(simd_seq(s2).concat(simd_seq(s3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    ) by {
        transpose4_perm(v0, v1, v2, v3, s0, s1, s2, s3);
    };
    return (s0, s1, s2, s3);
}

@always_inline
const fn simd_sort16_v4<K: SimdMax>(v0: Simd<K, 4>, v1: Simd<K, 4>, v2: Simd<K, 4>, v3: Simd<K, 4>) (
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>
)
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    )
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))))
    panics if false
{
    let (s0, s1, s2, s3) = simd_sort16_v4_cols(v0, v1, v2, v3);
    let (m0, m1) = simd_merge2::<K, 4, SimdBitonic4>(s0, s1);
    let (m2, m3) = simd_merge2::<K, 4, SimdBitonic4>(s2, s3);
    let (r0, r1, r2, r3) = simd_merge4::<K, 4, SimdBitonic4>(m0, m1, m2, m3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    ) by {
        let sm01 = simd_seq(m0).concat(simd_seq(m1));
        let sm23 = simd_seq(m2).concat(simd_seq(m3));
        let ss01 = simd_seq(s0).concat(simd_seq(s1));
        let ss23 = simd_seq(s2).concat(simd_seq(s3));
        seq_perm_concat(sm01, sm23, ss01, ss23);
        perm_trans_cf(
            simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
            sm01.concat(sm23),
            ss01.concat(ss23),
        );
        perm_trans_cf(
            simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
            ss01.concat(ss23),
            simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
        );
    };
    return (r0, r1, r2, r3);
}

// Verified 4-vector bitonic cleaner: sorts a bitonic 4-vector sequence `(x0..x3)` into ascending order
// via stride-2 and stride-1 vector compare-exchanges followed by intra-vector `B::clean1`.
@always_inline
const fn simd_clean4<K: SimdMax, const N: usize, B: SimdBitonic<K, N>>(
    x0: Simd<K, N>,
    x1: Simd<K, N>,
    x2: Simd<K, N>,
    x3: Simd<K, N>,
) (Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>)
    requires seq_bitonic_up_to(
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))).len(),
    )
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
    )
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))))
    panics if false
{
    let p0 = x0.min(x2);
    let p2 = x0.max(x2);
    let p1 = x1.min(x3);
    let p3 = x1.max(x3);
    let u0 = p0.min(p1);
    let u1 = p0.max(p1);
    let u2 = p2.min(p3);
    let u3 = p2.max(p3);

    assert seq_bitonic_up_to(simd_seq(u0), N as nat) && seq_bitonic_up_to(simd_seq(u1), N as nat) && seq_bitonic_up_to(
        simd_seq(u2),
        N as nat,
    ) && seq_bitonic_up_to(simd_seq(u3), N as nat) && seq_perm(
        simd_seq(p0).concat(simd_seq(p1)).concat(simd_seq(p2).concat(simd_seq(p3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
    ) && seq_perm(simd_seq(u0).concat(simd_seq(u1)), simd_seq(p0).concat(simd_seq(p1))) && seq_perm(
        simd_seq(u2).concat(simd_seq(u3)),
        simd_seq(p2).concat(simd_seq(p3)),
    ) && forall i in 0..simd_seq(p0).concat(simd_seq(p1)).len() as int {
        forall j in 0..simd_seq(p2).concat(simd_seq(p3)).len() as int {
            !K::less(&simd_seq(p2).concat(simd_seq(p3))[j], &simd_seq(p0).concat(simd_seq(p1))[i])
        }
    } && forall i in 0..N as int { forall j in 0..N as int { !K::less(&simd_seq(u1)[j], &simd_seq(u0)[i]) } } && forall i in 0..N as int {
        forall j in 0..N as int { !K::less(&simd_seq(u3)[j], &simd_seq(u2)[i]) }
    } by {
        simd_seq_props(x0);
        simd_seq_props(x1);
        simd_seq_props(x2);
        simd_seq_props(x3);
        simd_seq_props(p0);
        simd_seq_props(p1);
        simd_seq_props(p2);
        simd_seq_props(p3);
        simd_seq_props(u0);
        simd_seq_props(u1);
        simd_seq_props(u2);
        simd_seq_props(u3);
        let sx01 = simd_seq(x0).concat(simd_seq(x1));
        let sx23 = simd_seq(x2).concat(simd_seq(x3));
        let sp01 = simd_seq(p0).concat(simd_seq(p1));
        let sp23 = simd_seq(p2).concat(simd_seq(p3));
        simd_minmax_cx(x0, x2, p0, p2);
        simd_minmax_cx(x1, x3, p1, p3);
        seq_cx_pair_concat(
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(x2),
            simd_seq(x3),
            simd_seq(p0),
            simd_seq(p1),
            simd_seq(p2),
            simd_seq(p3),
        );
        bitonic_half_clean_up_to(sx01, sx23, sp01, sp23);
        simd_minmax_cx(p0, p1, u0, u1);
        simd_minmax_cx(p2, p3, u2, u3);
        bitonic_half_clean_up_to(simd_seq(p0), simd_seq(p1), simd_seq(u0), simd_seq(u1));
        bitonic_half_clean_up_to(simd_seq(p2), simd_seq(p3), simd_seq(u2), simd_seq(u3));
    };
    let r0 = B::clean(u0);
    let r1 = B::clean(u1);
    let r2 = B::clean(u2);
    let r3 = B::clean(u3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
    ) && seq_sorted(simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))) by {
        let sp01 = simd_seq(p0).concat(simd_seq(p1));
        let sp23 = simd_seq(p2).concat(simd_seq(p3));
        let sr01 = simd_seq(r0).concat(simd_seq(r1));
        let sr23 = simd_seq(r2).concat(simd_seq(r3));
        bitonic_combine_cleaned(simd_seq(p0), simd_seq(p1), simd_seq(u0), simd_seq(u1), simd_seq(r0), simd_seq(r1));
        bitonic_combine_cleaned(simd_seq(p2), simd_seq(p3), simd_seq(u2), simd_seq(u3), simd_seq(r2), simd_seq(r3));
        bitonic_combine_cleaned(
            simd_seq(x0).concat(simd_seq(x1)),
            simd_seq(x2).concat(simd_seq(x3)),
            sp01,
            sp23,
            sr01,
            sr23,
        );
    };
    return (r0, r1, r2, r3);
}

// Verified generic `N`-lane SIMD bitonic merge combining two sorted 4-vector halves (`a0..a3`, `b0..b3`)
// into 8 sorted vectors via reversal of `b`, stride-4 compare-exchange, and two `simd_clean4` passes.
@always_inline
pub(package) const fn simd_merge8<K: SimdMax, const N: usize, B: SimdBitonic<K, N>>(
    a0: Simd<K, N>,
    a1: Simd<K, N>,
    a2: Simd<K, N>,
    a3: Simd<K, N>,
    b0: Simd<K, N>,
    b1: Simd<K, N>,
    b2: Simd<K, N>,
    b3: Simd<K, N>,
) (Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>)
    requires seq_sorted(simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))))
    requires seq_sorted(simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))))
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))).concat(
            simd_seq(r.4).concat(simd_seq(r.5)).concat(simd_seq(r.6).concat(simd_seq(r.7))),
        ),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
            simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
        ),
    )
    ensures |r| seq_sorted(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))).concat(
            simd_seq(r.4).concat(simd_seq(r.5)).concat(simd_seq(r.6).concat(simd_seq(r.7))),
        ),
    )
    panics if false
{
    let rb0 = B::rev(b3);
    let rb1 = B::rev(b2);
    let rb2 = B::rev(b1);
    let rb3 = B::rev(b0);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    let x2 = a2.min(rb2);
    let y2 = a2.max(rb2);
    let x3 = a3.min(rb3);
    let y3 = a3.max(rb3);

    assert seq_bitonic_up_to(
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))).len(),
    ) && seq_bitonic_up_to(
        simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3))),
        simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3))).len(),
    ) && seq_perm(
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))).concat(
            simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3))),
        ),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
            simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
        ),
    ) && forall i in 0..simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))).len() as int {
        forall j in 0..simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3))).len() as int {
            !K::less(
                &simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3)))[j],
                &simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3)))[i],
            )
        }
    } by {
        simd_seq_props(a0);
        simd_seq_props(a1);
        simd_seq_props(a2);
        simd_seq_props(a3);
        simd_seq_props(b0);
        simd_seq_props(b1);
        simd_seq_props(b2);
        simd_seq_props(b3);
        simd_seq_props(rb0);
        simd_seq_props(rb1);
        simd_seq_props(rb2);
        simd_seq_props(rb3);
        simd_seq_props(x0);
        simd_seq_props(x1);
        simd_seq_props(x2);
        simd_seq_props(x3);
        simd_seq_props(y0);
        simd_seq_props(y1);
        simd_seq_props(y2);
        simd_seq_props(y3);
        let sa01 = simd_seq(a0).concat(simd_seq(a1));
        let sa23 = simd_seq(a2).concat(simd_seq(a3));
        let sb01 = simd_seq(b0).concat(simd_seq(b1));
        let sb23 = simd_seq(b2).concat(simd_seq(b3));
        let srb01 = simd_seq(rb0).concat(simd_seq(rb1));
        let srb23 = simd_seq(rb2).concat(simd_seq(rb3));
        let sa = sa01.concat(sa23);
        let sb = sb01.concat(sb23);
        let srb = srb01.concat(srb23);
        seq_is_rev_concat(simd_seq(rb0), simd_seq(rb1), simd_seq(b2), simd_seq(b3));
        seq_is_rev_concat(simd_seq(rb2), simd_seq(rb3), simd_seq(b0), simd_seq(b1));
        seq_is_rev_concat(srb01, srb23, sb01, sb23);
        seq_rev_perm(srb, sb);
        seq_perm_refl(sa);
        seq_perm_concat(sa, srb, sa, sb);
        let sx01 = simd_seq(x0).concat(simd_seq(x1));
        let sx23 = simd_seq(x2).concat(simd_seq(x3));
        let sy01 = simd_seq(y0).concat(simd_seq(y1));
        let sy23 = simd_seq(y2).concat(simd_seq(y3));
        let sx = sx01.concat(sx23);
        let sy = sy01.concat(sy23);
        simd_minmax_cx(a0, rb0, x0, y0);
        simd_minmax_cx(a1, rb1, x1, y1);
        simd_minmax_cx(a2, rb2, x2, y2);
        simd_minmax_cx(a3, rb3, x3, y3);
        seq_cx_pair_concat(
            simd_seq(a0),
            simd_seq(a1),
            simd_seq(rb0),
            simd_seq(rb1),
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(y0),
            simd_seq(y1),
        );
        seq_cx_pair_concat(
            simd_seq(a2),
            simd_seq(a3),
            simd_seq(rb2),
            simd_seq(rb3),
            simd_seq(x2),
            simd_seq(x3),
            simd_seq(y2),
            simd_seq(y3),
        );
        seq_cx_pair_concat(sa01, sa23, srb01, srb23, sx01, sx23, sy01, sy23);
        bitonic_up_to_from_sorted_rev(sa, sb, srb);
        bitonic_half_clean_up_to(sa, srb, sx, sy);
        perm_trans_cf(sx.concat(sy), sa.concat(srb), sa.concat(sb));
    };
    let (r0, r1, r2, r3) = simd_clean4::<K, N, B>(x0, x1, x2, x3);
    let (r4, r5, r6, r7) = simd_clean4::<K, N, B>(y0, y1, y2, y3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        ),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
            simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
        ),
    ) && seq_sorted(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        ),
    ) by {
        let sx = simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3)));
        let sy = simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3)));
        let sr03 = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        let sr47 = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
        seq_perm_concat(sr03, sr47, sx, sy);
        perm_trans_cf(
            sr03.concat(sr47),
            sx.concat(sy),
            simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
                simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
            ),
        );
        seq_le_across_perms(sx, sy, sr03, sr47);
        seq_sorted_concat_le(sr03, sr47);
    };
    return (r0, r1, r2, r3, r4, r5, r6, r7);
}

lemma simd_v4_key_match<T, K: SimdMax, O: SimdOrder<T, K, 4>>(v: Simd<K, 4>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires 0 < lim ==> v[0] == O::to_key_spec(s[base])
    requires 1 < lim ==> v[1] == O::to_key_spec(s[base + 1])
    requires 2 < lim ==> v[2] == O::to_key_spec(s[base + 2])
    requires 3 < lim ==> v[3] == O::to_key_spec(s[base + 3])
    ensures simd_seq(v).len() == 4
    ensures forall q in 0..simd_seq(v).len() { q < lim ==> simd_seq(v)[q] == O::to_key_spec(s[base + q]) }
{
    simd_seq_props(v);
    let sv = simd_seq(v);
    assert sv[0] == v[0] && sv[1] == v[1] && sv[2] == v[2] && sv[3] == v[3] by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { q < lim ==> sv[q] == O::to_key_spec(s[base + q]) }
        decreases 4 - k
    {
        if k == 0 {
            assert 0 < lim ==> sv[0] == O::to_key_spec(s[base]) by {};
        } else if k == 1 {
            assert 1 < lim ==> sv[1] == O::to_key_spec(s[base + 1]) by {};
        } else if k == 2 {
            assert 2 < lim ==> sv[2] == O::to_key_spec(s[base + 2]) by {};
        } else {
            assert 3 < lim ==> sv[3] == O::to_key_spec(s[base + 3]) by {};
        }
        k += 1;
    }
}

lemma simd_v4_pad_match<K: SimdElement>(v: Simd<K, 4>, lim: int, max_k: K)
    requires lim <= 0 ==> v[0] == max_k
    requires lim <= 1 ==> v[1] == max_k
    requires lim <= 2 ==> v[2] == max_k
    requires lim <= 3 ==> v[3] == max_k
    ensures simd_seq(v).len() == 4
    ensures forall q in 0..simd_seq(v).len() { lim <= q ==> simd_seq(v)[q] == max_k }
{
    simd_seq_props(v);
    let sv = simd_seq(v);
    assert sv[0] == v[0] && sv[1] == v[1] && sv[2] == v[2] && sv[3] == v[3] by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { lim <= q ==> sv[q] == max_k }
        decreases 4 - k
    {
        if k == 0 {
            assert lim <= 0 ==> sv[0] == max_k by {};
        } else if k == 1 {
            assert lim <= 1 ==> sv[1] == max_k by {};
        } else if k == 2 {
            assert lim <= 2 ==> sv[2] == max_k by {};
        } else {
            assert lim <= 3 ==> sv[3] == max_k by {};
        }
        k += 1;
    }
}

@always_inline
pub(package) const fn simd_store_v4_at<T: SimdElement + Copy>(v: []mut T, off: usize, t: Simd<T, 4>)
    requires off <= v.len() && 4 <= v.len() - off
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), off as int, off as int + 4)
    ensures v.view()[off as int] == t[0] && v.view()[off as int + 1] == t[1] && v.view()[off as int + 2] == t[2] && v.view()[off as int + 3] == t[3]
    panics if false
{
    ghost let s0 = v.view();
    unsafe store_unaligned(v.ptr + off, t);
    seq_eq_outside_from_take_skip(v.view(), s0, off as int, off as int + 4);
}

@always_inline
pub(package) const fn simd_store_tail<T: Copy, const M: usize>(v: []mut T, base: usize, hi: usize, out: [T; M])
    requires base <= hi && hi <= v.len() && hi - base <= M
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), base as int, hi as int)
    ensures forall q in 0..hi as int - base as int { v.view()[base as int + q] == out[q as usize] }
    panics if false
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, base as int, hi as int);
    let count = hi.wrapping_sub(base);
    let mut j: usize = 0;
    while j < count
        invariant 0 <= j && j <= count && v.view().len() == s0.len()
        invariant seq_eq_outside(v.view(), s0, base as int, hi as int)
        invariant forall q in 0..j as int { v.view()[base as int + q] == out[q as usize] }
        decreases count - j
    {
        ghost let sb = v.view();
        unsafe v.ptr[base + j] = out[j];
        seq_eq_outside_update(sb, s0, base as int, hi as int, (base + j) as int, out[j]);
        j += 1;
    }
}

@always_inline
const fn simd_load_key_tail4<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    max_k: K,
) [K; 4]
    requires base <= hi && hi <= v.len() && hi - base <= 4
    ensures |buf| forall q in 0..hi as int - base as int {
        buf[q as usize] == O::to_key_spec(v.view()[base as int + q])
    }
    ensures |buf| forall q in hi as int - base as int..4 { buf[q as usize] == max_k }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [K; 4] = [max_k; 4];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == O::to_key_spec(v.view()[base as int + q]) }
        invariant forall q in i as int..4 { buf[q as usize] == max_k }
        decreases count - i
    {
        buf[i] = ord.to_key(unsafe v.ptr[base + i]);
        i += 1;
    }
    return buf;
}

lemma seq_eq_outside_preserve_key_match<T: SimdElement + Ord + Copy, K: SimdMax, const W: usize, O: SimdOrder<T, K, W>>(
    sv: Seq<K>,
    s1: Seq<T>,
    s2: Seq<T>,
    mod_lo: int,
    mod_hi: int,
    base: int,
    lim: int,
)
    requires seq_eq_outside(s2, s1, mod_lo, mod_hi)
    requires 0 <= base && base + sv.len() <= mod_lo && base + lim <= s1.len()
    requires forall q in 0..sv.len() { q < lim ==> sv[q] == O::to_key_spec(s1[base + q]) }
    ensures forall q in 0..sv.len() { q < lim ==> sv[q] == O::to_key_spec(s2[base + q]) }
{
    let n = sv.len();
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { q < lim ==> sv[q] == O::to_key_spec(s2[base + q]) }
        decreases n - k
    {
        if k < lim {
            let _ = sv[k];
            seq_eq_outside_at(s2, s1, mod_lo, mod_hi, base + k);
        }
        k += 1;
    }
}

@always_inline
const fn simd_store_v4_16_full<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    ord: O,
    r0: Simd<K, 4>,
    r1: Simd<K, 4>,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
)
    requires lo <= v.len() && 16 <= v.len() - lo
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, lo as int + 16)
    ensures forall q in 0..16 as int {
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == O::to_key_spec(
            v.view()[lo as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);
    let t2 = ord.v_from_key(r2);
    let t3 = ord.v_from_key(r3);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t0[2]) == r0[2] && O::to_key_spec(
        t0[3],
    ) == r0[3] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(t1[1]) == r1[1] && O::to_key_spec(t1[2]) == r1[2] && O::to_key_spec(
        t1[3],
    ) == r1[3] && O::to_key_spec(t2[0]) == r2[0] && O::to_key_spec(t2[1]) == r2[1] && O::to_key_spec(t2[2]) == r2[2] && O::to_key_spec(
        t2[3],
    ) == r2[3] && O::to_key_spec(t3[0]) == r3[0] && O::to_key_spec(t3[1]) == r3[1] && O::to_key_spec(t3[2]) == r3[2] && O::to_key_spec(
        t3[3],
    ) == r3[3] by {};
    simd_store_v4_at(v, lo, t0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 4, lo as int, lo as int + 16);
    simd_store_v4_at(v, lo + 4, t1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 4, lo as int + 8, lo as int, lo as int + 16);
    seq_eq_outside_trans(s2, s1, s0, lo as int, lo as int + 16);
    simd_store_v4_at(v, lo + 8, t2);
    ghost let s3 = v.view();
    seq_eq_outside_widen(s3, s2, lo as int + 8, lo as int + 12, lo as int, lo as int + 16);
    seq_eq_outside_trans(s3, s2, s0, lo as int, lo as int + 16);
    simd_store_v4_at(v, lo + 12, t3);
    ghost let s4 = v.view();
    seq_eq_outside_widen(s4, s3, lo as int + 12, lo as int + 16, lo as int, lo as int + 16);
    seq_eq_outside_trans(s4, s3, s0, lo as int, lo as int + 16);
    seq_eq_outside_preserve4(s4, s3, lo as int + 12, lo as int + 16, lo as int + 8);
    seq_eq_outside_widen(s4, s3, lo as int + 12, lo as int + 16, lo as int + 8, lo as int + 16);
    seq_eq_outside_widen(s3, s2, lo as int + 8, lo as int + 12, lo as int + 8, lo as int + 16);
    seq_eq_outside_trans(s4, s3, s2, lo as int + 8, lo as int + 16);
    seq_eq_outside_preserve4(s4, s2, lo as int + 8, lo as int + 16, lo as int + 4);
    seq_eq_outside_widen(s4, s2, lo as int + 8, lo as int + 16, lo as int + 4, lo as int + 16);
    seq_eq_outside_widen(s2, s1, lo as int + 4, lo as int + 8, lo as int + 4, lo as int + 16);
    seq_eq_outside_trans(s4, s2, s1, lo as int + 4, lo as int + 16);
    seq_eq_outside_preserve4(s4, s1, lo as int + 4, lo as int + 16, lo as int);
    simd_v4_key_match::<T, K, O>(r0, s4, lo as int, 16);
    simd_v4_key_match::<T, K, O>(r1, s4, lo as int + 4, 12);
    simd_v4_key_match::<T, K, O>(r2, s4, lo as int + 8, 8);
    simd_v4_key_match::<T, K, O>(r3, s4, lo as int + 12, 4);
    seq_cat4_key_match::<T, K, 4, O>(simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3), s4, lo as int, 16);
}

@always_inline
const fn simd_store_v4_16_tail<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    r0: Simd<K, 4>,
    r1: Simd<K, 4>,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
)
    requires base <= hi && hi <= v.len() && hi - base <= 16
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), base as int, hi as int)
    ensures forall q in 0..16 as int {
        q < hi as int - base as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == O::to_key_spec(
            v.view()[base as int + q],
        )
    }
    panics if false
{
    let n = hi.wrapping_sub(base);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);
    let t2 = ord.v_from_key(r2);
    let t3 = ord.v_from_key(r3);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t0[2]) == r0[2] && O::to_key_spec(
        t0[3],
    ) == r0[3] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(t1[1]) == r1[1] && O::to_key_spec(t1[2]) == r1[2] && O::to_key_spec(
        t1[3],
    ) == r1[3] && O::to_key_spec(t2[0]) == r2[0] && O::to_key_spec(t2[1]) == r2[1] && O::to_key_spec(t2[2]) == r2[2] && O::to_key_spec(
        t2[3],
    ) == r2[3] && O::to_key_spec(t3[0]) == r3[0] && O::to_key_spec(t3[1]) == r3[1] && O::to_key_spec(t3[2]) == r3[2] && O::to_key_spec(
        t3[3],
    ) == r3[3] by {};
    let out: [T; 16] = [
        t0[0],
        t0[1],
        t0[2],
        t0[3],
        t1[0],
        t1[1],
        t1[2],
        t1[3],
        t2[0],
        t2[1],
        t2[2],
        t2[3],
        t3[0],
        t3[1],
        t3[2],
        t3[3],
    ];
    simd_store_tail::<T, 16>(v, base, hi, out);
    simd_v4_key_match::<T, K, O>(r0, v.view(), base as int, n as int);
    simd_v4_key_match::<T, K, O>(r1, v.view(), base as int + 4, n as int - 4);
    simd_v4_key_match::<T, K, O>(r2, v.view(), base as int + 8, n as int - 8);
    simd_v4_key_match::<T, K, O>(r3, v.view(), base as int + 12, n as int - 12);
    seq_cat4_key_match::<T, K, 4, O>(
        simd_seq(r0),
        simd_seq(r1),
        simd_seq(r2),
        simd_seq(r3),
        v.view(),
        base as int,
        n as int,
    );
}

@always_inline
const fn simd_store_v4_32<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    r0: Simd<K, 4>,
    r1: Simd<K, 4>,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
    r4: Simd<K, 4>,
    r5: Simd<K, 4>,
    r6: Simd<K, 4>,
    r7: Simd<K, 4>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..32 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        )[q] == O::to_key_spec(v.view()[lo as int + q])
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    simd_store_v4_16_full(v, lo, ord, r0, r1, r2, r3);
    ghost let s4 = v.view();
    seq_eq_outside_widen(s4, s0, lo as int, lo as int + 16, lo as int, hi as int);
    simd_store_v4_16_tail(v, lo + 16, hi, ord, r4, r5, r6, r7);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s4, lo as int + 16, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s4, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    simd_seq_props(r0);
    simd_seq_props(r1);
    simd_seq_props(r2);
    simd_seq_props(r3);
    simd_seq_props(r4);
    simd_seq_props(r5);
    simd_seq_props(r6);
    simd_seq_props(r7);
    ghost let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
    ghost let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
    seq_eq_outside_preserve_key_match::<T, K, 4, O>(sr_lo, s4, sf, lo as int + 16, hi as int, lo as int, 16);
    seq_cat2_key_match::<T, K, 4, O>(sr_lo, sr_hi, sf, lo as int, n as int);
}

@always_inline
const fn simd_load_v4_16_full<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    ord: O,
) (Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>)
    requires lo <= v.len() && 16 <= v.len() - lo
    ensures |res| forall q in 0..16 as int {
        simd_seq(res.0).concat(simd_seq(res.1)).concat(simd_seq(res.2).concat(simd_seq(res.3)))[q] == O::to_key_spec(
            v.view()[lo as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let a0 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo));
    let a1 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo + 4));
    let a2 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo + 8));
    let a3 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo + 12));
    simd_v4_key_match::<T, K, O>(a0, s0, lo as int, 16);
    simd_v4_key_match::<T, K, O>(a1, s0, lo as int + 4, 12);
    simd_v4_key_match::<T, K, O>(a2, s0, lo as int + 8, 8);
    simd_v4_key_match::<T, K, O>(a3, s0, lo as int + 12, 4);
    seq_cat4_key_match::<T, K, 4, O>(simd_seq(a0), simd_seq(a1), simd_seq(a2), simd_seq(a3), s0, lo as int, 16);
    return (a0, a1, a2, a3);
}

@always_inline
const fn simd_load_v4_16_tail<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    max_k: K,
) (Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>)
    requires base <= hi && hi <= v.len() && hi - base <= 16
    ensures |res| forall q in 0..16 as int {
        q < hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == O::to_key_spec(v.view()[base as int + q])
    }
    ensures |res| forall q in 0..16 as int {
        q >= hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == max_k
    }
    panics if false
{
    ghost let s0 = v.view();
    let count = hi.wrapping_sub(base);
    let mut b_buf: [K; 16] = [max_k; 16];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count && v.view() == s0
        invariant forall q in 0..i as int { b_buf[q as usize] == O::to_key_spec(s0[base as int + q]) }
        invariant forall q in i as int..16 { b_buf[q as usize] == max_k }
        decreases count - i
    {
        b_buf[i] = ord.to_key(unsafe v.ptr[base + i]);
        i += 1;
    }
    let b0 = Simd::<K, 4>::from_array([b_buf[0], b_buf[1], b_buf[2], b_buf[3]]);
    let b1 = Simd::<K, 4>::from_array([b_buf[4], b_buf[5], b_buf[6], b_buf[7]]);
    let b2 = Simd::<K, 4>::from_array([b_buf[8], b_buf[9], b_buf[10], b_buf[11]]);
    let b3 = Simd::<K, 4>::from_array([b_buf[12], b_buf[13], b_buf[14], b_buf[15]]);
    simd_v4_key_match::<T, K, O>(b0, s0, base as int, count as int);
    simd_v4_key_match::<T, K, O>(b1, s0, base as int + 4, count as int - 4);
    simd_v4_key_match::<T, K, O>(b2, s0, base as int + 8, count as int - 8);
    simd_v4_key_match::<T, K, O>(b3, s0, base as int + 12, count as int - 12);
    simd_v4_pad_match(b0, count as int, max_k);
    simd_v4_pad_match(b1, count as int - 4, max_k);
    simd_v4_pad_match(b2, count as int - 8, max_k);
    simd_v4_pad_match(b3, count as int - 12, max_k);
    seq_cat4_key_match::<T, K, 4, O>(
        simd_seq(b0),
        simd_seq(b1),
        simd_seq(b2),
        simd_seq(b3),
        s0,
        base as int,
        count as int,
    );
    seq_cat4_pad_match(simd_seq(b0), simd_seq(b1), simd_seq(b2), simd_seq(b3), count as int, max_k);
    return (b0, b1, b2, b3);
}

const fn simd_sort_small_v4_32<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    requires max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let (a_in0, a_in1, a_in2, a_in3) = simd_load_v4_16_full(v, lo, ord);
    let (a0, a1, a2, a3) = simd_sort16_v4(a_in0, a_in1, a_in2, a_in3);
    let (b_in0, b_in1, b_in2, b_in3) = simd_load_v4_16_tail(v, lo + 16, hi, ord, max_k);
    let (b0, b1, b2, b3) = simd_sort16_v4(b_in0, b_in1, b_in2, b_in3);
    let (r0, r1, r2, r3, r4, r5, r6, r7) = simd_merge8::<K, 4, SimdBitonic4>(a0, a1, a2, a3, b0, b1, b2, b3);
    simd_store_v4_32(v, lo, hi, ord, r0, r1, r2, r3, r4, r5, r6, r7);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(a_in0);
        simd_seq_props(a_in1);
        simd_seq_props(a_in2);
        simd_seq_props(a_in3);
        simd_seq_props(b_in0);
        simd_seq_props(b_in1);
        simd_seq_props(b_in2);
        simd_seq_props(b_in3);
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        simd_seq_props(r4);
        simd_seq_props(r5);
        simd_seq_props(r6);
        simd_seq_props(r7);
        let sa_in = simd_seq(a_in0).concat(simd_seq(a_in1)).concat(simd_seq(a_in2).concat(simd_seq(a_in3)));
        let sb_in = simd_seq(b_in0).concat(simd_seq(b_in1)).concat(simd_seq(b_in2).concat(simd_seq(b_in3)));
        let sa = simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3)));
        let sb = simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3)));
        let padded = sa_in.concat(sb_in);
        let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
        let sorted_k = sr_lo.concat(sr_hi);
        seq_perm_concat(sa, sb, sa_in, sb_in);
        perm_trans_cf(sorted_k, sa.concat(sb), padded);
        seq_cat2_key_match::<T, K, 4, O>(sa_in, sb_in, s0, lo as int, n as int);
        seq_cat2_pad_match(sa_in, sb_in, n as int, max_k);
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

@always_inline
const fn simd_load_v4_8_var<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    max_k: K,
) (Simd<K, 4>, Simd<K, 4>)
    requires base <= hi && hi <= v.len() && hi - base <= 8
    ensures |res| forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1))[q] == O::to_key_spec(
            v.view()[base as int + q],
        )
    }
    ensures |res| forall q in 0..8 as int {
        q >= hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1))[q] == max_k
    }
    panics if false
{
    ghost let s0 = v.view();
    let count = hi.wrapping_sub(base);
    let max_v = Simd::<K, 4>::splat(max_k);
    let mut v2 = max_v;
    let mut v3 = max_v;
    if count >= 4 {
        v2 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + base));
        if count == 8 {
            v3 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + base + 4));
        } else {
            let buf = simd_load_key_tail4::<T, K, O>(v, base + 4, hi, ord, max_k);
            v3 = Simd::<K, 4>::from_array(buf);
        }
    } else {
        let buf = simd_load_key_tail4::<T, K, O>(v, base, hi, ord, max_k);
        v2 = Simd::<K, 4>::from_array(buf);
    }
    simd_v4_key_match::<T, K, O>(v2, s0, base as int, count as int);
    simd_v4_key_match::<T, K, O>(v3, s0, base as int + 4, count as int - 4);
    simd_v4_pad_match(v2, count as int, max_k);
    simd_v4_pad_match(v3, count as int - 4, max_k);
    seq_cat2_key_match::<T, K, 4, O>(simd_seq(v2), simd_seq(v3), s0, base as int, count as int);
    seq_cat2_pad_match(simd_seq(v2), simd_seq(v3), count as int, max_k);
    return (v2, v3);
}

@always_inline
const fn simd_load_v4_16<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
) (Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    ensures |res| forall q in 0..16 as int {
        q < hi as int - lo as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == O::to_key_spec(v.view()[lo as int + q])
    }
    ensures |res| forall q in 0..16 as int {
        q >= hi as int - lo as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == max_k
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo));
    let v1 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo + 4));
    let (v2, v3) = simd_load_v4_8_var(v, lo + 8, hi, ord, max_k);
    simd_v4_key_match::<T, K, O>(v0, s0, lo as int, n as int);
    simd_v4_key_match::<T, K, O>(v1, s0, lo as int + 4, n as int - 4);
    simd_v4_pad_match(v0, n as int, max_k);
    simd_v4_pad_match(v1, n as int - 4, max_k);
    simd_seq_props(v2);
    simd_seq_props(v3);
    seq_cat2_key_match::<T, K, 4, O>(simd_seq(v0), simd_seq(v1), s0, lo as int, n as int);
    seq_cat2_pad_match(simd_seq(v0), simd_seq(v1), n as int, max_k);
    seq_cat2_key_match::<T, K, 4, O>(
        simd_seq(v0).concat(simd_seq(v1)),
        simd_seq(v2).concat(simd_seq(v3)),
        s0,
        lo as int,
        n as int,
    );
    seq_cat2_pad_match(simd_seq(v0).concat(simd_seq(v1)), simd_seq(v2).concat(simd_seq(v3)), n as int, max_k);
    return (v0, v1, v2, v3);
}

@always_inline
const fn simd_store_v4_8_var<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
)
    requires base <= hi && hi <= v.len() && hi - base <= 8
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), base as int, hi as int)
    ensures forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(r2).concat(simd_seq(r3))[q] == O::to_key_spec(
            v.view()[base as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let count = hi.wrapping_sub(base);
    let t2 = ord.v_from_key(r2);
    let t3 = ord.v_from_key(r3);

    assert O::to_key_spec(t2[0]) == r2[0] && O::to_key_spec(t2[1]) == r2[1] && O::to_key_spec(t2[2]) == r2[2] && O::to_key_spec(
        t2[3],
    ) == r2[3] && O::to_key_spec(t3[0]) == r3[0] && O::to_key_spec(t3[1]) == r3[1] && O::to_key_spec(t3[2]) == r3[2] && O::to_key_spec(
        t3[3],
    ) == r3[3] by {};
    if count >= 4 {
        simd_store_v4_at(v, base, t2);
        ghost let s1 = v.view();
        seq_eq_outside_widen(s1, s0, base as int, base as int + 4, base as int, hi as int);
        if count == 8 {
            simd_store_v4_at(v, base + 4, t3);
            seq_eq_outside_widen(v.view(), s1, base as int + 4, base as int + 8, base as int, hi as int);
            seq_eq_outside_trans(v.view(), s1, s0, base as int, hi as int);
            seq_eq_outside_preserve4(v.view(), s1, base as int + 4, base as int + 8, base as int);
        } else {
            simd_store_tail::<T, 4>(v, base + 4, hi, t3.to_array());
            seq_eq_outside_widen(v.view(), s1, base as int + 4, hi as int, base as int, hi as int);
            seq_eq_outside_trans(v.view(), s1, s0, base as int, hi as int);
            seq_eq_outside_preserve4(v.view(), s1, base as int + 4, hi as int, base as int);
        }
    } else {
        simd_store_tail::<T, 4>(v, base, hi, t2.to_array());
    }
    simd_v4_key_match::<T, K, O>(r2, v.view(), base as int, count as int);
    simd_v4_key_match::<T, K, O>(r3, v.view(), base as int + 4, count as int - 4);
    seq_cat2_key_match::<T, K, 4, O>(simd_seq(r2), simd_seq(r3), v.view(), base as int, count as int);
}

@always_inline
const fn simd_store_v4_16<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    r0: Simd<K, 4>,
    r1: Simd<K, 4>,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..16 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == O::to_key_spec(
            v.view()[lo as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t0[2]) == r0[2] && O::to_key_spec(
        t0[3],
    ) == r0[3] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(t1[1]) == r1[1] && O::to_key_spec(t1[2]) == r1[2] && O::to_key_spec(
        t1[3],
    ) == r1[3] by {};
    simd_store_v4_at(v, lo, t0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 4, lo as int, hi as int);
    simd_store_v4_at(v, lo + 4, t1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 4, lo as int + 8, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    seq_eq_outside_preserve4(s2, s1, lo as int + 4, lo as int + 8, lo as int);
    simd_v4_key_match::<T, K, O>(r0, s2, lo as int, 8);
    simd_v4_key_match::<T, K, O>(r1, s2, lo as int + 4, 4);
    seq_cat2_key_match::<T, K, 4, O>(simd_seq(r0), simd_seq(r1), s2, lo as int, 8);
    simd_store_v4_8_var(v, lo + 8, hi, ord, r2, r3);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s2, lo as int + 8, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s2, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    simd_seq_props(r2);
    simd_seq_props(r3);
    ghost let sr_lo = simd_seq(r0).concat(simd_seq(r1));
    ghost let sr_hi = simd_seq(r2).concat(simd_seq(r3));
    seq_eq_outside_preserve_key_match::<T, K, 4, O>(sr_lo, s2, sf, lo as int + 8, hi as int, lo as int, 8);
    seq_cat2_key_match::<T, K, 4, O>(sr_lo, sr_hi, sf, lo as int, n as int);
}

const fn simd_sort_small_v4_16<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    requires max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let (v0, v1, v2, v3) = simd_load_v4_16(v, lo, hi, ord, max_k);
    let (r0, r1, r2, r3) = simd_sort16_v4(v0, v1, v2, v3);
    simd_store_v4_16(v, lo, hi, ord, r0, r1, r2, r3);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(v0);
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(v3);
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        let padded = simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3)));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

const fn simd_sort_small_v4_8<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 4 && hi - lo <= 8
    requires max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0_in = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo));
    let v0 = simd_sort_v4(v0_in);
    let buf = simd_load_key_tail4::<T, K, O>(v, lo + 4, hi, ord, max_k);
    let v1_in = Simd::<K, 4>::from_array(buf);
    let v1 = simd_sort_v4(v1_in);
    let (r0, r1) = simd_merge2::<K, 4, SimdBitonic4>(v0, v1);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t0[2]) == r0[2] && O::to_key_spec(
        t0[3],
    ) == r0[3] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(t1[1]) == r1[1] && O::to_key_spec(t1[2]) == r1[2] && O::to_key_spec(
        t1[3],
    ) == r1[3] by {};
    simd_store_v4_at(v, lo, t0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 4, lo as int, hi as int);
    simd_store_tail::<T, 4>(v, lo + 4, hi, t1.to_array());
    seq_eq_outside_preserve4(v.view(), s1, lo as int + 4, hi as int, lo as int);
    seq_eq_outside_widen(v.view(), s1, lo as int + 4, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(v.view(), s1, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(v.view(), s0, lo as int, hi as int);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_v4_key_match::<T, K, O>(v0_in, s0, lo as int, n as int);
        simd_v4_key_match::<T, K, O>(v1_in, s0, lo as int + 4, n as int - 4);
        simd_v4_pad_match(v0_in, n as int, max_k);
        simd_v4_pad_match(v1_in, n as int - 4, max_k);
        simd_v4_key_match::<T, K, O>(r0, v.view(), lo as int, n as int);
        simd_v4_key_match::<T, K, O>(r1, v.view(), lo as int + 4, n as int - 4);
        let padded = simd_seq(v0_in).concat(simd_seq(v1_in));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1));
        seq_perm_concat(simd_seq(v0), simd_seq(v1), simd_seq(v0_in), simd_seq(v1_in));
        perm_trans_cf(sorted_k, simd_seq(v0).concat(simd_seq(v1)), padded);
        seq_cat2_key_match::<T, K, 4, O>(simd_seq(v0_in), simd_seq(v1_in), s0, lo as int, n as int);
        seq_cat2_pad_match(simd_seq(v0_in), simd_seq(v1_in), n as int, max_k);
        seq_cat2_key_match::<T, K, 4, O>(simd_seq(r0), simd_seq(r1), v.view(), lo as int, n as int);
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

pub(package) const fn simd_sort_small_v4<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
)
    requires lo <= hi && hi <= v.len() && hi - lo <= 32
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        seq_sorted_range_from_adj::<T>(s0, lo as int, hi as int);
        return;
    }
    if n == 2 {
        let a = unsafe v.ptr[lo];
        let b = unsafe v.ptr[lo + 1];
        let ka = ord.to_key(a);
        let kb = ord.to_key(b);
        ord.key_lt(b, a, kb, ka);
        ord.key_lt(a, b, ka, kb);
        if ka > kb {
            unsafe v.ptr[lo] = b;
            unsafe v.ptr[lo + 1] = a;
            assert v.view() == s0.update(lo as int, b).update(lo as int + 1, a) by {};
            seq_perm_swap(s0, lo as int, lo as int + 1);
            seq_eq_outside_from_take_skip(v.view(), s0, lo as int, hi as int);
            assert !T::less(&a, &b) by {
                T::less_irrefl(&a);
                if T::less(&a, &b) {
                    T::less_trans(&a, &b, &a);
                }
            };
        }
        seq_sorted_range_from_adj::<T>(v.view(), lo as int, hi as int);
        return;
    }
    let max_k = ord.key_max();
    if n <= 4 {
        let mut buf: [K; 4] = [max_k; 4];
        let mut i: usize = 0;
        while i < n
            invariant 0 <= i && i <= n && v.view() == s0
            invariant forall q in 0..i as int { buf[q as usize] == O::to_key_spec(s0[lo as int + q]) }
            invariant forall q in i as int..4 { buf[q as usize] == max_k }
            decreases n - i
        {
            buf[i] = ord.to_key(unsafe v.ptr[lo + i]);
            i += 1;
        }
        let v_in = Simd::<K, 4>::from_array(buf);
        let r = simd_sort_v4(v_in);
        let t = ord.v_from_key(r);

        assert O::to_key_spec(t[0]) == r[0] && O::to_key_spec(t[1]) == r[1] && O::to_key_spec(t[2]) == r[2] && O::to_key_spec(
            t[3],
        ) == r[3] by {};
        let s = t.to_array();
        let mut j: usize = 0;
        while j < n
            invariant 0 <= j && j <= n && v.view().len() == s0.len()
            invariant v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(hi as int)
            invariant forall q in 0..j as int { v.view()[lo as int + q] == s[q as usize] }
            decreases n - j
        {
            ghost let sb = v.view();
            unsafe v.ptr[lo + j] = s[j];
            assert v.view().take(lo as int) == sb.take(lo as int) && v.view().skip(hi as int) == sb.skip(hi as int) by {};
            j += 1;
        }

        assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
            T,
            OrdLess<T>
        >(v.view(), lo as int, hi as int) by {
            simd_v4_key_match::<T, K, O>(v_in, s0, lo as int, n as int);
            simd_v4_pad_match(v_in, n as int, max_k);
            simd_v4_key_match::<T, K, O>(r, v.view(), lo as int, n as int);
            simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, simd_seq(v_in), simd_seq(r), max_k);
        };
        return;
    }
    if n <= 8 {
        simd_sort_small_v4_8(v, lo, hi, ord, max_k);
        return;
    }
    if n <= 16 {
        simd_sort_small_v4_16(v, lo, hi, ord, max_k);
        return;
    }
    simd_sort_small_v4_32(v, lo, hi, ord, max_k);
}
