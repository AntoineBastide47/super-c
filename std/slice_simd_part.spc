// SIMD partitioning, PDQ kernels, and sort/select dispatch.
import std::spec::seq as *;

const fn simd_partition_v2<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>, const STRICT: usize>(
    v: []mut T,
    lo: usize,
    hi: usize,
    piv: T,
    ord: O,
) usize
    requires lo <= hi && hi <= v.len()
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    if lo == hi {
        return lo;
    }
    let piv_k = ord.to_key(piv);
    let pk0 = piv_k;
    let first = unsafe v.ptr[lo];
    let fk = ord.to_key(first);
    ord.key_lt(first, piv, fk, pk0);
    ord.key_lt(piv, first, pk0, fk);
    let f_left = if STRICT != 0 {
        fk < pk0
    } else {
        !(pk0 < fk)
    } as usize;
    assert v.view().update(lo as int, first) == s0 by {};
    let mut lt = lo;
    let mut i = lo + 1;
    while i < hi
        invariant lo <= lt && lt < i && i <= hi && hi <= v.len()
        invariant v.view().len() == s0.len() && piv_k == O::to_key_spec(piv)
        invariant seq_eq_outside(v.view().update(i as int - 1, first), s0, lo as int, hi as int)
        invariant seq_perm(v.view().update(i as int - 1, first), s0)
        invariant STRICT != 0 ==> forall a in lo as int..lt as int { T::less(&v.view()[a], &piv) }
        invariant STRICT != 0 ==> forall b in lt as int..i as int - 1 { !T::less(&v.view()[b], &piv) }
        invariant STRICT == 0 ==> forall a in lo as int..lt as int { !T::less(&piv, &v.view()[a]) }
        invariant STRICT == 0 ==> forall b in lt as int..i as int - 1 { T::less(&piv, &v.view()[b]) }
        decreases hi - i
    {
        let x = unsafe v.ptr[i];
        let xk = ord.to_key(x);
        let pk = piv_k;
        ord.key_lt(x, piv, xk, pk);
        ord.key_lt(piv, x, pk, xk);
        let is_left = if STRICT != 0 {
            xk < pk
        } else {
            !(pk < xk)
        } as usize;
        ghost let sb = v.view();
        unsafe v.ptr[i - 1] = unsafe v.ptr[lt];
        unsafe v.ptr[lt] = x;

        assert seq_perm(v.view().update(i as int, first), s0) && seq_eq_outside(
            v.view().update(i as int, first),
            s0,
            lo as int,
            hi as int,
        ) by {
            lomuto_step_perm(sb, v.view(), s0, lo as int, hi as int, lt as int, i as int, first);
        };
        lt += is_left;
        i += 1;
    }
    ghost let sb_end = v.view();
    unsafe v.ptr[hi - 1] = unsafe v.ptr[lt];
    unsafe v.ptr[lt] = first;
    assert seq_perm(v.view(), s0) && seq_eq_outside(v.view(), s0, lo as int, hi as int) by {
        lomuto_end_perm(sb_end, v.view(), s0, lo as int, hi as int, lt as int, first);
    };
    return lt + f_left;
}

spec fn key_lt_val<K: Ord>(a: K, b: K) bool {
    return K::less(&a, &b);
}

@opaque
spec fn swap_idx(x: int, a: int, b: int) int {
    return if x == a {
        b
    } else if x == b {
        a
    } else {
        x
    };
}

lemma swap_idx_inj(x: int, y: int, a: int, b: int)
    requires x != y
    ensures swap_idx(x, a, b) != swap_idx(y, a, b)
{}

lemma seq_swap_at<T>(s: Seq<T>, a: int, b: int, k: int)
    requires 0 <= a && a < s.len() && 0 <= b && b < s.len() && 0 <= k && k < s.len()
    ensures s.update(a, s[b]).update(b, s[a])[swap_idx(k, a, b)] == s[k]
    ensures 0 <= swap_idx(k, a, b) && swap_idx(k, a, b) < s.len()
    ensures swap_idx(k, a, b) == a == (k == b)
    ensures swap_idx(k, a, b) == b == (k == a)
    ensures k < a && k < b ==> swap_idx(k, a, b) == k
{}

lemma seq4_perm_s2<T>(s: Seq<T>, sa: Seq<T>, k2: int, k3: int)
    requires s.len() == 4 && sa.len() == 4
    requires k2 == 2 && k3 == 3 || k2 == 3 && k3 == 2
    requires s[0] == sa[0] && s[1] == sa[1] && s[k2] == sa[2] && s[k3] == sa[3]
    ensures seq_perm(sa, s)
{
    let s3 = s.update(2, s[k2]).update(k2, s[2]);
    seq_perm_swap(s, 2, k2);
    assert s3[0] == sa[0] && s3[1] == sa[1] && s3[2] == sa[2] && s3[3] == sa[3] by {};
    let mut q: int = 0;
    while q < 4
        invariant 0 <= q && q <= 4
        invariant forall i in 0..q { s3[i] == sa[i] }
        decreases 4 - q
    {
        if q == 0 {
            assert s3[0] == sa[0] by {};
        } else if q == 1 {
            assert s3[1] == sa[1] by {};
        } else if q == 2 {
            assert s3[2] == sa[2] by {};
        } else {
            assert s3[3] == sa[3] by {};
        }
        q += 1;
    }
    assert s3 == sa by {};
    seq_perm_sym(s3, s);
    seq_eq_sorted_perm_only(s, sa, s3);
    seq_perm_sym(s, sa);
}

lemma seq4_perm_s1<T>(s: Seq<T>, sa: Seq<T>, j1: int, j2: int, j3: int)
    requires s.len() == 4 && sa.len() == 4
    requires 1 <= j1 && j1 < 4 && 1 <= j2 && j2 < 4 && 1 <= j3 && j3 < 4
    requires j1 != j2 && j1 != j3 && j2 != j3
    requires s[0] == sa[0] && s[j1] == sa[1] && s[j2] == sa[2] && s[j3] == sa[3]
    ensures seq_perm(sa, s)
{
    let s2 = s.update(1, s[j1]).update(j1, s[1]);
    seq_perm_swap(s, 1, j1);
    let k2 = swap_idx(j2, 1, j1);
    let k3 = swap_idx(j3, 1, j1);
    seq_swap_at(s, 1, j1, 0);
    seq_swap_at(s, 1, j1, j1);
    seq_swap_at(s, 1, j1, j2);
    seq_swap_at(s, 1, j1, j3);
    swap_idx_inj(j2, 0, 1, j1);
    swap_idx_inj(j3, 0, 1, j1);
    swap_idx_inj(j2, j3, 1, j1);
    assert (k2 == 2 && k3 == 3 || k2 == 3 && k3 == 2) && s2[0] == sa[0] && s2[1] == sa[1] && s2[k2] == sa[2] && s2[k3] == sa[3] by {};
    seq4_perm_s2(s2, sa, k2, k3);
    seq_perm_trans(sa, s2, s);
}

lemma simd_v4_perm_bij<T: SimdElement>(a: Simd<T, 4>, b: Simd<T, 4>, i0: int, i1: int, i2: int, i3: int)
    requires 0 <= i0 && i0 < 4 && 0 <= i1 && i1 < 4 && 0 <= i2 && i2 < 4 && 0 <= i3 && i3 < 4
    requires i0 != i1 && i0 != i2 && i0 != i3 && i1 != i2 && i1 != i3 && i2 != i3
    requires a[0] == simd_seq(b)[i0] && a[1] == simd_seq(b)[i1] && a[2] == simd_seq(b)[i2] && a[3] == simd_seq(b)[i3]
    ensures seq_perm(simd_seq(a), simd_seq(b))
{
    simd_seq_props(a);
    simd_seq_props(b);
    let sa = simd_seq(a);
    let sb = simd_seq(b);
    let s1 = sb.update(0, sb[i0]).update(i0, sb[0]);
    seq_perm_swap(sb, 0, i0);
    let j1 = swap_idx(i1, 0, i0);
    let j2 = swap_idx(i2, 0, i0);
    let j3 = swap_idx(i3, 0, i0);
    seq_swap_at(sb, 0, i0, i0);
    seq_swap_at(sb, 0, i0, i1);
    seq_swap_at(sb, 0, i0, i2);
    seq_swap_at(sb, 0, i0, i3);
    swap_idx_inj(i1, i2, 0, i0);
    swap_idx_inj(i1, i3, 0, i0);
    swap_idx_inj(i2, i3, 0, i0);
    assert 1 <= j1 && j1 < 4 && 1 <= j2 && j2 < 4 && 1 <= j3 && j3 < 4 && j1 != j2 && j1 != j3 && j2 != j3 by {};
    assert s1[0] == sa[0] && s1[j1] == sa[1] && s1[j2] == sa[2] && s1[j3] == sa[3] by {};
    seq4_perm_s1(s1, sa, j1, j2, j3);
    seq_perm_trans(sa, s1, sb);
}

spec fn mask_lane_ok<T: SimdElement>(cur: Simd<T, 4>, m: Mask<4>, x: T, want: bool) bool {
    return x == cur[0] && m.get(0) == want || x == cur[1] && m.get(1) == want || x == cur[2] && m.get(2) == want || x == cur[3] && m.get(
        3,
    ) == want;
}

lemma simd_part_mask_v4_done<T: SimdElement>(
    cur: Simd<T, 4>,
    m: Mask<4>,
    vp: Simd<T, 4>,
    lt: usize,
    i0: int,
    i1: int,
    i2: int,
    i3: int,
)
    requires lt <= 4
    requires 0 <= i0 && i0 < 4 && 0 <= i1 && i1 < 4 && 0 <= i2 && i2 < 4 && 0 <= i3 && i3 < 4
    requires i0 != i1 && i0 != i2 && i0 != i3 && i1 != i2 && i1 != i3 && i2 != i3
    requires vp[0] == cur[i0 as usize] && vp[1] == cur[i1 as usize] && vp[2] == cur[i2 as usize] && vp[3] == cur[i3 as usize]
    requires m.get(i0 as usize) == 0 < lt
    requires m.get(i1 as usize) == 1 < lt
    requires m.get(i2 as usize) == 2 < lt
    requires m.get(i3 as usize) == 3 < lt
    ensures simd_seq(vp).len() == 4
    ensures seq_perm(simd_seq(vp), simd_seq(cur))
    ensures mask_lane_ok(cur, m, vp[0], 0 < lt)
    ensures mask_lane_ok(cur, m, vp[1], 1 < lt)
    ensures mask_lane_ok(cur, m, vp[2], 2 < lt)
    ensures mask_lane_ok(cur, m, vp[3], 3 < lt)
{
    simd_seq_props(cur);
    simd_seq_props(vp);
    simd_v4_perm_bij(vp, cur, i0, i1, i2, i3);
}

lemma simd_v4_part_range<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>, const STRICT: usize>(
    vp: Simd<T, 4>,
    lt: usize,
    pk0: K,
)
    requires lt <= 4
    requires STRICT != 0 ==> 0 < lt ==> key_lt_val(O::to_key_spec(vp[0]), pk0)
    requires STRICT != 0 ==> 1 < lt ==> key_lt_val(O::to_key_spec(vp[1]), pk0)
    requires STRICT != 0 ==> 2 < lt ==> key_lt_val(O::to_key_spec(vp[2]), pk0)
    requires STRICT != 0 ==> 3 < lt ==> key_lt_val(O::to_key_spec(vp[3]), pk0)
    requires STRICT != 0 ==> lt <= 0 ==> !key_lt_val(O::to_key_spec(vp[0]), pk0)
    requires STRICT != 0 ==> lt <= 1 ==> !key_lt_val(O::to_key_spec(vp[1]), pk0)
    requires STRICT != 0 ==> lt <= 2 ==> !key_lt_val(O::to_key_spec(vp[2]), pk0)
    requires STRICT != 0 ==> lt <= 3 ==> !key_lt_val(O::to_key_spec(vp[3]), pk0)
    requires STRICT == 0 ==> 0 < lt ==> !key_lt_val(pk0, O::to_key_spec(vp[0]))
    requires STRICT == 0 ==> 1 < lt ==> !key_lt_val(pk0, O::to_key_spec(vp[1]))
    requires STRICT == 0 ==> 2 < lt ==> !key_lt_val(pk0, O::to_key_spec(vp[2]))
    requires STRICT == 0 ==> 3 < lt ==> !key_lt_val(pk0, O::to_key_spec(vp[3]))
    requires STRICT == 0 ==> lt <= 0 ==> key_lt_val(pk0, O::to_key_spec(vp[0]))
    requires STRICT == 0 ==> lt <= 1 ==> key_lt_val(pk0, O::to_key_spec(vp[1]))
    requires STRICT == 0 ==> lt <= 2 ==> key_lt_val(pk0, O::to_key_spec(vp[2]))
    requires STRICT == 0 ==> lt <= 3 ==> key_lt_val(pk0, O::to_key_spec(vp[3]))
    ensures STRICT != 0 ==> forall i in 0..lt as int { key_lt_val(O::to_key_spec(simd_seq(vp)[i]), pk0) }
    ensures STRICT != 0 ==> forall i in lt as int..4 { !key_lt_val(O::to_key_spec(simd_seq(vp)[i]), pk0) }
    ensures STRICT == 0 ==> forall i in 0..lt as int { !key_lt_val(pk0, O::to_key_spec(simd_seq(vp)[i])) }
    ensures STRICT == 0 ==> forall i in lt as int..4 { key_lt_val(pk0, O::to_key_spec(simd_seq(vp)[i])) }
{
    simd_seq_props(vp);
    let svp = simd_seq(vp);
    let mut q: int = 0;
    while q < 4
        invariant 0 <= q && q <= 4
        invariant STRICT != 0 ==> forall i in 0..q { i < lt as int ==> key_lt_val(O::to_key_spec(svp[i]), pk0) }
        invariant STRICT != 0 ==> forall i in 0..q { i >= lt as int ==> !key_lt_val(O::to_key_spec(svp[i]), pk0) }
        invariant STRICT == 0 ==> forall i in 0..q { i < lt as int ==> !key_lt_val(pk0, O::to_key_spec(svp[i])) }
        invariant STRICT == 0 ==> forall i in 0..q { i >= lt as int ==> key_lt_val(pk0, O::to_key_spec(svp[i])) }
        decreases 4 - q
    {
        if q == 0 {
            assert svp[0] == vp[0] by {};
        } else if q == 1 {
            assert svp[1] == vp[1] by {};
        } else if q == 2 {
            assert svp[2] == vp[2] by {};
        } else {
            assert svp[3] == vp[3] by {};
        }
        q += 1;
    }
}

@always_inline
const fn simd_part_mask_v4_32<T: SimdElement>(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize)
    ensures |res| res.1 <= 4
    ensures |res| simd_seq(res.0).len() == 4
    ensures |res| seq_perm(simd_seq(res.0), simd_seq(cur))
    ensures |res| mask_lane_ok(cur, m, res.0[0], 0 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[1], 1 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[2], 2 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[3], 3 < res.1)
    panics if false
{
    let bits = m.to_bits() as usize;
    let lt = (unsafe SIMD_POP4[bits]) as usize;
    let perm = unsafe load_unaligned::<u8, 16>((&SIMD_PERM4_32[0]) as *const u8 + bits.wrapping_mul(16));
    let vp = swizzle_or_zero(cur.bitcast::<u8, 16>(), perm).bitcast::<T, 4>();

    assert lt <= 4 && simd_seq(vp).len() == 4 && seq_perm(simd_seq(vp), simd_seq(cur)) && mask_lane_ok(
        cur,
        m,
        vp[0],
        0 < lt,
    ) && mask_lane_ok(cur, m, vp[1], 1 < lt) && mask_lane_ok(cur, m, vp[2], 2 < lt) && mask_lane_ok(
        cur,
        m,
        vp[3],
        3 < lt,
    ) by {
        if bits < 8 {
            if bits < 4 {
                if bits < 2 {
                    if bits == 0 {
                        simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                    } else {
                        simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                    }
                } else if bits == 2 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 1, 0, 2, 3);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                }
            } else if bits < 6 {
                if bits == 4 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 2, 0, 1, 3);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 2, 1, 3);
                }
            } else if bits == 6 {
                simd_part_mask_v4_done(cur, m, vp, lt, 1, 2, 0, 3);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
            }
        } else if bits < 12 {
            if bits < 10 {
                if bits == 8 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 3, 0, 1, 2);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 3, 1, 2);
                }
            } else if bits == 10 {
                simd_part_mask_v4_done(cur, m, vp, lt, 1, 3, 0, 2);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 3, 2);
            }
        } else if bits < 14 {
            if bits == 12 {
                simd_part_mask_v4_done(cur, m, vp, lt, 2, 3, 0, 1);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 2, 3, 1);
            }
        } else if bits == 14 {
            simd_part_mask_v4_done(cur, m, vp, lt, 1, 2, 3, 0);
        } else {
            simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
        }
    };
    return (vp, lt);
}

@always_inline
const fn simd_part_mask_v4_16<T: SimdInt>(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize)
    ensures |res| res.1 <= 4
    ensures |res| simd_seq(res.0).len() == 4
    ensures |res| seq_perm(simd_seq(res.0), simd_seq(cur))
    ensures |res| mask_lane_ok(cur, m, res.0[0], 0 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[1], 1 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[2], 2 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[3], 3 < res.1)
    panics if false
{
    let bits = m.to_bits() as usize;
    let lt = (unsafe SIMD_POP4[bits]) as usize;
    let perm = unsafe load_unaligned::<u8, 8>((&SIMD_PERM4_16[0]) as *const u8 + bits.wrapping_mul(8));
    let vp = swizzle_or_zero(cur.bitcast::<u8, 8>(), perm).bitcast::<T, 4>();

    assert lt <= 4 && simd_seq(vp).len() == 4 && seq_perm(simd_seq(vp), simd_seq(cur)) && mask_lane_ok(
        cur,
        m,
        vp[0],
        0 < lt,
    ) && mask_lane_ok(cur, m, vp[1], 1 < lt) && mask_lane_ok(cur, m, vp[2], 2 < lt) && mask_lane_ok(
        cur,
        m,
        vp[3],
        3 < lt,
    ) by {
        if bits < 8 {
            if bits < 4 {
                if bits < 2 {
                    if bits == 0 {
                        simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                    } else {
                        simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                    }
                } else if bits == 2 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 1, 0, 2, 3);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                }
            } else if bits < 6 {
                if bits == 4 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 2, 0, 1, 3);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 2, 1, 3);
                }
            } else if bits == 6 {
                simd_part_mask_v4_done(cur, m, vp, lt, 1, 2, 0, 3);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
            }
        } else if bits < 12 {
            if bits < 10 {
                if bits == 8 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 3, 0, 1, 2);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 3, 1, 2);
                }
            } else if bits == 10 {
                simd_part_mask_v4_done(cur, m, vp, lt, 1, 3, 0, 2);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 3, 2);
            }
        } else if bits < 14 {
            if bits == 12 {
                simd_part_mask_v4_done(cur, m, vp, lt, 2, 3, 0, 1);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 2, 3, 1);
            }
        } else if bits == 14 {
            simd_part_mask_v4_done(cur, m, vp, lt, 1, 2, 3, 0);
        } else {
            simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
        }
    };
    return (vp, lt);
}

interface SimdPartMask4<T: SimdElement> {
    const fn part_mask(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize)
        ensures |res| res.1 <= 4
        ensures |res| simd_seq(res.0).len() == 4
        ensures |res| seq_perm(simd_seq(res.0), simd_seq(cur))
        ensures |res| mask_lane_ok(cur, m, res.0[0], 0 < res.1)
        ensures |res| mask_lane_ok(cur, m, res.0[1], 1 < res.1)
        ensures |res| mask_lane_ok(cur, m, res.0[2], 2 < res.1)
        ensures |res| mask_lane_ok(cur, m, res.0[3], 3 < res.1)
        panics if false;
}

// 4-lane `SimdPartMask4` compressor for 32-bit element vectors using 4-bit mask lookup tables.
struct SimdPartMask32 {}

extend<T: SimdElement> SimdPartMask32 as SimdPartMask4<T> {
    @always_inline
    pub const fn part_mask(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize) {
        return simd_part_mask_v4_32(cur, m);
    }
}

// 4-lane `SimdPartMask4` compressor for 16-bit element vectors using 4-bit mask lookup tables.
struct SimdPartMask16 {}

extend<T: SimdInt> SimdPartMask16 as SimdPartMask4<T> {
    @always_inline
    pub const fn part_mask(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize) {
        return simd_part_mask_v4_16(cur, m);
    }
}

@always_inline
const fn simd_part_one_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(cur: Simd<T, 4>, pv_key: Simd<K, 4>, ord: O) (Simd<T, 4>, usize)
    requires pv_key[1] == pv_key[0] && pv_key[2] == pv_key[0] && pv_key[3] == pv_key[0]
    ensures |res| res.1 <= 4
    ensures |res| simd_seq(res.0).len() == 4
    ensures |res| seq_perm(simd_seq(res.0), simd_seq(cur))
    ensures |res| STRICT != 0 ==> forall i in 0..res.1 as int {
        key_lt_val(O::to_key_spec(simd_seq(res.0)[i]), pv_key[0])
    }
    ensures |res| STRICT != 0 ==> forall i in res.1 as int..4 {
        !key_lt_val(O::to_key_spec(simd_seq(res.0)[i]), pv_key[0])
    }
    ensures |res| STRICT == 0 ==> forall i in 0..res.1 as int {
        !key_lt_val(pv_key[0], O::to_key_spec(simd_seq(res.0)[i]))
    }
    ensures |res| STRICT == 0 ==> forall i in res.1 as int..4 {
        key_lt_val(pv_key[0], O::to_key_spec(simd_seq(res.0)[i]))
    }
    panics if false
{
    let ck = ord.v_to_key(cur);
    let m = if STRICT != 0 {
        ck.less_than(pv_key)
    } else {
        ck.less_equal(pv_key)
    };
    let (vp, lt) = M::part_mask(cur, m);
    simd_v4_part_range::<T, K, O, STRICT>(vp, lt, pv_key[0]);
    return (vp, lt);
}

spec fn part_left<T: Ord>(x: T, piv: T, strict: usize) bool {
    return if strict != 0 {
        T::less(&x, &piv)
    } else {
        !T::less(&piv, &x)
    };
}

spec fn part_bag<T>(s: Seq<T>, lo: int, wl: int, rl: int, rr: int, wr: int, hi: int, buf: Seq<T>) Seq<T>
    requires 0 <= lo && lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= s.len()
{
    return s.subrange(lo, wl).concat(s.subrange(rl, rr)).concat(buf).concat(s.subrange(wr, hi));
}

lemma simd_v4_key_to_part_left<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>, const STRICT: usize>(
    vp: Simd<T, 4>,
    lt: usize,
    piv: T,
    pk0: K,
    ord: O,
)
    requires lt <= 4 && pk0 == O::to_key_spec(piv)
    requires STRICT != 0 ==> forall i in 0..lt as int { key_lt_val(O::to_key_spec(simd_seq(vp)[i]), pk0) }
    requires STRICT != 0 ==> forall i in lt as int..4 { !key_lt_val(O::to_key_spec(simd_seq(vp)[i]), pk0) }
    requires STRICT == 0 ==> forall i in 0..lt as int { !key_lt_val(pk0, O::to_key_spec(simd_seq(vp)[i])) }
    requires STRICT == 0 ==> forall i in lt as int..4 { key_lt_val(pk0, O::to_key_spec(simd_seq(vp)[i])) }
    ensures forall i in 0..lt as int { part_left(simd_seq(vp)[i], piv, STRICT) }
    ensures forall i in lt as int..4 { !part_left(simd_seq(vp)[i], piv, STRICT) }
{
    simd_seq_props(vp);
    let svp = simd_seq(vp);
    let mut i: int = 0;
    while i < 4
        invariant 0 <= i && i <= 4
        invariant forall q in 0..i { q < lt as int ==> part_left(svp[q], piv, STRICT) }
        invariant forall q in 0..i { q >= lt as int ==> !part_left(svp[q], piv, STRICT) }
        decreases 4 - i
    {
        let xi = svp[i];
        let ki = O::to_key_spec(xi);
        ord.key_lt(xi, piv, ki, pk0);
        ord.key_lt(piv, xi, pk0, ki);
        i += 1;
    }
}

lemma seq_count_subrange_split<T>(s: Seq<T>, a: int, b: int, c: int, x: T)
    requires 0 <= a && a <= b && b <= c && c <= s.len()
    ensures seq_count(s.subrange(a, c), x) == seq_count(s.subrange(a, b), x) + seq_count(s.subrange(b, c), x)
{
    let ab = s.subrange(a, b);
    let bc = s.subrange(b, c);
    let ac = s.subrange(a, c);
    assert ac == ab.concat(bc) by {};
    seq_count_eq(ac, ab.concat(bc), x);
    seq_count_concat(ab, bc, x);
}

lemma seq_count_part_bag<T>(s: Seq<T>, lo: int, wl: int, rl: int, rr: int, wr: int, hi: int, buf: Seq<T>, x: T)
    requires 0 <= lo && lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= s.len()
    ensures seq_count(part_bag(s, lo, wl, rl, rr, wr, hi, buf), x) == seq_count(s.subrange(lo, wl), x) + seq_count(
        s.subrange(rl, rr),
        x,
    ) + seq_count(buf, x) + seq_count(s.subrange(wr, hi), x)
{
    let a = s.subrange(lo, wl);
    let b = s.subrange(rl, rr);
    let d = s.subrange(wr, hi);
    seq_count_concat(a.concat(b).concat(buf), d, x);
    seq_count_concat(a.concat(b), buf, x);
    seq_count_concat(a, b, x);
}

lemma part_bag_len<T>(s: Seq<T>, lo: int, wl: int, rl: int, rr: int, wr: int, hi: int, buf: Seq<T>)
    requires 0 <= lo && lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= s.len()
    ensures part_bag(s, lo, wl, rl, rr, wr, hi, buf).len() == wl - lo + (rr - rl) + buf.len() + (hi - wr)
{}

lemma simd_seq4_eq_subrange<T: SimdElement>(s: Seq<T>, off: int, r: Simd<T, 4>)
    requires 0 <= off && off + 4 <= s.len()
    requires s[off] == r[0] && s[off + 1] == r[1] && s[off + 2] == r[2] && s[off + 3] == r[3]
    ensures simd_seq(r) == s.subrange(off, off + 4)
{
    simd_seq_props(r);
    let q = Seq::<T>::empty().push(r[0]).push(r[1]).push(r[2]).push(r[3]);
    assert simd_seq(r) == q by {};
    assert s.subrange(off, off + 4) == q by {};
}

lemma seq_perm_from_eq_outside_sub<T>(s1: Seq<T>, s0: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires seq_eq_outside(s1, s0, lo, hi)
    requires seq_perm(s1.subrange(lo, hi), s0.subrange(lo, hi))
    ensures seq_perm(s1, s0)
{
    assert s1.take(lo) == s0.take(lo) by {};
    assert s1.skip(hi) == s0.skip(hi) by {};
    assert s1 == s1.take(lo).concat(s1.subrange(lo, hi)).concat(s1.skip(hi)) by {};
    assert s0 == s0.take(lo).concat(s0.subrange(lo, hi)).concat(s0.skip(hi)) by {};
    seq_perm_refl(s0.take(lo));
    seq_perm_refl(s0.skip(hi));
    seq_perm_concat(s1.take(lo), s1.subrange(lo, hi), s0.take(lo), s0.subrange(lo, hi));
    seq_perm_concat(
        s1.take(lo).concat(s1.subrange(lo, hi)),
        s1.skip(hi),
        s0.take(lo).concat(s0.subrange(lo, hi)),
        s0.skip(hi),
    );
}

lemma seq_eq_at<T>(a: Seq<T>, b: Seq<T>, i: int)
    requires a == b && 0 <= i && i < a.len()
    ensures a[i] == b[i]
{}

lemma part_left_extend_left<T: Ord, const STRICT: usize>(
    sb: Seq<T>,
    sn: Seq<T>,
    vp_s: Seq<T>,
    lo: int,
    wl: int,
    lt: int,
    piv: T,
)
    requires 0 <= lo && lo <= wl && 0 <= lt && wl + lt <= sn.len() && sb.len() == sn.len() && lt <= vp_s.len()
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wl, wl + lt) == vp_s.take(lt)
    requires forall a in lo..wl { part_left(sb[a], piv, STRICT) }
    requires forall i in 0..lt { part_left(vp_s[i], piv, STRICT) }
    ensures forall a in lo..wl + lt { part_left(sn[a], piv, STRICT) }
{
    let mut k: int = lo;
    while k < wl + lt
        invariant lo <= k && k <= wl + lt
        invariant forall a in lo..k { part_left(sn[a], piv, STRICT) }
        decreases wl + lt - k
    {
        if k < wl {
            seq_eq_at(sn.subrange(lo, wl), sb.subrange(lo, wl), k - lo);
        } else {
            seq_eq_at(sn.subrange(wl, wl + lt), vp_s.take(lt), k - wl);
        }
        k += 1;
    }
}

lemma part_left_extend_right<T: Ord, const STRICT: usize>(
    sb: Seq<T>,
    sn: Seq<T>,
    vp_s: Seq<T>,
    wr: int,
    hi: int,
    lt: int,
    piv: T,
)
    requires 0 <= lt && lt <= vp_s.len() && vp_s.len() - lt <= wr && wr <= hi && hi <= sn.len() && sb.len() == sn.len()
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires sn.subrange(wr - (vp_s.len() - lt), wr) == vp_s.skip(lt)
    requires forall b in wr..hi { !part_left(sb[b], piv, STRICT) }
    requires forall i in lt..vp_s.len() as int { !part_left(vp_s[i], piv, STRICT) }
    ensures forall b in wr - (vp_s.len() - lt)..hi { !part_left(sn[b], piv, STRICT) }
{
    let wr2 = wr - (vp_s.len() - lt);
    let mut k: int = wr2;
    while k < hi
        invariant wr2 <= k && k <= hi
        invariant forall b in wr2..k { !part_left(sn[b], piv, STRICT) }
        decreases hi - k
    {
        if k < wr {
            seq_eq_at(sn.subrange(wr2, wr), vp_s.skip(lt), k - wr2);
        } else {
            seq_eq_at(sn.subrange(wr, hi), sb.subrange(wr, hi), k - wr);
        }
        k += 1;
    }
}

lemma part_left_extend_same<T: Ord, const STRICT: usize>(sn: Seq<T>, vp_s: Seq<T>, lo: int, wl: int, lt: int, piv: T)
    requires 0 <= lo && lo <= wl && 0 <= lt && wl + lt <= sn.len() && lt <= vp_s.len()
    requires sn.subrange(wl, wl + lt) == vp_s.take(lt)
    requires forall a in lo..wl { part_left(sn[a], piv, STRICT) }
    requires forall i in 0..lt { part_left(vp_s[i], piv, STRICT) }
    ensures forall a in lo..wl + lt { part_left(sn[a], piv, STRICT) }
{
    part_left_extend_left::<T, STRICT>(sn, sn, vp_s, lo, wl, lt, piv);
}

lemma part_left_extend_right_same<T: Ord, const STRICT: usize>(
    sn: Seq<T>,
    vp_s: Seq<T>,
    wr: int,
    hi: int,
    lt: int,
    piv: T,
)
    requires 0 <= lt && lt <= vp_s.len() && vp_s.len() - lt <= wr && wr <= hi && hi <= sn.len()
    requires sn.subrange(wr - (vp_s.len() - lt), wr) == vp_s.skip(lt)
    requires forall b in wr..hi { !part_left(sn[b], piv, STRICT) }
    requires forall i in lt..vp_s.len() as int { !part_left(vp_s[i], piv, STRICT) }
    ensures forall b in wr - (vp_s.len() - lt)..hi { !part_left(sn[b], piv, STRICT) }
{
    part_left_extend_right::<T, STRICT>(sn, sn, vp_s, wr, hi, lt, piv);
}

lemma part_left_unpack<T: Ord, const STRICT: usize>(sn: Seq<T>, lo: int, mid: int, hi: int, piv: T)
    requires 0 <= lo && lo <= mid && mid <= hi && hi <= sn.len()
    requires forall a in lo..mid { part_left(sn[a], piv, STRICT) }
    requires forall b in mid..hi { !part_left(sn[b], piv, STRICT) }
    ensures STRICT != 0 ==> forall a in lo..mid { T::less(&sn[a], &piv) }
    ensures STRICT != 0 ==> forall b in mid..hi { !T::less(&sn[b], &piv) }
    ensures STRICT == 0 ==> forall a in lo..mid { !T::less(&piv, &sn[a]) }
    ensures STRICT == 0 ==> forall b in mid..hi { T::less(&piv, &sn[b]) }
{}

lemma seq_subrange_eq_outside<T>(a: Seq<T>, b: Seq<T>, wl: int, wr: int, p: int, q: int)
    requires a.len() == b.len() && 0 <= wl && wl <= wr && wr <= a.len()
    requires 0 <= p && p <= q && q <= a.len() && (q <= wl || wr <= p)
    requires seq_eq_outside(a, b, wl, wr)
    ensures a.subrange(p, q) == b.subrange(p, q)
{}

lemma seq_subrange_eq_mid<T>(a: Seq<T>, b: Seq<T>, m0: int, m1: int, p: int, q: int)
    requires a.len() == b.len() && 0 <= m0 && m0 <= p && p <= q && q <= m1 && m1 <= a.len()
    requires forall k in m0..m1 { a[k] == b[k] }
    ensures a.subrange(p, q) == b.subrange(p, q)
{}

lemma seq_subrange_take_eq<T>(s: Seq<T>, v: Seq<T>, start: int, k: int)
    requires 0 <= start && start + 4 <= s.len() && v.len() == 4 && 0 <= k && k <= 4
    requires s.subrange(start, start + 4) == v
    ensures s.subrange(start, start + k) == v.take(k)
{}

lemma seq_subrange_skip_eq<T>(s: Seq<T>, v: Seq<T>, end: int, k: int)
    requires 0 <= end - 4 && end <= s.len() && v.len() == 4 && 0 <= k && k <= 4
    requires s.subrange(end - 4, end) == v
    ensures s.subrange(end - (4 - k), end) == v.skip(k)
{}

lemma seq_concat4_subrange<T>(s: Seq<T>, off: int, a: Seq<T>, b: Seq<T>, c: Seq<T>, d: Seq<T>)
    requires 0 <= off && off + 16 <= s.len()
    requires a == s.subrange(off, off + 4)
    requires b == s.subrange(off + 4, off + 8)
    requires c == s.subrange(off + 8, off + 12)
    requires d == s.subrange(off + 12, off + 16)
    ensures a.concat(b).concat(c).concat(d) == s.subrange(off, off + 16)
{
    assert a.concat(b) == s.subrange(off, off + 8) by {};
    assert a.concat(b).concat(c) == s.subrange(off, off + 12) by {};
}

lemma seq_concat8_chunk<T>(
    a0: Seq<T>,
    a1: Seq<T>,
    a2: Seq<T>,
    a3: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    b2: Seq<T>,
    b3: Seq<T>,
    buf: Seq<T>,
    i: int,
)
    requires a0.len() == 4 && a1.len() == 4 && a2.len() == 4 && a3.len() == 4
    requires b0.len() == 4 && b1.len() == 4 && b2.len() == 4 && b3.len() == 4
    requires buf == a0.concat(a1).concat(a2).concat(a3).concat(b0.concat(b1).concat(b2).concat(b3))
    requires 0 <= i && i <= 7
    ensures i == 0 ==> a0 == buf.skip(0).take(4)
    ensures i == 1 ==> a1 == buf.skip(4).take(4)
    ensures i == 2 ==> a2 == buf.skip(8).take(4)
    ensures i == 3 ==> a3 == buf.skip(12).take(4)
    ensures i == 4 ==> b0 == buf.skip(16).take(4)
    ensures i == 5 ==> b1 == buf.skip(20).take(4)
    ensures i == 6 ==> b2 == buf.skip(24).take(4)
    ensures i == 7 ==> b3 == buf.skip(28)
{
    let a01 = a0.concat(a1);
    let a012 = a01.concat(a2);
    let bl = a012.concat(a3);
    let b01 = b0.concat(b1);
    let b012 = b01.concat(b2);
    let br = b012.concat(b3);
    assert buf == bl.concat(br) && bl.len() == 16 && br.len() == 16 by {};
    if i == 0 {
        assert buf.skip(0).take(4) == a0 by {};
    } else if i == 1 {
        assert buf.skip(4).take(4) == a1 by {};
    } else if i == 2 {
        assert buf.skip(8).take(4) == a2 by {};
    } else if i == 3 {
        assert buf.skip(12).take(4) == a3 by {};
    } else if i == 4 {
        assert buf.skip(16).take(4) == b0 by {};
    } else if i == 5 {
        assert buf.skip(20).take(4) == b1 by {};
    } else if i == 6 {
        assert buf.skip(24).take(4) == b2 by {};
    } else {
        assert buf.skip(28) == b3 by {};
    }
}

lemma buf8_chunk_eq<T: SimdElement>(bufs: [Simd<T, 4>; 7], r3: Simd<T, 4>, buf: Seq<T>, i: usize)
    requires buf == simd_seq(bufs[0]).concat(simd_seq(bufs[1])).concat(simd_seq(bufs[2])).concat(simd_seq(bufs[3])).concat(
        simd_seq(bufs[4]).concat(simd_seq(bufs[5])).concat(simd_seq(bufs[6])).concat(simd_seq(r3)),
    )
    requires i <= 7
    ensures i < 7 ==> simd_seq(bufs[i]) == buf.skip(4 * i as int).take(4)
    ensures i == 7 ==> simd_seq(r3) == buf.skip(28)
{
    simd_seq_props(bufs[0]);
    simd_seq_props(bufs[1]);
    simd_seq_props(bufs[2]);
    simd_seq_props(bufs[3]);
    simd_seq_props(bufs[4]);
    simd_seq_props(bufs[5]);
    simd_seq_props(bufs[6]);
    simd_seq_props(r3);
    seq_concat8_chunk(
        simd_seq(bufs[0]),
        simd_seq(bufs[1]),
        simd_seq(bufs[2]),
        simd_seq(bufs[3]),
        simd_seq(bufs[4]),
        simd_seq(bufs[5]),
        simd_seq(bufs[6]),
        simd_seq(r3),
        buf,
        i as int,
    );
}

lemma seq_count_vp4<T>(v: Seq<T>, c: Seq<T>, lt: int, x: T)
    requires v.len() == 4 && 0 <= lt && lt <= 4 && seq_perm(v, c)
    ensures seq_count(v.take(lt), x) + seq_count(v.skip(lt), x) == seq_count(c, x)
{
    seq_count_subrange_split(v, 0, lt, 4, x);
    seq_count_eq(v.subrange(0, 4), v, x);
    seq_count_eq(v.subrange(0, lt), v.take(lt), x);
    seq_count_eq(v.subrange(lt, 4), v.skip(lt), x);
    seq_perm_count(v, c, x);
}

lemma part_bag_empty_mid_perm<T>(
    s: Seq<T>,
    target: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl == rr && rr <= wr && wr <= hi && hi <= s.len()
    requires seq_perm(part_bag(s, lo, wl, rl, rr, wr, hi, buf), target)
    ensures seq_perm(part_bag(s, lo, wl, wl, wl, wr, hi, buf), target)
{
    assert s.subrange(wl, wl) == s.subrange(rl, rr) by {};
    assert part_bag(s, lo, wl, wl, wl, wr, hi, buf) == part_bag(s, lo, wl, rl, rr, wr, hi, buf) by {};
    seq_eq_sorted_perm_only(target, part_bag(s, lo, wl, wl, wl, wr, hi, buf), part_bag(s, lo, wl, rl, rr, wr, hi, buf));
    seq_perm_sym(target, part_bag(s, lo, wl, wl, wl, wr, hi, buf));
}

lemma part_bag_buf_skip_perm<T>(s: Seq<T>, target: Seq<T>, lo: int, wl: int, wr: int, hi: int, buf: Seq<T>, i: int)
    requires 0 <= lo && lo <= wl && wl <= wr && wr <= hi && hi <= s.len()
    requires 0 <= i && 4 * (i + 1) <= buf.len()
    requires seq_perm(part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * i).skip(4)), target)
    ensures seq_perm(part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * (i + 1))), target)
{
    assert buf.skip(4 * (i + 1)) == buf.skip(4 * i).skip(4) by {};

    assert part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * (i + 1))) == part_bag(
        s,
        lo,
        wl,
        wl,
        wl,
        wr,
        hi,
        buf.skip(4 * i).skip(4),
    ) by {};
    seq_eq_sorted_perm_only(
        target,
        part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * (i + 1))),
        part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * i).skip(4)),
    );
    seq_perm_sym(target, part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * (i + 1))));
}

lemma seq_update2_props<T>(sb: Seq<T>, sn: Seq<T>, wl: int, wr: int, xv: T)
    requires 0 <= wl && wl + 2 <= wr && wr <= sb.len()
    requires sn == sb.update(wl, xv).update(wr - 1, xv)
    ensures sn.len() == sb.len()
    ensures seq_eq_outside(sn, sb, wl, wr)
    ensures forall k in wl + 1..wr - 1 { sn[k] == sb[k] }
    ensures sn[wl] == xv && sn[wr - 1] == xv
    ensures sn.subrange(wl, wl + 1) == Seq::<T>::empty().push(xv)
    ensures sn.subrange(wr - 1, wr) == Seq::<T>::empty().push(xv)
{
    assert sn.subrange(wl, wl + 1) == Seq::<T>::empty().push(xv) by {};
    assert sn.subrange(wr - 1, wr) == Seq::<T>::empty().push(xv) by {};
}

lemma part_bag_init<T>(s: Seq<T>, lo: int, hi: int, k: int, buf: Seq<T>)
    requires 0 <= lo && 0 <= k && lo + 2 * k <= hi && hi <= s.len()
    requires buf == s.subrange(lo, lo + k).concat(s.subrange(hi - k, hi))
    ensures seq_perm(part_bag(s, lo, lo, lo + k, hi - k, hi, hi, buf), s.subrange(lo, hi))
{
    let bag = part_bag(s, lo, lo, lo + k, hi - k, hi, hi, buf);
    let full = s.subrange(lo, hi);
    part_bag_len(s, lo, lo, lo + k, hi - k, hi, hi, buf);
    let n = bag.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(bag, bag[q]) == seq_count(full, bag[q]) && seq_count(bag, full[q]) == seq_count(full, full[q])
        }
        decreases n - i
    {
        let x = bag[i];
        seq_count_part_bag(s, lo, lo, lo + k, hi - k, hi, hi, buf, x);
        seq_count_eq(buf, s.subrange(lo, lo + k).concat(s.subrange(hi - k, hi)), x);
        seq_count_concat(s.subrange(lo, lo + k), s.subrange(hi - k, hi), x);
        seq_count_subrange_split(s, lo, lo + k, hi, x);
        seq_count_subrange_split(s, lo + k, hi - k, hi, x);
        let y = full[i];
        seq_count_part_bag(s, lo, lo, lo + k, hi - k, hi, hi, buf, y);
        seq_count_eq(buf, s.subrange(lo, lo + k).concat(s.subrange(hi - k, hi)), y);
        seq_count_concat(s.subrange(lo, lo + k), s.subrange(hi - k, hi), y);
        seq_count_subrange_split(s, lo, lo + k, hi, y);
        seq_count_subrange_split(s, lo + k, hi - k, hi, y);
        i += 1;
    }
    seq_perm_intro(bag, full);
}

@always_inline
const fn simd_load_v4_at<T: SimdElement + Copy>(v: []mut T, off: usize) Simd<T, 4>
    requires off <= v.len() && 4 <= v.len() - off
    ensures |r| simd_seq(r).len() == 4
    ensures |r| simd_seq(r) == v.view().subrange(off as int, off as int + 4)
    panics if false
{
    let r = unsafe load_unaligned::<T, 4>(v.ptr + off);
    simd_seq4_eq_subrange(v.view(), off as int, r);
    return r;
}

@always_inline
const fn simd_double_store_1<T: Copy>(v: []mut T, wl: usize, wr: usize, x: T)
    requires wl <= wr && wr <= v.len() && wr - wl >= 2
    ensures v.view().len() == old(v.view()).len()
    ensures v.view() == old(v.view()).update(wl as int, x).update(wr as int - 1, x)
    panics if false
{
    unsafe v.ptr[wl] = x;
    unsafe v.ptr[wr - 1] = x;
}

@always_inline
const fn simd_double_store_v4<T: SimdElement + Copy>(v: []mut T, wl: usize, wr: usize, vp: Simd<T, 4>)
    requires wl <= wr && wr <= v.len() && wr - wl >= 8
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), wl as int, wr as int)
    ensures forall k in wl as int + 4..wr as int - 4 { v.view()[k] == old(v.view())[k] }
    ensures v.view().subrange(wl as int, wl as int + 4) == simd_seq(vp)
    ensures v.view().subrange(wr as int - 4, wr as int) == simd_seq(vp)
    panics if false
{
    ghost let s0 = v.view();
    simd_store_v4_at(v, wl, vp);
    ghost let s1 = v.view();
    simd_seq4_eq_subrange(s1, wl as int, vp);
    simd_store_v4_at(v, wr - 4, vp);
    simd_seq4_eq_subrange(v.view(), wr as int - 4, vp);
    seq_subrange_eq_outside(v.view(), s1, wr as int - 4, wr as int, wl as int, wl as int + 4);
    seq_eq_outside_widen(s1, s0, wl as int, wl as int + 4, wl as int, wr as int);
    seq_eq_outside_widen(v.view(), s1, wr as int - 4, wr as int, wl as int, wr as int);
    seq_eq_outside_trans(v.view(), s1, s0, wl as int, wr as int);
}

@always_inline
const fn simd_store4_left_v4<T: SimdElement + Copy>(
    v: []mut T,
    wl: usize,
    vp0: Simd<T, 4>,
    lt0: usize,
    vp1: Simd<T, 4>,
    lt1: usize,
    vp2: Simd<T, 4>,
    lt2: usize,
    vp3: Simd<T, 4>,
    lt3: usize,
) usize
    requires wl <= v.len() && 16 <= v.len() - wl
    requires lt0 <= 4 && lt1 <= 4 && lt2 <= 4 && lt3 <= 4
    ensures |wl4| wl4 == wl + lt0 + lt1 + lt2 + lt3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), wl as int, wl as int + 16)
    ensures v.view().subrange(wl as int, wl as int + lt0 as int) == simd_seq(vp0).take(lt0 as int)
    ensures v.view().subrange(wl as int + lt0 as int, wl as int + (lt0 + lt1) as int) == simd_seq(vp1).take(lt1 as int)
    ensures v.view().subrange(wl as int + (lt0 + lt1) as int, wl as int + (lt0 + lt1 + lt2) as int) == simd_seq(vp2).take(
        lt2 as int,
    )
    ensures v.view().subrange(wl as int + (lt0 + lt1 + lt2) as int, wl as int + (lt0 + lt1 + lt2 + lt3) as int) == simd_seq(
        vp3,
    ).take(lt3 as int)
    panics if false
{
    ghost let s0 = v.view();
    let wl1 = wl + lt0;
    let wl2 = wl1 + lt1;
    let wl3 = wl2 + lt2;
    let wl4 = wl3 + lt3;

    simd_store_v4_at(v, wl, vp0);
    ghost let s1 = v.view();
    simd_seq4_eq_subrange(s1, wl as int, vp0);
    seq_subrange_take_eq(s1, simd_seq(vp0), wl as int, lt0 as int);
    seq_eq_outside_widen(s1, s0, wl as int, wl as int + 4, wl as int, wl as int + 16);

    simd_store_v4_at(v, wl1, vp1);
    ghost let s2 = v.view();
    simd_seq4_eq_subrange(s2, wl1 as int, vp1);
    seq_subrange_take_eq(s2, simd_seq(vp1), wl1 as int, lt1 as int);
    seq_subrange_eq_outside(s2, s1, wl1 as int, wl1 as int + 4, wl as int, wl1 as int);
    seq_eq_outside_widen(s2, s1, wl1 as int, wl1 as int + 4, wl as int, wl as int + 16);
    seq_eq_outside_trans(s2, s1, s0, wl as int, wl as int + 16);

    simd_store_v4_at(v, wl2, vp2);
    ghost let s3 = v.view();
    simd_seq4_eq_subrange(s3, wl2 as int, vp2);
    seq_subrange_take_eq(s3, simd_seq(vp2), wl2 as int, lt2 as int);
    seq_subrange_eq_outside(s3, s2, wl2 as int, wl2 as int + 4, wl as int, wl1 as int);
    seq_subrange_eq_outside(s3, s2, wl2 as int, wl2 as int + 4, wl1 as int, wl2 as int);
    seq_eq_outside_widen(s3, s2, wl2 as int, wl2 as int + 4, wl as int, wl as int + 16);
    seq_eq_outside_trans(s3, s2, s0, wl as int, wl as int + 16);

    simd_store_v4_at(v, wl3, vp3);
    ghost let s4 = v.view();
    simd_seq4_eq_subrange(s4, wl3 as int, vp3);
    seq_subrange_take_eq(s4, simd_seq(vp3), wl3 as int, lt3 as int);
    seq_subrange_eq_outside(s4, s3, wl3 as int, wl3 as int + 4, wl as int, wl1 as int);
    seq_subrange_eq_outside(s4, s3, wl3 as int, wl3 as int + 4, wl1 as int, wl2 as int);
    seq_subrange_eq_outside(s4, s3, wl3 as int, wl3 as int + 4, wl2 as int, wl3 as int);
    seq_eq_outside_widen(s4, s3, wl3 as int, wl3 as int + 4, wl as int, wl as int + 16);
    seq_eq_outside_trans(s4, s3, s0, wl as int, wl as int + 16);
    return wl4;
}

@always_inline
const fn simd_store4_right_v4<T: SimdElement + Copy>(
    v: []mut T,
    wr: usize,
    vp0: Simd<T, 4>,
    lt0: usize,
    vp1: Simd<T, 4>,
    lt1: usize,
    vp2: Simd<T, 4>,
    lt2: usize,
    vp3: Simd<T, 4>,
    lt3: usize,
) usize
    requires 16 <= wr && wr <= v.len()
    requires lt0 <= 4 && lt1 <= 4 && lt2 <= 4 && lt3 <= 4
    ensures |wr4| wr4 == wr - (16 - (lt0 + lt1 + lt2 + lt3))
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), wr as int - 16, wr as int)
    ensures v.view().subrange(wr as int - (4 - lt0 as int), wr as int) == simd_seq(vp0).skip(lt0 as int)
    ensures v.view().subrange(wr as int - (8 - (lt0 + lt1) as int), wr as int - (4 - lt0 as int)) == simd_seq(vp1).skip(
        lt1 as int,
    )
    ensures v.view().subrange(wr as int - (12 - (lt0 + lt1 + lt2) as int), wr as int - (8 - (lt0 + lt1) as int)) == simd_seq(
        vp2,
    ).skip(lt2 as int)
    ensures v.view().subrange(
        wr as int - (16 - (lt0 + lt1 + lt2 + lt3) as int),
        wr as int - (12 - (lt0 + lt1 + lt2) as int),
    ) == simd_seq(vp3).skip(lt3 as int)
    panics if false
{
    ghost let s0 = v.view();
    let wr1 = wr - (4 - lt0);
    let wr2 = wr1 - (4 - lt1);
    let wr3 = wr2 - (4 - lt2);
    let wr4 = wr3 - (4 - lt3);

    simd_store_v4_at(v, wr - 4, vp0);
    ghost let s1 = v.view();
    simd_seq4_eq_subrange(s1, wr as int - 4, vp0);
    seq_subrange_skip_eq(s1, simd_seq(vp0), wr as int, lt0 as int);
    seq_eq_outside_widen(s1, s0, wr as int - 4, wr as int, wr as int - 16, wr as int);

    simd_store_v4_at(v, wr1 - 4, vp1);
    ghost let s2 = v.view();
    simd_seq4_eq_subrange(s2, wr1 as int - 4, vp1);
    seq_subrange_skip_eq(s2, simd_seq(vp1), wr1 as int, lt1 as int);
    seq_subrange_eq_outside(s2, s1, wr1 as int - 4, wr1 as int, wr1 as int, wr as int);
    seq_eq_outside_widen(s2, s1, wr1 as int - 4, wr1 as int, wr as int - 16, wr as int);
    seq_eq_outside_trans(s2, s1, s0, wr as int - 16, wr as int);

    simd_store_v4_at(v, wr2 - 4, vp2);
    ghost let s3 = v.view();
    simd_seq4_eq_subrange(s3, wr2 as int - 4, vp2);
    seq_subrange_skip_eq(s3, simd_seq(vp2), wr2 as int, lt2 as int);
    seq_subrange_eq_outside(s3, s2, wr2 as int - 4, wr2 as int, wr1 as int, wr as int);
    seq_subrange_eq_outside(s3, s2, wr2 as int - 4, wr2 as int, wr2 as int, wr1 as int);
    seq_eq_outside_widen(s3, s2, wr2 as int - 4, wr2 as int, wr as int - 16, wr as int);
    seq_eq_outside_trans(s3, s2, s0, wr as int - 16, wr as int);

    simd_store_v4_at(v, wr3 - 4, vp3);
    ghost let s4 = v.view();
    simd_seq4_eq_subrange(s4, wr3 as int - 4, vp3);
    seq_subrange_skip_eq(s4, simd_seq(vp3), wr3 as int, lt3 as int);
    seq_subrange_eq_outside(s4, s3, wr3 as int - 4, wr3 as int, wr1 as int, wr as int);
    seq_subrange_eq_outside(s4, s3, wr3 as int - 4, wr3 as int, wr2 as int, wr1 as int);
    seq_subrange_eq_outside(s4, s3, wr3 as int - 4, wr3 as int, wr3 as int, wr2 as int);
    seq_eq_outside_widen(s4, s3, wr3 as int - 4, wr3 as int, wr as int - 16, wr as int);
    seq_eq_outside_trans(s4, s3, s0, wr as int - 16, wr as int);
    return wr4;
}

@always_inline
const fn simd_batch4_store_v4<T: SimdElement + Copy>(
    v: []mut T,
    wl: usize,
    wr: usize,
    vp0: Simd<T, 4>,
    lt0: usize,
    vp1: Simd<T, 4>,
    lt1: usize,
    vp2: Simd<T, 4>,
    lt2: usize,
    vp3: Simd<T, 4>,
    lt3: usize,
) (usize, usize)
    requires wl <= wr && wr <= v.len() && wr - wl >= 32
    requires lt0 <= 4 && lt1 <= 4 && lt2 <= 4 && lt3 <= 4
    ensures |res| res.0 == wl + lt0 + lt1 + lt2 + lt3 && res.1 == wr - (16 - (lt0 + lt1 + lt2 + lt3))
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), wl as int, wr as int)
    ensures forall k in wl as int + 16..wr as int - 16 { v.view()[k] == old(v.view())[k] }
    ensures v.view().subrange(wl as int, wl as int + lt0 as int) == simd_seq(vp0).take(lt0 as int)
    ensures v.view().subrange(wl as int + lt0 as int, wl as int + (lt0 + lt1) as int) == simd_seq(vp1).take(lt1 as int)
    ensures v.view().subrange(wl as int + (lt0 + lt1) as int, wl as int + (lt0 + lt1 + lt2) as int) == simd_seq(vp2).take(
        lt2 as int,
    )
    ensures v.view().subrange(wl as int + (lt0 + lt1 + lt2) as int, wl as int + (lt0 + lt1 + lt2 + lt3) as int) == simd_seq(
        vp3,
    ).take(lt3 as int)
    ensures v.view().subrange(wr as int - (4 - lt0 as int), wr as int) == simd_seq(vp0).skip(lt0 as int)
    ensures v.view().subrange(wr as int - (8 - (lt0 + lt1) as int), wr as int - (4 - lt0 as int)) == simd_seq(vp1).skip(
        lt1 as int,
    )
    ensures v.view().subrange(wr as int - (12 - (lt0 + lt1 + lt2) as int), wr as int - (8 - (lt0 + lt1) as int)) == simd_seq(
        vp2,
    ).skip(lt2 as int)
    ensures v.view().subrange(
        wr as int - (16 - (lt0 + lt1 + lt2 + lt3) as int),
        wr as int - (12 - (lt0 + lt1 + lt2) as int),
    ) == simd_seq(vp3).skip(lt3 as int)
    panics if false
{
    ghost let s0 = v.view();
    let wl4 = simd_store4_left_v4(v, wl, vp0, lt0, vp1, lt1, vp2, lt2, vp3, lt3);
    ghost let s4 = v.view();
    let wr4 = simd_store4_right_v4(v, wr, vp0, lt0, vp1, lt1, vp2, lt2, vp3, lt3);
    ghost let s8 = v.view();
    seq_eq_outside_widen(s4, s0, wl as int, wl as int + 16, wl as int, wr as int);
    seq_eq_outside_widen(s8, s4, wr as int - 16, wr as int, wl as int, wr as int);
    seq_eq_outside_trans(s8, s4, s0, wl as int, wr as int);
    seq_subrange_eq_outside(s8, s4, wr as int - 16, wr as int, wl as int, wl as int + lt0 as int);
    seq_subrange_eq_outside(s8, s4, wr as int - 16, wr as int, wl as int + lt0 as int, wl as int + (lt0 + lt1) as int);
    seq_subrange_eq_outside(
        s8,
        s4,
        wr as int - 16,
        wr as int,
        wl as int + (lt0 + lt1) as int,
        wl as int + (lt0 + lt1 + lt2) as int,
    );
    seq_subrange_eq_outside(
        s8,
        s4,
        wr as int - 16,
        wr as int,
        wl as int + (lt0 + lt1 + lt2) as int,
        wl as int + (lt0 + lt1 + lt2 + lt3) as int,
    );
    return (wl4, wr4);
}

lemma seq_count_take_end<T>(sb: Seq<T>, rl: int, rr: int, k: int, take_l: bool, x: T)
    requires 0 <= rl && rl + k <= rr && rr <= sb.len() && k >= 0
    ensures seq_count(sb.subrange(rl, rr), x) == seq_count(
        sb.subrange(
            if take_l {
                rl + k
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - k
            },
        ),
        x,
    ) + seq_count(
        sb.subrange(
            if take_l {
                rl
            } else {
                rr - k
            },
            if take_l {
                rl + k
            } else {
                rr
            },
        ),
        x,
    )
{
    if take_l {
        seq_count_subrange_split(sb, rl, rl + k, rr, x);
    } else {
        seq_count_subrange_split(sb, rl, rr - k, rr, x);
    }
}

lemma part_step_bag_count_one<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    take_l: bool,
    k: int,
    lt: int,
    x: T,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl + k <= rr && rr <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && k >= 0 && 0 <= lt && lt <= k
    requires rl - wl + (wr - rr) >= 2 * k && take_l == rl - wl <= wr - rr
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires sn.subrange(
        if take_l {
            rl + k
        } else {
            rl
        },
        if take_l {
            rr
        } else {
            rr - k
        },
    ) == sb.subrange(
        if take_l {
            rl + k
        } else {
            rl
        },
        if take_l {
            rr
        } else {
            rr - k
        },
    )
    requires seq_perm(
        sn.subrange(wl, wl + lt).concat(sn.subrange(wr - (k - lt), wr)),
        sb.subrange(
            if take_l {
                rl
            } else {
                rr - k
            },
            if take_l {
                rl + k
            } else {
                rr
            },
        ),
    )
    ensures seq_count(
        part_bag(
            sn,
            lo,
            wl + lt,
            if take_l {
                rl + k
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - k
            },
            wr - (k - lt),
            hi,
            buf,
        ),
        x,
    ) == seq_count(part_bag(sb, lo, wl, rl, rr, wr, hi, buf), x)
{
    let mut rl2: int = rl;
    let mut rr2: int = rr - k;
    let mut src_lo: int = rr - k;
    let mut src_hi: int = rr;
    if take_l {
        rl2 = rl + k;
        rr2 = rr;
        src_lo = rl;
        src_hi = rl + k;
    }
    let wl2 = wl + lt;
    let wr2 = wr - (k - lt);
    seq_count_part_bag(sb, lo, wl, rl, rr, wr, hi, buf, x);
    seq_count_part_bag(sn, lo, wl2, rl2, rr2, wr2, hi, buf, x);
    seq_count_subrange_split(sn, lo, wl, wl2, x);
    seq_count_subrange_split(sn, wr2, wr, hi, x);
    seq_count_eq(sn.subrange(lo, wl), sb.subrange(lo, wl), x);
    seq_count_eq(sn.subrange(wr, hi), sb.subrange(wr, hi), x);
    seq_count_eq(sn.subrange(rl2, rr2), sb.subrange(rl2, rr2), x);
    seq_count_concat(sn.subrange(wl, wl2), sn.subrange(wr2, wr), x);
    seq_perm_count(sn.subrange(wl, wl2).concat(sn.subrange(wr2, wr)), sb.subrange(src_lo, src_hi), x);
    seq_count_take_end(sb, rl, rr, k, take_l, x);
}

lemma part_step_bag_perm<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    take_l: bool,
    k: int,
    lt: int,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl + k <= rr && rr <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && k >= 0 && 0 <= lt && lt <= k
    requires rl - wl + (wr - rr) >= 2 * k && take_l == rl - wl <= wr - rr
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires sn.subrange(
        if take_l {
            rl + k
        } else {
            rl
        },
        if take_l {
            rr
        } else {
            rr - k
        },
    ) == sb.subrange(
        if take_l {
            rl + k
        } else {
            rl
        },
        if take_l {
            rr
        } else {
            rr - k
        },
    )
    requires seq_perm(
        sn.subrange(wl, wl + lt).concat(sn.subrange(wr - (k - lt), wr)),
        sb.subrange(
            if take_l {
                rl
            } else {
                rr - k
            },
            if take_l {
                rl + k
            } else {
                rr
            },
        ),
    )
    ensures seq_perm(
        part_bag(
            sn,
            lo,
            wl + lt,
            if take_l {
                rl + k
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - k
            },
            wr - (k - lt),
            hi,
            buf,
        ),
        part_bag(sb, lo, wl, rl, rr, wr, hi, buf),
    )
{
    let mut rl2: int = rl;
    let mut rr2: int = rr - k;
    if take_l {
        rl2 = rl + k;
        rr2 = rr;
    }
    let wl2 = wl + lt;
    let wr2 = wr - (k - lt);
    let bag_old = part_bag(sb, lo, wl, rl, rr, wr, hi, buf);
    let bag_new = part_bag(sn, lo, wl2, rl2, rr2, wr2, hi, buf);
    part_bag_len(sb, lo, wl, rl, rr, wr, hi, buf);
    part_bag_len(sn, lo, wl2, rl2, rr2, wr2, hi, buf);
    let n = bag_new.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(bag_new, bag_new[q]) == seq_count(bag_old, bag_new[q]) && seq_count(bag_new, bag_old[q]) == seq_count(
                bag_old,
                bag_old[q],
            )
        }
        decreases n - i
    {
        part_step_bag_count_one(sb, sn, lo, wl, rl, rr, wr, hi, buf, take_l, k, lt, bag_new[i]);
        part_step_bag_count_one(sb, sn, lo, wl, rl, rr, wr, hi, buf, take_l, k, lt, bag_old[i]);
        i += 1;
    }
    seq_perm_intro(bag_new, bag_old);
}

lemma seq_subrange_concat2<T>(s: Seq<T>, a: int, b: int, c: int)
    requires 0 <= a && a <= b && b <= c && c <= s.len()
    ensures s.subrange(a, b).concat(s.subrange(b, c)) == s.subrange(a, c)
{
    assert s.subrange(a, b).concat(s.subrange(b, c)).len() == c - a by {};
}

lemma seq_subrange_concat4<T>(s: Seq<T>, p0: int, p1: int, p2: int, p3: int, p4: int)
    requires 0 <= p0 && p0 <= p1 && p1 <= p2 && p2 <= p3 && p3 <= p4 && p4 <= s.len()
    ensures s.subrange(p0, p1).concat(s.subrange(p1, p2)).concat(s.subrange(p2, p3).concat(s.subrange(p3, p4))) == s.subrange(
        p0,
        p4,
    )
{
    seq_subrange_concat2(s, p0, p1, p2);
    seq_subrange_concat2(s, p2, p3, p4);
    seq_subrange_concat2(s, p0, p2, p4);
}

lemma seq_count_split4_one<T>(
    a0: Seq<T>,
    b0: Seq<T>,
    a1: Seq<T>,
    b1: Seq<T>,
    a2: Seq<T>,
    b2: Seq<T>,
    a3: Seq<T>,
    b3: Seq<T>,
    x: T,
)
    ensures seq_count(a0.concat(a1).concat(a2.concat(a3)).concat(b3.concat(b2).concat(b1.concat(b0))), x) == seq_count(
        a0.concat(b0).concat(a1.concat(b1)).concat(a2.concat(b2).concat(a3.concat(b3))),
        x,
    )
{
    let l01 = a0.concat(a1);
    let l23 = a2.concat(a3);
    let l = l01.concat(l23);
    let r32 = b3.concat(b2);
    let r10 = b1.concat(b0);
    let r = r32.concat(r10);
    seq_count_concat(l, r, x);
    seq_count_concat(l01, l23, x);
    seq_count_concat(a0, a1, x);
    seq_count_concat(a2, a3, x);
    seq_count_concat(r32, r10, x);
    seq_count_concat(b3, b2, x);
    seq_count_concat(b1, b0, x);
    let p0 = a0.concat(b0);
    let p1 = a1.concat(b1);
    let p2 = a2.concat(b2);
    let p3 = a3.concat(b3);
    let p01 = p0.concat(p1);
    let p23 = p2.concat(p3);
    seq_count_concat(p01, p23, x);
    seq_count_concat(p0, p1, x);
    seq_count_concat(p2, p3, x);
    seq_count_concat(a0, b0, x);
    seq_count_concat(a1, b1, x);
    seq_count_concat(a2, b2, x);
    seq_count_concat(a3, b3, x);
}

lemma seq_perm_split4<T>(a0: Seq<T>, b0: Seq<T>, a1: Seq<T>, b1: Seq<T>, a2: Seq<T>, b2: Seq<T>, a3: Seq<T>, b3: Seq<T>)
    ensures seq_perm(
        a0.concat(a1).concat(a2.concat(a3)).concat(b3.concat(b2).concat(b1.concat(b0))),
        a0.concat(b0).concat(a1.concat(b1)).concat(a2.concat(b2).concat(a3.concat(b3))),
    )
{
    let lhs = a0.concat(a1).concat(a2.concat(a3)).concat(b3.concat(b2).concat(b1.concat(b0)));
    let rhs = a0.concat(b0).concat(a1.concat(b1)).concat(a2.concat(b2).concat(a3.concat(b3)));
    let n = lhs.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(lhs, lhs[q]) == seq_count(rhs, lhs[q]) && seq_count(lhs, rhs[q]) == seq_count(rhs, rhs[q])
        }
        decreases n - i
    {
        seq_count_split4_one(a0, b0, a1, b1, a2, b2, a3, b3, lhs[i]);
        seq_count_split4_one(a0, b0, a1, b1, a2, b2, a3, b3, rhs[i]);
        i += 1;
    }
    seq_perm_intro(lhs, rhs);
}

lemma part_step4_ok<T: SimdElement + Ord, const STRICT: usize>(
    sb: Seq<T>,
    sn: Seq<T>,
    s0: Seq<T>,
    bag0: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    take_l: bool,
    cur: Simd<T, 4>,
    vp: Simd<T, 4>,
    lt: int,
    piv: T,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl + 4 <= rr && rr <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && sb.len() == s0.len() && 0 <= lt && lt <= 4
    requires rl - wl + (wr - rr) >= 8 && take_l == rl - wl <= wr - rr
    requires seq_eq_outside(sb, s0, lo, hi) && seq_eq_outside(sn, sb, wl, wr)
    requires forall k in wl + 4..wr - 4 { sn[k] == sb[k] }
    requires take_l ==> simd_seq(cur) == sb.subrange(rl, rl + 4)
    requires !take_l ==> simd_seq(cur) == sb.subrange(rr - 4, rr)
    requires sn.subrange(wl, wl + 4) == simd_seq(vp)
    requires sn.subrange(wr - 4, wr) == simd_seq(vp)
    requires seq_perm(simd_seq(vp), simd_seq(cur))
    requires seq_perm(part_bag(sb, lo, wl, rl, rr, wr, hi, buf), bag0)
    requires forall a in lo..wl { part_left(sb[a], piv, STRICT) }
    requires forall b in wr..hi { !part_left(sb[b], piv, STRICT) }
    requires forall i in 0..lt { part_left(simd_seq(vp)[i], piv, STRICT) }
    requires forall i in lt..4 { !part_left(simd_seq(vp)[i], piv, STRICT) }
    ensures seq_eq_outside(sn, s0, lo, hi)
    ensures seq_perm(
        part_bag(
            sn,
            lo,
            wl + lt,
            if take_l {
                rl + 4
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - 4
            },
            wr - (4 - lt),
            hi,
            buf,
        ),
        bag0,
    )
    ensures forall a in lo..wl + lt { part_left(sn[a], piv, STRICT) }
    ensures forall b in wr - (4 - lt)..hi { !part_left(sn[b], piv, STRICT) }
{
    simd_seq_props(cur);
    simd_seq_props(vp);
    let rl2 = if take_l {
        rl + 4
    } else {
        rl
    };
    let rr2 = if take_l {
        rr
    } else {
        rr - 4
    };
    let wl2 = wl + lt;
    let wr2 = wr - (4 - lt);
    seq_eq_outside_widen(sn, sb, wl, wr, lo, hi);
    seq_eq_outside_trans(sn, sb, s0, lo, hi);
    seq_subrange_eq_outside(sn, sb, wl, wr, lo, wl);
    seq_subrange_eq_outside(sn, sb, wl, wr, wr, hi);
    seq_subrange_eq_mid(sn, sb, wl + 4, wr - 4, rl2, rr2);
    seq_subrange_take_eq(sn, simd_seq(vp), wl, lt);
    seq_subrange_skip_eq(sn, simd_seq(vp), wr, lt);
    assert simd_seq(vp).take(lt).concat(simd_seq(vp).skip(lt)) == simd_seq(vp) by {};
    assert sn.subrange(wl, wl2).concat(sn.subrange(wr2, wr)) == simd_seq(vp) by {};
    part_step_bag_perm(sb, sn, lo, wl, rl, rr, wr, hi, buf, take_l, 4, lt);
    perm_trans_cf(part_bag(sn, lo, wl2, rl2, rr2, wr2, hi, buf), part_bag(sb, lo, wl, rl, rr, wr, hi, buf), bag0);
    part_left_extend_left::<T, STRICT>(sb, sn, simd_seq(vp), lo, wl, lt, piv);
    part_left_extend_right::<T, STRICT>(sb, sn, simd_seq(vp), wr, hi, lt, piv);
}

lemma part_step16_chunk_perm<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    wl: int,
    wr: int,
    src_lo: int,
    c0: Seq<T>,
    c1: Seq<T>,
    c2: Seq<T>,
    c3: Seq<T>,
    v0: Seq<T>,
    lt0: int,
    v1: Seq<T>,
    lt1: int,
    v2: Seq<T>,
    lt2: int,
    v3: Seq<T>,
    lt3: int,
)
    requires 0 <= wl && wl + 16 <= wr && wr <= sn.len() && 0 <= src_lo && src_lo + 16 <= sb.len()
    requires 0 <= lt0 && lt0 <= 4 && 0 <= lt1 && lt1 <= 4 && 0 <= lt2 && lt2 <= 4 && 0 <= lt3 && lt3 <= 4
    requires v0.len() == 4 && v1.len() == 4 && v2.len() == 4 && v3.len() == 4
    requires c0 == sb.subrange(src_lo, src_lo + 4)
    requires c1 == sb.subrange(src_lo + 4, src_lo + 8)
    requires c2 == sb.subrange(src_lo + 8, src_lo + 12)
    requires c3 == sb.subrange(src_lo + 12, src_lo + 16)
    requires sn.subrange(wl, wl + lt0) == v0.take(lt0)
    requires sn.subrange(wl + lt0, wl + lt0 + lt1) == v1.take(lt1)
    requires sn.subrange(wl + lt0 + lt1, wl + lt0 + lt1 + lt2) == v2.take(lt2)
    requires sn.subrange(wl + lt0 + lt1 + lt2, wl + lt0 + lt1 + lt2 + lt3) == v3.take(lt3)
    requires sn.subrange(wr - (4 - lt0), wr) == v0.skip(lt0)
    requires sn.subrange(wr - (8 - lt0 - lt1), wr - (4 - lt0)) == v1.skip(lt1)
    requires sn.subrange(wr - (12 - lt0 - lt1 - lt2), wr - (8 - lt0 - lt1)) == v2.skip(lt2)
    requires sn.subrange(wr - (16 - lt0 - lt1 - lt2 - lt3), wr - (12 - lt0 - lt1 - lt2)) == v3.skip(lt3)
    requires seq_perm(v0, c0) && seq_perm(v1, c1) && seq_perm(v2, c2) && seq_perm(v3, c3)
    ensures seq_perm(
        sn.subrange(wl, wl + lt0 + lt1 + lt2 + lt3).concat(sn.subrange(wr - (16 - (lt0 + lt1 + lt2 + lt3)), wr)),
        sb.subrange(src_lo, src_lo + 16),
    )
{
    let wl1 = wl + lt0;
    let wl2 = wl1 + lt1;
    let wl3 = wl2 + lt2;
    let wl4 = wl3 + lt3;
    let wr1 = wr - (4 - lt0);
    let wr2 = wr1 - (4 - lt1);
    let wr3 = wr2 - (4 - lt2);
    let wr4 = wr3 - (4 - lt3);
    let a0 = v0.take(lt0);
    let b0 = v0.skip(lt0);
    let a1 = v1.take(lt1);
    let b1 = v1.skip(lt1);
    let a2 = v2.take(lt2);
    let b2 = v2.skip(lt2);
    let a3 = v3.take(lt3);
    let b3 = v3.skip(lt3);
    assert a0.concat(b0) == v0 && a1.concat(b1) == v1 && a2.concat(b2) == v2 && a3.concat(b3) == v3 by {};
    seq_subrange_concat4(sn, wl, wl1, wl2, wl3, wl4);
    seq_subrange_concat4(sn, wr4, wr3, wr2, wr1, wr);
    seq_subrange_concat4(sb, src_lo, src_lo + 4, src_lo + 8, src_lo + 12, src_lo + 16);
    seq_perm_split4(a0, b0, a1, b1, a2, b2, a3, b3);
    seq_perm_concat(v0, v1, c0, c1);
    seq_perm_concat(v2, v3, c2, c3);
    seq_perm_concat(v0.concat(v1), v2.concat(v3), c0.concat(c1), c2.concat(c3));
    seq_perm_trans(
        a0.concat(a1).concat(a2.concat(a3)).concat(b3.concat(b2).concat(b1.concat(b0))),
        v0.concat(v1).concat(v2.concat(v3)),
        c0.concat(c1).concat(c2.concat(c3)),
    );
}

lemma part_step16_ok<T: SimdElement + Ord, const STRICT: usize>(
    sb: Seq<T>,
    sn: Seq<T>,
    s0: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    take_l: bool,
    c0: Simd<T, 4>,
    c1: Simd<T, 4>,
    c2: Simd<T, 4>,
    c3: Simd<T, 4>,
    vp0: Simd<T, 4>,
    lt0: int,
    vp1: Simd<T, 4>,
    lt1: int,
    vp2: Simd<T, 4>,
    lt2: int,
    vp3: Simd<T, 4>,
    lt3: int,
    piv: T,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl + 16 <= rr && rr <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && sb.len() == s0.len()
    requires 0 <= lt0 && lt0 <= 4 && 0 <= lt1 && lt1 <= 4 && 0 <= lt2 && lt2 <= 4 && 0 <= lt3 && lt3 <= 4
    requires rl - wl + (wr - rr) >= 32 && take_l == rl - wl <= wr - rr
    requires seq_eq_outside(sb, s0, lo, hi) && seq_eq_outside(sn, sb, wl, wr)
    requires forall k in wl + 16..wr - 16 { sn[k] == sb[k] }
    requires take_l ==> simd_seq(c0) == sb.subrange(rl, rl + 4)
    requires take_l ==> simd_seq(c1) == sb.subrange(rl + 4, rl + 8)
    requires take_l ==> simd_seq(c2) == sb.subrange(rl + 8, rl + 12)
    requires take_l ==> simd_seq(c3) == sb.subrange(rl + 12, rl + 16)
    requires !take_l ==> simd_seq(c0) == sb.subrange(rr - 16, rr - 12)
    requires !take_l ==> simd_seq(c1) == sb.subrange(rr - 12, rr - 8)
    requires !take_l ==> simd_seq(c2) == sb.subrange(rr - 8, rr - 4)
    requires !take_l ==> simd_seq(c3) == sb.subrange(rr - 4, rr)
    requires sn.subrange(wl, wl + lt0) == simd_seq(vp0).take(lt0)
    requires sn.subrange(wl + lt0, wl + lt0 + lt1) == simd_seq(vp1).take(lt1)
    requires sn.subrange(wl + lt0 + lt1, wl + lt0 + lt1 + lt2) == simd_seq(vp2).take(lt2)
    requires sn.subrange(wl + lt0 + lt1 + lt2, wl + lt0 + lt1 + lt2 + lt3) == simd_seq(vp3).take(lt3)
    requires sn.subrange(wr - (4 - lt0), wr) == simd_seq(vp0).skip(lt0)
    requires sn.subrange(wr - (8 - lt0 - lt1), wr - (4 - lt0)) == simd_seq(vp1).skip(lt1)
    requires sn.subrange(wr - (12 - lt0 - lt1 - lt2), wr - (8 - lt0 - lt1)) == simd_seq(vp2).skip(lt2)
    requires sn.subrange(wr - (16 - lt0 - lt1 - lt2 - lt3), wr - (12 - lt0 - lt1 - lt2)) == simd_seq(vp3).skip(lt3)
    requires seq_perm(simd_seq(vp0), simd_seq(c0)) && seq_perm(simd_seq(vp1), simd_seq(c1))
    requires seq_perm(simd_seq(vp2), simd_seq(c2)) && seq_perm(simd_seq(vp3), simd_seq(c3))
    requires seq_perm(part_bag(sb, lo, wl, rl, rr, wr, hi, buf), s0.subrange(lo, hi))
    requires forall a in lo..wl { part_left(sb[a], piv, STRICT) }
    requires forall b in wr..hi { !part_left(sb[b], piv, STRICT) }
    requires forall i in 0..lt0 { part_left(simd_seq(vp0)[i], piv, STRICT) }
    requires forall i in lt0..4 { !part_left(simd_seq(vp0)[i], piv, STRICT) }
    requires forall i in 0..lt1 { part_left(simd_seq(vp1)[i], piv, STRICT) }
    requires forall i in lt1..4 { !part_left(simd_seq(vp1)[i], piv, STRICT) }
    requires forall i in 0..lt2 { part_left(simd_seq(vp2)[i], piv, STRICT) }
    requires forall i in lt2..4 { !part_left(simd_seq(vp2)[i], piv, STRICT) }
    requires forall i in 0..lt3 { part_left(simd_seq(vp3)[i], piv, STRICT) }
    requires forall i in lt3..4 { !part_left(simd_seq(vp3)[i], piv, STRICT) }
    ensures seq_eq_outside(sn, s0, lo, hi)
    ensures seq_perm(
        part_bag(
            sn,
            lo,
            wl + lt0 + lt1 + lt2 + lt3,
            if take_l {
                rl + 16
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - 16
            },
            wr - (16 - (lt0 + lt1 + lt2 + lt3)),
            hi,
            buf,
        ),
        s0.subrange(lo, hi),
    )
    ensures forall a in lo..wl + lt0 + lt1 + lt2 + lt3 { part_left(sn[a], piv, STRICT) }
    ensures forall b in wr - (16 - (lt0 + lt1 + lt2 + lt3))..hi { !part_left(sn[b], piv, STRICT) }
{
    let wl4 = wl + lt0 + lt1 + lt2 + lt3;
    let wr4 = wr - (16 - (lt0 + lt1 + lt2 + lt3));
    seq_eq_outside_widen(sn, sb, wl, wr, lo, hi);
    seq_eq_outside_trans(sn, sb, s0, lo, hi);
    seq_subrange_eq_outside(sn, sb, wl, wr, lo, wl);
    seq_subrange_eq_outside(sn, sb, wl, wr, wr, hi);
    assert simd_seq(vp0).len() == 4 && simd_seq(vp1).len() == 4 && simd_seq(vp2).len() == 4 && simd_seq(vp3).len() == 4 by {
        simd_seq_props(vp0);
        simd_seq_props(vp1);
        simd_seq_props(vp2);
        simd_seq_props(vp3);
    };
    part_left_extend_left::<T, STRICT>(sb, sn, simd_seq(vp0), lo, wl, lt0, piv);
    part_left_extend_same::<T, STRICT>(sn, simd_seq(vp1), lo, wl + lt0, lt1, piv);
    part_left_extend_same::<T, STRICT>(sn, simd_seq(vp2), lo, wl + lt0 + lt1, lt2, piv);
    part_left_extend_same::<T, STRICT>(sn, simd_seq(vp3), lo, wl + lt0 + lt1 + lt2, lt3, piv);
    part_left_extend_right::<T, STRICT>(sb, sn, simd_seq(vp0), wr, hi, lt0, piv);
    part_left_extend_right_same::<T, STRICT>(sn, simd_seq(vp1), wr - (4 - lt0), hi, lt1, piv);
    part_left_extend_right_same::<T, STRICT>(sn, simd_seq(vp2), wr - (8 - lt0 - lt1), hi, lt2, piv);
    part_left_extend_right_same::<T, STRICT>(sn, simd_seq(vp3), wr - (12 - lt0 - lt1 - lt2), hi, lt3, piv);

    assert seq_perm(
        part_bag(
            sn,
            lo,
            wl4,
            if take_l {
                rl + 16
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - 16
            },
            wr4,
            hi,
            buf,
        ),
        s0.subrange(lo, hi),
    ) by {
        let mut rl2: int = rl;
        let mut rr2: int = rr - 16;
        let mut src_lo: int = rr - 16;
        if take_l {
            rl2 = rl + 16;
            rr2 = rr;
            src_lo = rl;
        }
        seq_subrange_eq_mid(sn, sb, wl + 16, wr - 16, rl2, rr2);
        part_step16_chunk_perm(
            sb,
            sn,
            wl,
            wr,
            src_lo,
            simd_seq(c0),
            simd_seq(c1),
            simd_seq(c2),
            simd_seq(c3),
            simd_seq(vp0),
            lt0,
            simd_seq(vp1),
            lt1,
            simd_seq(vp2),
            lt2,
            simd_seq(vp3),
            lt3,
        );
        part_step_bag_perm(sb, sn, lo, wl, rl, rr, wr, hi, buf, take_l, 16, lt0 + lt1 + lt2 + lt3);
        perm_trans_cf(
            part_bag(sn, lo, wl4, rl2, rr2, wr4, hi, buf),
            part_bag(sb, lo, wl, rl, rr, wr, hi, buf),
            s0.subrange(lo, hi),
        );
    };
}

lemma part_drain_one_perm<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    lo: int,
    wl: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    cur_s: Seq<T>,
    vp_s: Seq<T>,
    lt: int,
)
    requires 0 <= lo && lo <= wl && wl + 8 <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && 0 <= lt && lt <= 4 && cur_s.len() == 4 && vp_s.len() == 4
    requires buf.len() == wr - wl && cur_s == buf.take(4)
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires sn.subrange(wl, wl + lt) == vp_s.take(lt)
    requires sn.subrange(wr - (4 - lt), wr) == vp_s.skip(lt)
    requires seq_perm(vp_s, cur_s)
    ensures seq_perm(
        part_bag(sn, lo, wl + lt, wl + lt, wl + lt, wr - (4 - lt), hi, buf.skip(4)),
        part_bag(sb, lo, wl, wl, wl, wr, hi, buf),
    )
{
    let wl2 = wl + lt;
    let wr2 = wr - (4 - lt);
    let buf2 = buf.skip(4);
    let bag_old = part_bag(sb, lo, wl, wl, wl, wr, hi, buf);
    let bag_new = part_bag(sn, lo, wl2, wl2, wl2, wr2, hi, buf2);
    part_bag_len(sb, lo, wl, wl, wl, wr, hi, buf);
    part_bag_len(sn, lo, wl2, wl2, wl2, wr2, hi, buf2);
    let n = bag_new.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(bag_new, bag_new[q]) == seq_count(bag_old, bag_new[q]) && seq_count(bag_new, bag_old[q]) == seq_count(
                bag_old,
                bag_old[q],
            )
        }
        decreases n - i
    {
        let mut step: int = 0;
        while step < 2
            invariant 0 <= step && step <= 2
            invariant step >= 1 ==> seq_count(bag_new, bag_new[i]) == seq_count(bag_old, bag_new[i])
            invariant step >= 2 ==> seq_count(bag_new, bag_old[i]) == seq_count(bag_old, bag_old[i])
            decreases 2 - step
        {
            let x = if step == 0 {
                bag_new[i]
            } else {
                bag_old[i]
            };
            seq_count_part_bag(sb, lo, wl, wl, wl, wr, hi, buf, x);
            seq_count_part_bag(sn, lo, wl2, wl2, wl2, wr2, hi, buf2, x);
            seq_count_subrange_split(sn, lo, wl, wl2, x);
            seq_count_subrange_split(sn, wr2, wr, hi, x);
            seq_count_eq(sn.subrange(lo, wl), sb.subrange(lo, wl), x);
            seq_count_eq(sn.subrange(wl, wl2), vp_s.take(lt), x);
            seq_count_eq(sn.subrange(wr2, wr), vp_s.skip(lt), x);
            seq_count_eq(sn.subrange(wr, hi), sb.subrange(wr, hi), x);
            seq_count_vp4(vp_s, cur_s, lt, x);
            seq_count_subrange_split(buf, 0, 4, buf.len(), x);
            seq_count_eq(buf.subrange(0, buf.len()), buf, x);
            seq_count_eq(buf.subrange(0, 4), cur_s, x);
            seq_count_eq(buf.subrange(4, buf.len()), buf2, x);
            step += 1;
        }
        i += 1;
    }
    seq_perm_intro(bag_new, bag_old);
}

lemma part_drain_final_perm<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    lo: int,
    wl: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    cur_s: Seq<T>,
    vp_s: Seq<T>,
)
    requires 0 <= lo && lo <= wl && wl + 4 == wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && cur_s.len() == 4 && vp_s.len() == 4
    requires buf == cur_s && sn.subrange(wl, wr) == vp_s
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires seq_perm(vp_s, cur_s)
    ensures seq_perm(sn.subrange(lo, hi), part_bag(sb, lo, wl, wl, wl, wr, hi, buf))
{
    let bag_old = part_bag(sb, lo, wl, wl, wl, wr, hi, buf);
    let sub_new = sn.subrange(lo, hi);
    part_bag_len(sb, lo, wl, wl, wl, wr, hi, buf);
    let n = sub_new.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(sub_new, sub_new[q]) == seq_count(bag_old, sub_new[q]) && seq_count(sub_new, bag_old[q]) == seq_count(
                bag_old,
                bag_old[q],
            )
        }
        decreases n - i
    {
        let mut step: int = 0;
        while step < 2
            invariant 0 <= step && step <= 2
            invariant step >= 1 ==> seq_count(sub_new, sub_new[i]) == seq_count(bag_old, sub_new[i])
            invariant step >= 2 ==> seq_count(sub_new, bag_old[i]) == seq_count(bag_old, bag_old[i])
            decreases 2 - step
        {
            let x = if step == 0 {
                sub_new[i]
            } else {
                bag_old[i]
            };
            seq_count_part_bag(sb, lo, wl, wl, wl, wr, hi, buf, x);
            seq_count_subrange_split(sn, lo, wl, hi, x);
            seq_count_subrange_split(sn, wl, wr, hi, x);
            seq_count_eq(sn.subrange(lo, wl), sb.subrange(lo, wl), x);
            seq_count_eq(sn.subrange(wr, hi), sb.subrange(wr, hi), x);
            seq_count_eq(sn.subrange(wl, wr), vp_s, x);
            seq_count_eq(buf, cur_s, x);
            seq_perm_count(vp_s, cur_s, x);
            step += 1;
        }
        i += 1;
    }
    seq_perm_intro(sub_new, bag_old);
}

@always_inline
const fn simd_part_tail1_ord<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>, const STRICT: usize>(
    v: []mut T,
    lo: usize,
    wl0: usize,
    rl0: usize,
    rr0: usize,
    wr0: usize,
    hi: usize,
    piv: T,
    piv_k: K,
    ord: O,
) (usize, usize)
    requires lo <= wl0 && wl0 <= rl0 && rl0 <= rr0 && rr0 <= wr0 && wr0 <= hi && hi <= v.len()
    requires rl0 as int - wl0 as int + (wr0 as int - rr0 as int) >= 2
    requires piv_k == O::to_key_spec(piv)
    requires forall a in lo as int..wl0 as int { part_left(v.view()[a], piv, STRICT) }
    requires forall b in wr0 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    ensures |res| lo <= res.0 && res.0 <= res.1 && res.1 <= hi && v.view().len() == old(v.view()).len()
    ensures |res| res.1 as int - res.0 as int == rl0 as int - wl0 as int + (wr0 as int - rr0 as int)
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures |res| seq_perm(
        part_bag(
            v.view(),
            lo as int,
            res.0 as int,
            res.0 as int,
            res.0 as int,
            res.1 as int,
            hi as int,
            Seq::<T>::empty(),
        ),
        part_bag(old(v.view()), lo as int, wl0 as int, rl0 as int, rr0 as int, wr0 as int, hi as int, Seq::<T>::empty()),
    )
    ensures |res| forall a in lo as int..res.0 as int { part_left(v.view()[a], piv, STRICT) }
    ensures |res| forall b in res.1 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    panics if false
{
    ghost let s0 = v.view();
    ghost let empty_buf = Seq::<T>::empty();
    ghost let bag0 = part_bag(s0, lo as int, wl0 as int, rl0 as int, rr0 as int, wr0 as int, hi as int, empty_buf);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_perm_refl(bag0);
    let mut wl = wl0;
    let mut rl = rl0;
    let mut rr = rr0;
    let mut wr = wr0;
    while rl < rr
        invariant lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= v.len()
        invariant v.view().len() == s0.len()
        invariant rl as int - wl as int + (wr as int - rr as int) == rl0 as int - wl0 as int + (wr0 as int - rr0 as int)
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(
            part_bag(v.view(), lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, empty_buf),
            bag0,
        )
        invariant forall a in lo as int..wl as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in wr as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
        decreases rr - rl
    {
        ghost let sb = v.view();
        ghost let rlc = rl;
        ghost let rrc = rr;
        let take_l = rl - wl <= wr - rr;
        let mut src: usize = 0;
        if take_l {
            src = rl;
            rl += 1;
        } else {
            src = rr - 1;
            rr -= 1;
        }
        let x = v[src];
        let xk = ord.to_key(x);
        ord.key_lt(x, piv, xk, piv_k);
        ord.key_lt(piv, x, piv_k, xk);
        let go_left = if STRICT != 0 {
            xk < piv_k
        } else {
            !(piv_k < xk)
        };
        let g: usize = if go_left {
            1
        } else {
            0
        };
        simd_double_store_1(v, wl, wr, x);
        ghost let sn = v.view();
        seq_update2_props(sb, sn, wl as int, wr as int, x);
        seq_eq_outside_widen(sn, sb, wl as int, wr as int, lo as int, hi as int);
        seq_eq_outside_trans(sn, sb, s0, lo as int, hi as int);
        seq_subrange_eq_outside(sn, sb, wl as int, wr as int, lo as int, wl as int);
        seq_subrange_eq_outside(sn, sb, wl as int, wr as int, wr as int, hi as int);
        seq_subrange_eq_mid(sn, sb, wl as int + 1, wr as int - 1, rl as int, rr as int);
        ghost let one = Seq::<T>::empty().push(x);
        assert sn.subrange(wl as int, wl as int + g as int) == one.take(g as int) by {};
        assert sn.subrange(wr as int - (1 - g as int), wr as int) == one.skip(g as int) by {};
        assert sn.subrange(wl as int, wl as int + g as int).concat(sn.subrange(wr as int - (1 - g as int), wr as int)) == one by {};
        assert take_l ==> sb.subrange(rlc as int, rlc as int + 1) == one by {};
        assert !take_l ==> sb.subrange(rrc as int - 1, rrc as int) == one by {};
        seq_perm_refl(one);
        part_step_bag_perm(
            sb,
            sn,
            lo as int,
            wl as int,
            rlc as int,
            rrc as int,
            wr as int,
            hi as int,
            empty_buf,
            take_l,
            1,
            g as int,
        );
        perm_trans_cf(
            part_bag(
                sn,
                lo as int,
                wl as int + g as int,
                rl as int,
                rr as int,
                wr as int - (1 - g as int),
                hi as int,
                empty_buf,
            ),
            part_bag(sb, lo as int, wl as int, rlc as int, rrc as int, wr as int, hi as int, empty_buf),
            bag0,
        );
        part_left_extend_left::<T, STRICT>(sb, sn, one, lo as int, wl as int, g as int, piv);
        part_left_extend_right::<T, STRICT>(sb, sn, one, wr as int, hi as int, g as int, piv);
        wl = wl + g;
        wr = wr - (1 - g);
    }
    part_bag_empty_mid_perm(v.view(), bag0, lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, empty_buf);
    return (wl, wr);
}

lemma part_bag_add_buf_perm<T>(
    s1: Seq<T>,
    s0: Seq<T>,
    lo: int,
    wl1: int,
    wr1: int,
    wl0: int,
    rl0: int,
    rr0: int,
    wr0: int,
    hi: int,
    buf: Seq<T>,
)
    requires 0 <= lo && lo <= wl1 && wl1 <= wr1 && wr1 <= hi && hi <= s1.len()
    requires 0 <= lo && lo <= wl0 && wl0 <= rl0 && rl0 <= rr0 && rr0 <= wr0 && wr0 <= hi && hi <= s0.len()
    requires seq_perm(
        part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, Seq::<T>::empty()),
        part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, Seq::<T>::empty()),
    )
    ensures seq_perm(part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, buf), part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, buf))
{
    let a = part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, buf);
    let b = part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, buf);
    let ae = part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, Seq::<T>::empty());
    let be = part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, Seq::<T>::empty());
    part_bag_len(s1, lo, wl1, wl1, wl1, wr1, hi, buf);
    part_bag_len(s0, lo, wl0, rl0, rr0, wr0, hi, buf);
    part_bag_len(s1, lo, wl1, wl1, wl1, wr1, hi, Seq::<T>::empty());
    part_bag_len(s0, lo, wl0, rl0, rr0, wr0, hi, Seq::<T>::empty());
    let n = a.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(a, a[q]) == seq_count(b, a[q]) && seq_count(a, b[q]) == seq_count(b, b[q])
        }
        decreases n - i
    {
        let mut step: int = 0;
        while step < 2
            invariant 0 <= step && step <= 2
            invariant step >= 1 ==> seq_count(a, a[i]) == seq_count(b, a[i])
            invariant step >= 2 ==> seq_count(a, b[i]) == seq_count(b, b[i])
            decreases 2 - step
        {
            let x = if step == 0 {
                a[i]
            } else {
                b[i]
            };
            seq_count_part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, buf, x);
            seq_count_part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, buf, x);
            seq_count_part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, Seq::<T>::empty(), x);
            seq_count_part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, Seq::<T>::empty(), x);
            seq_perm_count(ae, be, x);
            step += 1;
        }
        i += 1;
    }
    seq_perm_intro(a, b);
}

@always_inline
const fn simd_part_scalar_ord<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>, const STRICT: usize>(
    v: []mut T,
    lo: usize,
    hi: usize,
    piv: T,
    ord: O,
) usize
    requires lo <= hi && hi <= v.len()
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let piv_k = ord.to_key(piv);
    let mut w = lo;
    let mut i = lo;
    while i < hi
        invariant lo <= w && w <= i && i <= hi && hi <= v.len()
        invariant v.view().len() == s0.len() && piv_k == O::to_key_spec(piv)
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(v.view(), s0)
        invariant forall a in lo as int..w as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in w as int..i as int { !part_left(v.view()[b], piv, STRICT) }
        decreases hi - i
    {
        let x = unsafe v.ptr[i];
        let xk = ord.to_key(x);
        let pk = piv_k;
        ord.key_lt(x, piv, xk, pk);
        ord.key_lt(piv, x, pk, xk);
        let go_l = if STRICT != 0 {
            xk < pk
        } else {
            !(pk < xk)
        };
        if go_l {
            ghost let sb = v.view();
            unsafe v.ptr[i] = unsafe v.ptr[w];
            unsafe v.ptr[w] = x;
            assert v.view() == sb.update(i as int, sb[w as int]).update(w as int, sb[i as int]) by {};
            seq_perm_swap(sb, i as int, w as int);
            perm_trans_cf(v.view(), sb, s0);
            seq_eq_outside_swap(sb, v.view(), lo as int, hi as int, i as int, w as int);
            seq_eq_outside_trans(v.view(), sb, s0, lo as int, hi as int);
            w = w.wrapping_add(1);
        }
        i += 1;
    }
    return w;
}

@always_inline
const fn simd_part_drain2_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(
    v: []mut T,
    lo: usize,
    wl0: usize,
    wr0: usize,
    hi: usize,
    piv: T,
    pv: Simd<K, 4>,
    ord: O,
    l0: Simd<T, 4>,
    r0: Simd<T, 4>,
) usize
    requires lo <= wl0 && wl0 <= wr0 && wr0 - wl0 == 8 && wr0 <= hi && hi <= v.len()
    requires pv[0] == O::to_key_spec(piv) && pv[1] == pv[0] && pv[2] == pv[0] && pv[3] == pv[0]
    requires forall a in lo as int..wl0 as int { part_left(v.view()[a], piv, STRICT) }
    requires forall b in wr0 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(
        v.view().subrange(lo as int, hi as int),
        part_bag(
            old(v.view()),
            lo as int,
            wl0 as int,
            wl0 as int,
            wl0 as int,
            wr0 as int,
            hi as int,
            simd_seq(l0).concat(simd_seq(r0)),
        ),
    )
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    ghost let buf0 = simd_seq(l0).concat(simd_seq(r0));
    ghost let bag0 = part_bag(s0, lo as int, wl0 as int, wl0 as int, wl0 as int, wr0 as int, hi as int, buf0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let (vp0, lt0) = simd_part_one_v4::<T, K, O, M, STRICT>(l0, pv, ord);
    simd_v4_key_to_part_left::<T, K, O, STRICT>(vp0, lt0, piv, pv[0], ord);
    simd_double_store_v4(v, wl0, wr0, vp0);
    ghost let s1 = v.view();
    assert simd_seq(l0) == buf0.take(4) by {
        simd_seq_props(l0);
        simd_seq_props(r0);
    };
    seq_subrange_eq_outside(s1, s0, wl0 as int, wr0 as int, lo as int, wl0 as int);
    seq_subrange_eq_outside(s1, s0, wl0 as int, wr0 as int, wr0 as int, hi as int);
    seq_subrange_take_eq(s1, simd_seq(vp0), wl0 as int, lt0 as int);
    seq_subrange_skip_eq(s1, simd_seq(vp0), wr0 as int, lt0 as int);
    part_drain_one_perm(
        s0,
        s1,
        lo as int,
        wl0 as int,
        wr0 as int,
        hi as int,
        buf0,
        simd_seq(l0),
        simd_seq(vp0),
        lt0 as int,
    );
    part_left_extend_left::<T, STRICT>(s0, s1, simd_seq(vp0), lo as int, wl0 as int, lt0 as int, piv);
    part_left_extend_right::<T, STRICT>(s0, s1, simd_seq(vp0), wr0 as int, hi as int, lt0 as int, piv);
    seq_eq_outside_widen(s1, s0, wl0 as int, wr0 as int, lo as int, hi as int);
    let wl = wl0 + lt0;
    let wr = wr0 - (4 - lt0);
    let (vp1, lt1) = simd_part_one_v4::<T, K, O, M, STRICT>(r0, pv, ord);
    simd_v4_key_to_part_left::<T, K, O, STRICT>(vp1, lt1, piv, pv[0], ord);
    simd_store_v4_at(v, wl, vp1);
    ghost let s2 = v.view();
    simd_seq4_eq_subrange(s2, wl as int, vp1);
    assert buf0.skip(4) == simd_seq(r0) by {
        simd_seq_props(l0);
        simd_seq_props(r0);
    };
    seq_subrange_eq_outside(s2, s1, wl as int, wr as int, lo as int, wl as int);
    seq_subrange_eq_outside(s2, s1, wl as int, wr as int, wr as int, hi as int);
    seq_subrange_take_eq(s2, simd_seq(vp1), wl as int, lt1 as int);
    seq_subrange_skip_eq(s2, simd_seq(vp1), wr as int, lt1 as int);
    part_drain_final_perm(s1, s2, lo as int, wl as int, wr as int, hi as int, buf0.skip(4), simd_seq(r0), simd_seq(vp1));
    perm_trans_cf(
        s2.subrange(lo as int, hi as int),
        part_bag(s1, lo as int, wl as int, wl as int, wl as int, wr as int, hi as int, buf0.skip(4)),
        bag0,
    );
    seq_eq_outside_widen(s2, s1, wl as int, wr as int, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    part_left_extend_left::<T, STRICT>(s1, s2, simd_seq(vp1), lo as int, wl as int, lt1 as int, piv);
    part_left_extend_right::<T, STRICT>(s1, s2, simd_seq(vp1), wr as int, hi as int, lt1 as int, piv);
    let mid = wl + lt1;
    part_left_unpack::<T, STRICT>(v.view(), lo as int, mid as int, hi as int, piv);
    return mid;
}

@always_inline
const fn simd_part_drain8_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(
    v: []mut T,
    lo: usize,
    wl0: usize,
    wr0: usize,
    hi: usize,
    piv: T,
    pv: Simd<K, 4>,
    ord: O,
    l0: Simd<T, 4>,
    l1: Simd<T, 4>,
    l2: Simd<T, 4>,
    l3: Simd<T, 4>,
    r0: Simd<T, 4>,
    r1: Simd<T, 4>,
    r2: Simd<T, 4>,
    r3: Simd<T, 4>,
) usize
    requires lo <= wl0 && wl0 <= wr0 && wr0 - wl0 == 32 && wr0 <= hi && hi <= v.len()
    requires pv[0] == O::to_key_spec(piv) && pv[1] == pv[0] && pv[2] == pv[0] && pv[3] == pv[0]
    requires forall a in lo as int..wl0 as int { part_left(v.view()[a], piv, STRICT) }
    requires forall b in wr0 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(
        v.view().subrange(lo as int, hi as int),
        part_bag(
            old(v.view()),
            lo as int,
            wl0 as int,
            wl0 as int,
            wl0 as int,
            wr0 as int,
            hi as int,
            simd_seq(l0).concat(simd_seq(l1)).concat(simd_seq(l2)).concat(simd_seq(l3)).concat(
                simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2)).concat(simd_seq(r3)),
            ),
        ),
    )
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    simd_seq_props(l0);
    simd_seq_props(l1);
    simd_seq_props(l2);
    simd_seq_props(l3);
    simd_seq_props(r0);
    simd_seq_props(r1);
    simd_seq_props(r2);
    simd_seq_props(r3);
    ghost let s0 = v.view();
    ghost let buf0 = simd_seq(l0).concat(simd_seq(l1)).concat(simd_seq(l2)).concat(simd_seq(l3)).concat(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2)).concat(simd_seq(r3)),
    );
    ghost let bag0 = part_bag(s0, lo as int, wl0 as int, wl0 as int, wl0 as int, wr0 as int, hi as int, buf0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_perm_refl(bag0);
    let bufs: [Simd<T, 4>; 7] = [l0, l1, l2, l3, r0, r1, r2];
    let mut wl = wl0;
    let mut wr = wr0;
    let mut i: usize = 0;
    while i < 7
        invariant i <= 7 && lo <= wl && wl <= wr && wr <= hi && hi <= v.len()
        invariant v.view().len() == s0.len()
        invariant wr as int - wl as int == 32 - 4 * i as int
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(
            part_bag(
                v.view(),
                lo as int,
                wl as int,
                wl as int,
                wl as int,
                wr as int,
                hi as int,
                buf0.skip(4 * i as int),
            ),
            bag0,
        )
        invariant forall a in lo as int..wl as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in wr as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
        decreases 7 - i
    {
        ghost let sb = v.view();
        let bi = bufs[i];
        let (vp, lt) = simd_part_one_v4::<T, K, O, M, STRICT>(bi, pv, ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp, lt, piv, pv[0], ord);
        simd_double_store_v4(v, wl, wr, vp);
        ghost let sn = v.view();
        buf8_chunk_eq(bufs, r3, buf0, i);
        seq_subrange_eq_outside(sn, sb, wl as int, wr as int, lo as int, wl as int);
        seq_subrange_eq_outside(sn, sb, wl as int, wr as int, wr as int, hi as int);
        seq_subrange_take_eq(sn, simd_seq(vp), wl as int, lt as int);
        seq_subrange_skip_eq(sn, simd_seq(vp), wr as int, lt as int);
        part_drain_one_perm(
            sb,
            sn,
            lo as int,
            wl as int,
            wr as int,
            hi as int,
            buf0.skip(4 * i as int),
            simd_seq(bi),
            simd_seq(vp),
            lt as int,
        );
        perm_trans_cf(
            part_bag(
                sn,
                lo as int,
                wl as int + lt as int,
                wl as int + lt as int,
                wl as int + lt as int,
                wr as int - (4 - lt as int),
                hi as int,
                buf0.skip(4 * i as int).skip(4),
            ),
            part_bag(sb, lo as int, wl as int, wl as int, wl as int, wr as int, hi as int, buf0.skip(4 * i as int)),
            bag0,
        );
        part_bag_buf_skip_perm(
            sn,
            bag0,
            lo as int,
            wl as int + lt as int,
            wr as int - (4 - lt as int),
            hi as int,
            buf0,
            i as int,
        );
        seq_eq_outside_widen(sn, sb, wl as int, wr as int, lo as int, hi as int);
        seq_eq_outside_trans(sn, sb, s0, lo as int, hi as int);
        part_left_extend_left::<T, STRICT>(sb, sn, simd_seq(vp), lo as int, wl as int, lt as int, piv);
        part_left_extend_right::<T, STRICT>(sb, sn, simd_seq(vp), wr as int, hi as int, lt as int, piv);
        wl = wl.wrapping_add(lt);
        wr = wr.wrapping_sub(4usize.wrapping_sub(lt));
        i += 1;
    }
    ghost let sbf = v.view();
    let (vpf, ltf) = simd_part_one_v4::<T, K, O, M, STRICT>(r3, pv, ord);
    simd_v4_key_to_part_left::<T, K, O, STRICT>(vpf, ltf, piv, pv[0], ord);
    simd_store_v4_at(v, wl, vpf);
    ghost let snf = v.view();
    simd_seq4_eq_subrange(snf, wl as int, vpf);
    buf8_chunk_eq(bufs, r3, buf0, 7);
    seq_subrange_eq_outside(snf, sbf, wl as int, wr as int, lo as int, wl as int);
    seq_subrange_eq_outside(snf, sbf, wl as int, wr as int, wr as int, hi as int);
    seq_subrange_take_eq(snf, simd_seq(vpf), wl as int, ltf as int);
    seq_subrange_skip_eq(snf, simd_seq(vpf), wr as int, ltf as int);
    part_drain_final_perm(
        sbf,
        snf,
        lo as int,
        wl as int,
        wr as int,
        hi as int,
        buf0.skip(28),
        simd_seq(r3),
        simd_seq(vpf),
    );
    perm_trans_cf(
        snf.subrange(lo as int, hi as int),
        part_bag(sbf, lo as int, wl as int, wl as int, wl as int, wr as int, hi as int, buf0.skip(28)),
        bag0,
    );
    seq_eq_outside_widen(snf, sbf, wl as int, wr as int, lo as int, hi as int);
    seq_eq_outside_trans(snf, sbf, s0, lo as int, hi as int);
    part_left_extend_left::<T, STRICT>(sbf, snf, simd_seq(vpf), lo as int, wl as int, ltf as int, piv);
    part_left_extend_right::<T, STRICT>(sbf, snf, simd_seq(vpf), wr as int, hi as int, ltf as int, piv);
    let mid = wl + ltf;
    part_left_unpack::<T, STRICT>(v.view(), lo as int, mid as int, hi as int, piv);
    return mid;
}

@always_inline
const fn simd_part_tail4_and_1_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(
    v: []mut T,
    lo: usize,
    wl0: usize,
    rl0: usize,
    rr0: usize,
    wr0: usize,
    hi: usize,
    piv: T,
    piv_k: K,
    pv: Simd<K, 4>,
    ord: O,
) (usize, usize)
    requires lo <= wl0 && wl0 <= rl0 && rl0 <= rr0 && rr0 <= wr0 && wr0 <= hi && hi <= v.len()
    requires rl0 as int - wl0 as int + (wr0 as int - rr0 as int) >= 8
    requires piv_k == O::to_key_spec(piv) && pv[0] == piv_k && pv[1] == piv_k && pv[2] == piv_k && pv[3] == piv_k
    requires forall a in lo as int..wl0 as int { part_left(v.view()[a], piv, STRICT) }
    requires forall b in wr0 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    ensures |res| lo <= res.0 && res.0 <= res.1 && res.1 <= hi && v.view().len() == old(v.view()).len()
    ensures |res| res.1 as int - res.0 as int == rl0 as int - wl0 as int + (wr0 as int - rr0 as int)
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures |res| seq_perm(
        part_bag(
            v.view(),
            lo as int,
            res.0 as int,
            res.0 as int,
            res.0 as int,
            res.1 as int,
            hi as int,
            Seq::<T>::empty(),
        ),
        part_bag(old(v.view()), lo as int, wl0 as int, rl0 as int, rr0 as int, wr0 as int, hi as int, Seq::<T>::empty()),
    )
    ensures |res| forall a in lo as int..res.0 as int { part_left(v.view()[a], piv, STRICT) }
    ensures |res| forall b in res.1 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    panics if false
{
    ghost let s0 = v.view();
    ghost let empty_buf = Seq::<T>::empty();
    ghost let bag0 = part_bag(s0, lo as int, wl0 as int, rl0 as int, rr0 as int, wr0 as int, hi as int, empty_buf);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_perm_refl(bag0);
    let mut wl = wl0;
    let mut rl = rl0;
    let mut rr = rr0;
    let mut wr = wr0;
    while rr - rl >= 4
        invariant lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= v.len()
        invariant v.view().len() == s0.len() && piv_k == O::to_key_spec(piv)
        invariant rl as int - wl as int + (wr as int - rr as int) == rl0 as int - wl0 as int + (wr0 as int - rr0 as int)
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(
            part_bag(v.view(), lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, empty_buf),
            bag0,
        )
        invariant forall a in lo as int..wl as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in wr as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
        decreases rr - rl
    {
        ghost let sb = v.view();
        ghost let rl_i = rl;
        ghost let rr_i = rr;
        let take_l = rl - wl <= wr - rr;
        let src = if take_l {
            rl
        } else {
            rr - 4
        };
        let cur = simd_load_v4_at(v, src);
        rl = rl + if take_l {
            4
        } else {
            0
        };
        rr = rr - if take_l {
            0
        } else {
            4
        };
        let (vp, lt) = simd_part_one_v4::<T, K, O, M, STRICT>(cur, pv, ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp, lt, piv, pv[0], ord);
        simd_double_store_v4(v, wl, wr, vp);
        part_step4_ok::<T, STRICT>(
            sb,
            v.view(),
            s0,
            bag0,
            lo as int,
            wl as int,
            rl_i as int,
            rr_i as int,
            wr as int,
            hi as int,
            empty_buf,
            take_l,
            cur,
            vp,
            lt as int,
            piv,
        );
        wl = wl + lt;
        wr = wr - (4 - lt);
    }
    ghost let st0 = v.view();
    let (wl1, wr1) = simd_part_tail1_ord::<T, K, O, STRICT>(v, lo, wl, rl, rr, wr, hi, piv, piv_k, ord);
    seq_eq_outside_trans(v.view(), st0, s0, lo as int, hi as int);
    perm_trans_cf(
        part_bag(v.view(), lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, empty_buf),
        part_bag(st0, lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, empty_buf),
        bag0,
    );
    return (wl1, wr1);
}

@always_inline
const fn simd_part_small_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(v: []mut T, lo: usize, hi: usize, piv: T, ord: O) usize
    requires lo <= hi && hi <= v.len() && hi - lo >= 8
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let piv_k = ord.to_key(piv);
    let pv = Simd::<K, 4>::splat(piv_k);
    let l0 = simd_load_v4_at(v, lo);
    let r0 = simd_load_v4_at(v, hi - 4);
    ghost let buf0 = simd_seq(l0).concat(simd_seq(r0));
    assert buf0 == s0.subrange(lo as int, lo as int + 4).concat(s0.subrange(hi as int - 4, hi as int)) by {
        simd_seq_props(l0);
        simd_seq_props(r0);
    };
    part_bag_init(s0, lo as int, hi as int, 4, buf0);
    let wl = lo;
    let rl = lo + 4;
    let rr = hi - 4;
    let wr = hi;
    ghost let st0 = v.view();
    let (wl1, wr1) = simd_part_tail4_and_1_v4::<T, K, O, M, STRICT>(v, lo, wl, rl, rr, wr, hi, piv, piv_k, pv, ord);
    ghost let sb0 = v.view();
    seq_eq_outside_trans(sb0, st0, s0, lo as int, hi as int);
    part_bag_add_buf_perm(
        sb0,
        st0,
        lo as int,
        wl1 as int,
        wr1 as int,
        wl as int,
        rl as int,
        rr as int,
        wr as int,
        hi as int,
        buf0,
    );
    perm_trans_cf(
        part_bag(sb0, lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, buf0),
        part_bag(st0, lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, buf0),
        s0.subrange(lo as int, hi as int),
    );
    let mid = simd_part_drain2_v4::<T, K, O, M, STRICT>(v, lo, wl1, wr1, hi, piv, pv, ord, l0, r0);
    seq_eq_outside_trans(v.view(), sb0, s0, lo as int, hi as int);
    perm_trans_cf(
        v.view().subrange(lo as int, hi as int),
        part_bag(sb0, lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, buf0),
        s0.subrange(lo as int, hi as int),
    );
    seq_perm_from_eq_outside_sub(v.view(), s0, lo as int, hi as int);
    return mid;
}

@always_inline
const fn simd_part_large_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(v: []mut T, lo: usize, hi: usize, piv: T, ord: O) usize
    requires lo <= hi && hi <= v.len() && hi - lo >= 32
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let piv_k = ord.to_key(piv);
    let pv = Simd::<K, 4>::splat(piv_k);
    let l0 = simd_load_v4_at(v, lo);
    let l1 = simd_load_v4_at(v, lo + 4);
    let l2 = simd_load_v4_at(v, lo + 8);
    let l3 = simd_load_v4_at(v, lo + 12);
    let r0 = simd_load_v4_at(v, hi - 16);
    let r1 = simd_load_v4_at(v, hi - 12);
    let r2 = simd_load_v4_at(v, hi - 8);
    let r3 = simd_load_v4_at(v, hi - 4);
    ghost let bl = simd_seq(l0).concat(simd_seq(l1)).concat(simd_seq(l2)).concat(simd_seq(l3));
    ghost let br = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2)).concat(simd_seq(r3));
    seq_concat4_subrange(s0, lo as int, simd_seq(l0), simd_seq(l1), simd_seq(l2), simd_seq(l3));
    seq_concat4_subrange(s0, hi as int - 16, simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3));
    ghost let buf0 = bl.concat(br);
    part_bag_init(s0, lo as int, hi as int, 16, buf0);
    let mut wl = lo;
    let mut rl = lo + 16;
    let mut rr = hi - 16;
    let mut wr = hi;

    while rr - rl >= 16
        invariant lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= v.len()
        invariant v.view().len() == s0.len() && piv_k == O::to_key_spec(piv)
        invariant rl as int - wl as int + (wr as int - rr as int) == 32
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(
            part_bag(v.view(), lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, buf0),
            s0.subrange(lo as int, hi as int),
        )
        invariant forall a in lo as int..wl as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in wr as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
        decreases rr - rl
    {
        ghost let sb = v.view();
        ghost let rl0 = rl;
        ghost let rr0 = rr;
        let take_l = rl - wl <= wr - rr;
        let src = if take_l {
            rl
        } else {
            rr - 16
        };
        let c0 = simd_load_v4_at(v, src);
        let c1 = simd_load_v4_at(v, src + 4);
        let c2 = simd_load_v4_at(v, src + 8);
        let c3 = simd_load_v4_at(v, src + 12);
        rl = rl + if take_l {
            16
        } else {
            0
        };
        rr = rr - if take_l {
            0
        } else {
            16
        };
        let (vp0, lt0) = simd_part_one_v4::<T, K, O, M, STRICT>(c0, pv, ord);
        let (vp1, lt1) = simd_part_one_v4::<T, K, O, M, STRICT>(c1, pv, ord);
        let (vp2, lt2) = simd_part_one_v4::<T, K, O, M, STRICT>(c2, pv, ord);
        let (vp3, lt3) = simd_part_one_v4::<T, K, O, M, STRICT>(c3, pv, ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp0, lt0, piv, pv[0], ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp1, lt1, piv, pv[0], ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp2, lt2, piv, pv[0], ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp3, lt3, piv, pv[0], ord);
        let (wl4, wr4) = simd_batch4_store_v4(v, wl, wr, vp0, lt0, vp1, lt1, vp2, lt2, vp3, lt3);
        part_step16_ok::<T, STRICT>(
            sb,
            v.view(),
            s0,
            lo as int,
            wl as int,
            rl0 as int,
            rr0 as int,
            wr as int,
            hi as int,
            buf0,
            take_l,
            c0,
            c1,
            c2,
            c3,
            vp0,
            lt0 as int,
            vp1,
            lt1 as int,
            vp2,
            lt2 as int,
            vp3,
            lt3 as int,
            piv,
        );
        wl = wl4;
        wr = wr4;
    }
    ghost let st0 = v.view();
    let (wl1, wr1) = simd_part_tail4_and_1_v4::<T, K, O, M, STRICT>(v, lo, wl, rl, rr, wr, hi, piv, piv_k, pv, ord);
    ghost let sb0 = v.view();
    seq_eq_outside_trans(sb0, st0, s0, lo as int, hi as int);
    part_bag_add_buf_perm(
        sb0,
        st0,
        lo as int,
        wl1 as int,
        wr1 as int,
        wl as int,
        rl as int,
        rr as int,
        wr as int,
        hi as int,
        buf0,
    );
    perm_trans_cf(
        part_bag(sb0, lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, buf0),
        part_bag(st0, lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, buf0),
        s0.subrange(lo as int, hi as int),
    );
    let mid = simd_part_drain8_v4::<T, K, O, M, STRICT>(
        v,
        lo,
        wl1,
        wr1,
        hi,
        piv,
        pv,
        ord,
        l0,
        l1,
        l2,
        l3,
        r0,
        r1,
        r2,
        r3,
    );
    seq_eq_outside_trans(v.view(), sb0, s0, lo as int, hi as int);
    perm_trans_cf(
        v.view().subrange(lo as int, hi as int),
        part_bag(sb0, lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, buf0),
        s0.subrange(lo as int, hi as int),
    );
    seq_perm_from_eq_outside_sub(v.view(), s0, lo as int, hi as int);
    return mid;
}

const fn simd_partition_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(v: []mut T, lo: usize, hi: usize, piv: T, ord: O) usize
    requires lo <= hi && hi <= v.len()
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    let n = hi.wrapping_sub(lo);
    if n < 32 {
        if n < 8 {
            return simd_part_scalar_ord::<T, K, O, STRICT>(v, lo, hi, piv, ord);
        }
        return simd_part_small_v4::<T, K, O, M, STRICT>(v, lo, hi, piv, ord);
    }
    return simd_part_large_v4::<T, K, O, M, STRICT>(v, lo, hi, piv, ord);
}

interface SimdSortKernel<T: Ord + Copy>: Copy {
    spec fn small_max_spec() usize;
    fn small_max(self: Self) usize
        ensures |r| r == Self::small_max_spec() && r >= 2;
    fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize)
        requires lo <= hi && hi <= v.len() && hi - lo <= Self::small_max_spec()
        ensures v.view().len() == old(v.view()).len()
        ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
        ensures seq_perm(v.view(), old(v.view()))
        ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int);
    fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool
        requires lo <= hi && hi <= v.len()
        ensures |r| v.view() == old(v.view()) && r == seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int);
    fn partition_strict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize
        requires lo <= hi && hi <= v.len()
        ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
        ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
        ensures seq_perm(v.view(), old(v.view()))
        ensures |mid| forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
        ensures |mid| forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) };
    fn partition_nonstrict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize
        requires lo <= hi && hi <= v.len()
        ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
        ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
        ensures seq_perm(v.view(), old(v.view()))
        ensures |mid| forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
        ensures |mid| forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) };
}

const fn simd_kernel_partition_by<T: Ord + Copy, S: SimdSortKernel<T>>(
    kern: S,
    v: []mut T,
    lo: usize,
    hi: usize,
    pi: usize,
) usize
    requires lo <= pi && pi < hi && hi <= v.len()
    ensures |r| lo <= r && r < hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |r| range_lt_elem::<T, OrdLess<T>>(v.view(), lo as int, r as int, r as int)
    ensures |r| elem_le_range::<T, OrdLess<T>>(v.view(), r as int, r as int + 1, hi as int)
{
    ghost let s0 = v.view();
    slice_swap(v, lo, pi);
    ghost let s1 = v.view();
    swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
    let piv = unsafe v.ptr[lo];
    let mid = kern.partition_strict(v, lo + 1, hi, piv);
    ghost let s2 = v.view();
    seq_perm_trans(s2, s1, s0);
    seq_eq_outside_at(s2, s1, lo as int + 1, hi as int, lo as int);
    seq_eq_outside_widen(s2, s1, lo as int + 1, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    let r = mid - 1;
    slice_swap(v, lo, r);
    swap_eq_outside_cf(s2, v.view(), lo as int, hi as int, lo as int, r as int);
    seq_perm_trans(v.view(), s2, s0);
    seq_eq_outside_trans(v.view(), s2, s0, lo as int, hi as int);
    part_by_finish::<T, OrdLess<T>>(s2, v.view(), lo as int, r as int, hi as int);
    return r;
}

const fn simd_kernel_partition_equal<T: Ord + Copy, S: SimdSortKernel<T>>(
    kern: S,
    v: []mut T,
    lo: usize,
    hi: usize,
    pi: usize,
) usize
    requires lo <= pi && pi < hi && hi <= v.len()
    ensures |r| 1 <= r && r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures v.view()[lo as int] == old(v.view())[pi as int]
    ensures |r| forall q in lo as int..lo as int + r as int { !T::less(&v.view()[lo as int], &v.view()[q]) }
    ensures |r| forall q in lo as int + r as int..hi as int { T::less(&v.view()[lo as int], &v.view()[q]) }
{
    ghost let s0 = v.view();
    slice_swap(v, lo, pi);
    ghost let s1 = v.view();
    swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
    let piv = unsafe v.ptr[lo];
    let mid = kern.partition_nonstrict(v, lo + 1, hi, piv);
    ghost let s2 = v.view();
    seq_perm_trans(s2, s1, s0);
    seq_eq_outside_at(s2, s1, lo as int + 1, hi as int, lo as int);
    seq_eq_outside_widen(s2, s1, lo as int + 1, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    T::less_irrefl(&piv);
    return mid - lo;
}

@derive(Copy)
// `SimdSortKernel<T>` driver for 2-lane (64-bit element) vectorized base sort and partitioning.
struct SimdKernelV2<T, K, O: Copy> {
    ord: O,
}

extend<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>> SimdKernelV2<T, K, O> as SimdSortKernel<T> {
    spec fn small_max_spec() usize {
        return 16;
    }

    @always_inline
    pub const fn small_max(self: Self) usize {
        return 16;
    }

    @always_inline
    pub const fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize) {
        simd_sort_small_v2::<T, K, O>(v, lo, hi, self.ord);
    }

    @always_inline
    pub const fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool {
        return simd_is_sorted_mut_vec::<T, K, 2, O>(v, lo, hi, self.ord);
    }

    @always_inline
    pub const fn partition_strict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v2::<T, K, O, 1>(v, lo, hi, piv, self.ord);
    }

    @always_inline
    pub const fn partition_nonstrict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v2::<T, K, O, 0>(v, lo, hi, piv, self.ord);
    }
}

@derive(Copy)
// `SimdSortKernel<T>` driver for 4-lane (32-bit element) vectorized base sort and partitioning.
struct SimdKernelV4<T, K, O: Copy> {
    ord: O,
}

extend<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>> SimdKernelV4<T, K, O> as SimdSortKernel<T> {
    spec fn small_max_spec() usize {
        return 32;
    }

    @always_inline
    pub const fn small_max(self: Self) usize {
        return 32;
    }

    @always_inline
    pub const fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize) {
        simd_sort_small_v4::<T, K, O>(v, lo, hi, self.ord);
    }

    @always_inline
    pub const fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool {
        return simd_is_sorted_mut_vec::<T, K, 4, O>(v, lo, hi, self.ord);
    }

    @always_inline
    pub const fn partition_strict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v4::<T, K, O, SimdPartMask32, 1>(v, lo, hi, piv, self.ord);
    }

    @always_inline
    pub const fn partition_nonstrict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v4::<T, K, O, SimdPartMask32, 0>(v, lo, hi, piv, self.ord);
    }
}

@derive(Copy)
// `SimdSortKernel<T>` driver for 16-lane (8-bit integer) vectorized bitonic base sort and partitioning.
struct SimdKernelV16Bit<T: Copy> {
    max_val: T, // padding sentinel for partial 16-byte tail lanes
}

extend<T: SimdMax> SimdKernelV16Bit<T> as SimdSortKernel<T> {
    spec fn small_max_spec() usize {
        return 64;
    }

    @always_inline
    pub const fn small_max(self: Self) usize {
        return 64;
    }

    @always_inline
    pub const fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize) {
        simd_sort_small_v8::<T>(v, lo, hi, T::max_value());
    }

    @always_inline
    pub const fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool {
        return simd_is_sorted_mut_vec::<T, T, 8, SimdIntOrder<T, 8>>(
            v,
            lo,
            hi,
            SimdIntOrder::<T, 8> { max_val: self.max_val },
        );
    }

    @always_inline
    pub const fn partition_strict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v4::<T, T, SimdIntOrder<T, 4>, SimdPartMask16, 1>(
            v,
            lo,
            hi,
            piv,
            SimdIntOrder::<T, 4> { max_val: self.max_val },
        );
    }

    @always_inline
    pub const fn partition_nonstrict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v4::<T, T, SimdIntOrder<T, 4>, SimdPartMask16, 0>(
            v,
            lo,
            hi,
            piv,
            SimdIntOrder::<T, 4> { max_val: self.max_val },
        );
    }
}

// Vectorized pattern-defeating quicksort (`simd_pdq`) over `v[lo0..hi0]` parameterized by `SimdSortKernel`.
// Dispatches small ranges to SIMD sorting networks, partitions large ranges via vectorized block
// partitioning, handles equal-pivot runs via `has_pred0`, and falls back to heapsort when `limit0 == 0`.
fn simd_pdq<T: Ord + Copy, S: SimdSortKernel<T>>(
    v: []mut T,
    lo0: usize,
    hi0: usize,
    kern: S,
    has_pred0: bool,
    pred0: usize,
    limit0: u32,
)
    requires lo0 <= hi0 && hi0 <= v.len()
    requires !has_pred0 || pred0 < lo0
    requires cell_free::<T>() && has_pred0 ==> elem_le_range::<T, OrdLess<T>>(
        v.view(),
        pred0 as int,
        lo0 as int,
        hi0 as int,
    )
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo0 as int, hi0 as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() ==> seq_sorted_range::<T, OrdLess<T>>(v.view(), lo0 as int, hi0 as int)
    decreases hi0 as int - lo0 as int
    panics if true
{
    let less = OrdLess::<T> {};
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo0 as int, hi0 as int);
    seq_sorted_range_small::<T, OrdLess<T>>(s0, lo0 as int, lo0 as int);
    seq_sorted_range_small::<T, OrdLess<T>>(s0, hi0 as int, hi0 as int);
    range_le_empty::<T, OrdLess<T>>(s0, lo0 as int, lo0 as int, lo0 as int, hi0 as int);
    range_le_empty::<T, OrdLess<T>>(s0, lo0 as int, hi0 as int, hi0 as int, hi0 as int);
    let mut lo = lo0;
    let mut hi = hi0;
    let mut has_pred = has_pred0;
    let mut pred = pred0;
    let mut limit = limit0;
    let mut was_balanced = true;
    let small_max = kern.small_max();
    while lo < hi
        invariant lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= v.len()
        invariant !has_pred || pred < lo
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo0 as int, hi0 as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() ==> seq_sorted_range::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int)
        invariant cell_free::<T>() ==> seq_sorted_range::<T, OrdLess<T>>(v.view(), hi as int, hi0 as int)
        invariant cell_free::<T>() ==> range_le::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, lo as int, hi0 as int)
        invariant cell_free::<T>() ==> range_le::<T, OrdLess<T>>(v.view(), lo0 as int, hi as int, hi as int, hi0 as int)
        invariant cell_free::<T>() && has_pred ==> elem_le_range::<T, OrdLess<T>>(
            v.view(),
            pred as int,
            lo as int,
            hi as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= small_max {
            ghost let sb = v.view();
            kern.sort_small(v, lo, hi);
            pdq_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
            return;
        }
        if limit == 0 {
            ghost let sb = v.view();
            pdq_heapsort(v, lo, hi, less);
            pdq_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
            return;
        }
        if !was_balanced {
            ghost let sb = v.view();
            sort_break_patterns(v, lo, hi);
            pdq_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            limit -= 1;
        }
        let (pi0, swaps) = sort_choose_pivot(v, lo, hi, less);
        let mut pi = pi0;
        let mut likely_sorted = swaps == 0;
        if swaps >= SORT_PIVOT_SWAPS_MAX {
            ghost let sb = v.view();
            seq_reverse_slice(v, lo, hi);
            seq_eq_outside_from_take_skip(v.view(), sb, lo as int, hi as int);
            pdq_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            pi = lo + (hi - 1 - pi0);
            likely_sorted = true;
        }
        if was_balanced && likely_sorted {
            if kern.is_sorted_range(v, lo, hi) {
                pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
                return;
            }
            if n >= SORT_NINTHER_MIN {
                ghost let sb = v.view();
                let done = sort_partial_insertion(v, lo, hi, less);
                pdq_keep_cf::<T, OrdLess<T>>(
                    v.view(),
                    sb,
                    s0,
                    lo0 as int,
                    lo as int,
                    hi as int,
                    hi0 as int,
                    has_pred,
                    pred as int,
                );
                if done {
                    pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
                    return;
                }
            }
        }
        if has_pred && !less.lt(&unsafe v.ptr[pred], &unsafe v.ptr[pi]) {
            ghost let sb = v.view();
            let k = simd_kernel_partition_equal(kern, v, lo, hi, pi);
            pdq_eq_step_cf::<T, OrdLess<T>>(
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
        let mid = simd_kernel_partition_by(kern, v, lo, hi, pi);
        pdq_keep_cf::<T, OrdLess<T>>(
            v.view(),
            sb_part,
            s0,
            lo0 as int,
            lo as int,
            hi as int,
            hi0 as int,
            has_pred,
            pred as int,
        );
        let left_n = mid - lo;
        let right_n = hi - mid - 1;
        was_balanced = left_n.min(right_n) >= n / 8;
        if left_n < right_n {
            ghost let sb_rec = v.view();
            if has_pred {
                elem_le_sub_cf::<T, OrdLess<T>>(v.view(), pred as int, lo as int, mid as int, hi as int);
            }
            simd_pdq(v, lo, mid, kern, has_pred, pred, limit);
            pdq_left_cf::<T, OrdLess<T>>(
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
            simd_pdq(v, mid + 1, hi, kern, true, mid, limit);
            pdq_right_cf::<T, OrdLess<T>>(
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
    seq_sorted_range_small::<T, OrdLess<T>>(v.view(), lo as int, hi as int);
    pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
}

fn simd_sort_with<T: Ord + Copy, S: SimdSortKernel<T>>(v: []mut T, kern: S)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if true
{
    let n = v.len();
    if n < 2 {
        seq_perm_refl(v.view());
        seq_sorted_range_small::<T, OrdLess<T>>(v.view(), 0, n as int);
        seq_sorted_range_to_ord::<T>(v.view());
        return;
    }
    if n <= kern.small_max() {
        kern.sort_small(v, 0, n);
        seq_sorted_range_to_ord::<T>(v.view());
        return;
    }
    let limit = 64 - (n as u64).leading_zeros() as u32;
    simd_pdq(v, 0, n, kern, false, 0, limit);
    seq_sorted_range_to_ord::<T>(v.view());
}

fn simd_select_with<T: Ord + Copy, S: SimdSortKernel<T>>(v: []mut T, k: usize, kern: S)
    requires k < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures forall a in 0..k as int { !T::less(&v.view()[k as int], &v.view()[a]) }
    ensures forall b in k as int + 1..v.view().len() as int { !T::less(&v.view()[b], &v.view()[k as int]) }
    panics if true
{
    let less = OrdLess::<T> {};
    ghost let s0 = v.view();
    let n0 = v.len();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, 0, n0 as int);
    range_le_empty::<T, OrdLess<T>>(s0, 0, 0, 0, n0 as int);
    range_le_empty::<T, OrdLess<T>>(s0, 0, n0 as int, n0 as int, n0 as int);
    let mut lo: usize = 0;
    let mut hi = n0;
    let mut has_pred = false;
    let mut pred: usize = 0;
    let mut limit = 64 - (n0 as u64).leading_zeros() as u32;
    let small_max = kern.small_max();
    while lo < hi
        invariant lo <= k && k < hi && hi <= n0 && n0 == v.len()
        invariant !has_pred || pred < lo
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, 0, n0 as int)
        invariant cell_free::<T>() ==> range_le::<T, OrdLess<T>>(v.view(), 0, lo as int, lo as int, hi as int)
        invariant cell_free::<T>() ==> range_le::<T, OrdLess<T>>(v.view(), lo as int, hi as int, hi as int, n0 as int)
        invariant cell_free::<T>() && has_pred ==> elem_le_range::<T, OrdLess<T>>(
            v.view(),
            pred as int,
            lo as int,
            hi as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= small_max {
            ghost let sb = v.view();
            kern.sort_small(v, lo, hi);
            select_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                0,
                lo as int,
                hi as int,
                n0 as int,
                lo as int,
                hi as int,
                has_pred,
                pred as int,
            );
            select_finish_sorted_cf::<T, OrdLess<T>>(less, v.view(), 0, lo as int, k as int, hi as int, n0 as int);
            seq_partitioned_ord::<T>(v.view(), k as int);
            return;
        }
        if limit == 0 {
            ghost let sb = v.view();
            select_mom(v, lo, hi, k, less);
            select_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                0,
                lo as int,
                hi as int,
                n0 as int,
                lo as int,
                hi as int,
                has_pred,
                pred as int,
            );
            select_widen_cf::<T, OrdLess<T>>(v.view(), 0, lo as int, k as int, hi as int, n0 as int);
            seq_partitioned_ord::<T>(v.view(), k as int);
            return;
        }
        let (pi, _) = sort_choose_pivot(v, lo, hi, less);
        if has_pred && !less.lt(&unsafe v.ptr[pred], &unsafe v.ptr[pi]) {
            ghost let sb = v.view();
            let eq = simd_kernel_partition_equal(kern, v, lo, hi, pi);
            select_eq_step_cf::<T, OrdLess<T>>(
                less,
                v.view(),
                sb,
                s0,
                lo as int,
                (lo + eq) as int,
                hi as int,
                n0 as int,
                pred as int,
            );
            if k < lo + eq {
                select_widen_cf::<T, OrdLess<T>>(v.view(), 0, lo as int, k as int, hi as int, n0 as int);
                seq_partitioned_ord::<T>(v.view(), k as int);
                return;
            }
            lo += eq;
            continue;
        }
        ghost let sb_part = v.view();
        let mid = simd_kernel_partition_by(kern, v, lo, hi, pi);
        select_keep_cf::<T, OrdLess<T>>(
            v.view(),
            sb_part,
            s0,
            0,
            lo as int,
            hi as int,
            n0 as int,
            lo as int,
            hi as int,
            has_pred,
            pred as int,
        );
        if (mid - lo).min(hi - mid - 1) < n / 8 {
            limit -= 1;
        }
        if k == mid {
            select_finish_piv_cf::<T, OrdLess<T>>(less, v.view(), 0, lo as int, mid as int, hi as int, n0 as int);
            seq_partitioned_ord::<T>(v.view(), k as int);
            return;
        }
        if k < mid {
            select_narrow_left_cf::<T, OrdLess<T>>(
                less,
                v.view(),
                0,
                lo as int,
                mid as int,
                hi as int,
                n0 as int,
                has_pred,
                pred as int,
            );
            hi = mid;
        } else {
            select_narrow_right_cf::<T, OrdLess<T>>(less, v.view(), 0, lo as int, mid as int, hi as int, n0 as int);
            has_pred = true;
            pred = mid;
            lo = mid + 1;
        }
    }
}

@always_inline
const fn simd_is_sorted_bridge<T: Ord, E: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<E, K, N>>(
    v: []T,
    ord: O,
) bool
    requires sizeof(T) == sizeof(E) && type_info::<T>().kind == type_info::<E>().kind && (type_info::<E>().kind == TypeTag::Int || type_info::<
        E
    >().kind == TypeTag::Uint || type_info::<E>().kind == TypeTag::Float) && type_info::<T>().name.len() <= 3 && type_info::<
        E
    >().name.len() <= 3
    ensures |r| r == seq_sorted(v.view())
    panics if false
{
    let ve = unsafe Slice::<E> { ptr: v.ptr as *const E, len: v.len };
    seq_sorted_range_eq_ord::<E>(ve.view());
    return simd_is_sorted_vec::<E, K, N, O>(ve, 0, ve.len, ord);
}

@always_inline
pub(package) const fn simd_is_sorted_dispatch<T: Ord>(v: []T) (bool, bool)
    ensures |r| r.0 ==> r.1 == seq_sorted(v.view())
    panics if false
{
    let ti = type_info::<T>();
    if ti.name.len() > 3 {
        return (false, false);
    }
    let k = ti.kind;
    let sz = sizeof(T);
    if k == TypeTag::Int {
        if sz == 4 {
            return (
                true,
                simd_is_sorted_bridge::<T, i32, i32, 4, SimdIntOrder<i32, 4>>(
                    v,
                    SimdIntOrder::<i32, 4> { max_val: i32::MAX },
                )
            );
        }
        if sz == 8 {
            return (
                true,
                simd_is_sorted_bridge::<T, i64, i64, 2, SimdIntOrder<i64, 2>>(
                    v,
                    SimdIntOrder::<i64, 2> { max_val: i64::MAX },
                )
            );
        }
        if sz == 2 {
            return (
                true,
                simd_is_sorted_bridge::<T, i16, i16, 8, SimdIntOrder<i16, 8>>(
                    v,
                    SimdIntOrder::<i16, 8> { max_val: i16::MAX },
                )
            );
        }
        if sz == 1 {
            return (
                true,
                simd_is_sorted_bridge::<T, i8, i8, 16, SimdIntOrder<i8, 16>>(
                    v,
                    SimdIntOrder::<i8, 16> { max_val: i8::MAX },
                )
            );
        }
    } else if k == TypeTag::Uint {
        if sz == 4 {
            return (
                true,
                simd_is_sorted_bridge::<T, u32, u32, 4, SimdIntOrder<u32, 4>>(
                    v,
                    SimdIntOrder::<u32, 4> { max_val: u32::MAX },
                )
            );
        }
        if sz == 8 {
            return (
                true,
                simd_is_sorted_bridge::<T, u64, u64, 2, SimdIntOrder<u64, 2>>(
                    v,
                    SimdIntOrder::<u64, 2> { max_val: u64::MAX },
                )
            );
        }
        if sz == 2 {
            return (
                true,
                simd_is_sorted_bridge::<T, u16, u16, 8, SimdIntOrder<u16, 8>>(
                    v,
                    SimdIntOrder::<u16, 8> { max_val: u16::MAX },
                )
            );
        }
        if sz == 1 {
            return (
                true,
                simd_is_sorted_bridge::<T, u8, u8, 16, SimdIntOrder<u8, 16>>(
                    v,
                    SimdIntOrder::<u8, 16> { max_val: u8::MAX },
                )
            );
        }
    } else if k == TypeTag::Float {
        if sz == 4 {
            return (true, simd_is_sorted_bridge::<T, f32, u32, 4, SimdF32Order>(v, SimdF32Order {}));
        }
        if sz == 8 {
            return (true, simd_is_sorted_bridge::<T, f64, u64, 2, SimdF64Order>(v, SimdF64Order {}));
        }
    }
    return (false, false);
}

@always_inline
pub(package) const fn simd_is_sorted_mut_dispatch<T: Ord>(v: []mut T) (bool, bool)
    ensures |r| v.view() == old(v.view()) && (r.0 ==> r.1 == seq_sorted(v.view()))
    panics if false
{
    return simd_is_sorted_dispatch(unsafe Slice::<T> { ptr: v.ptr, len: v.len });
}

@always_inline
fn simd_sort_bridge<T: Ord, E: Ord + Copy, S: SimdSortKernel<E>>(v: []mut T, kern: S)
    requires sizeof(T) == sizeof(E) && type_info::<T>().kind == type_info::<E>().kind && (type_info::<E>().kind == TypeTag::Int || type_info::<
        E
    >().kind == TypeTag::Uint || type_info::<E>().kind == TypeTag::Float) && type_info::<T>().name.len() <= 3 && type_info::<
        E
    >().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if true
{
    let ve = unsafe SliceMut::<E> { ptr: v.ptr as *mut E, len: v.len };
    simd_sort_with::<E, S>(ve, kern);
}

@always_inline
const fn simd_sort_u8_bridge<T: Ord>(v: []mut T)
    requires sizeof(T) == 1 && type_info::<T>().kind == TypeTag::Uint && type_info::<T>().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    let ve = unsafe SliceMut::<u8> { ptr: v.ptr as *mut u8, len: v.len };
    simd_sort_count_u8(ve);
}

@always_inline
const fn simd_sort_i8_bridge<T: Ord>(v: []mut T)
    requires sizeof(T) == 1 && type_info::<T>().kind == TypeTag::Int && type_info::<T>().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    let ve = unsafe SliceMut::<i8> { ptr: v.ptr as *mut i8, len: v.len };
    simd_sort_count_i8(ve);
}

@always_inline
pub(package) fn simd_sort_dispatch<T: Ord>(v: []mut T) bool
    ensures v.view().len() == old(v.view()).len()
    ensures |handled| handled ==> seq_perm(v.view(), old(v.view())) && seq_sorted(v.view())
    ensures |handled| !handled ==> v.view() == old(v.view())
    panics if true
{
    let ti = type_info::<T>();
    if ti.name.len() > 3 {
        return false;
    }
    let k = ti.kind;
    let sz = sizeof(T);
    if k == TypeTag::Int {
        if sz == 4 {
            simd_sort_bridge::<T, i32, SimdKernelV4<i32, i32, SimdIntOrder<i32, 4>>>(
                v,
                SimdKernelV4::<i32, i32, SimdIntOrder<i32, 4>> { ord: SimdIntOrder::<i32, 4> { max_val: i32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_sort_bridge::<T, i64, SimdKernelV2<i64, i64, SimdIntOrder<i64, 2>>>(
                v,
                SimdKernelV2::<i64, i64, SimdIntOrder<i64, 2>> { ord: SimdIntOrder::<i64, 2> { max_val: i64::MAX } },
            );
            return true;
        }
        if sz == 2 {
            simd_sort_bridge::<T, i16, SimdKernelV16Bit<i16>>(v, SimdKernelV16Bit::<i16> { max_val: i16::MAX });
            return true;
        }
        if sz == 1 {
            simd_sort_i8_bridge::<T>(v);
            return true;
        }
    } else if k == TypeTag::Uint {
        if sz == 4 {
            simd_sort_bridge::<T, u32, SimdKernelV4<u32, u32, SimdIntOrder<u32, 4>>>(
                v,
                SimdKernelV4::<u32, u32, SimdIntOrder<u32, 4>> { ord: SimdIntOrder::<u32, 4> { max_val: u32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_sort_bridge::<T, u64, SimdKernelV2<u64, u64, SimdIntOrder<u64, 2>>>(
                v,
                SimdKernelV2::<u64, u64, SimdIntOrder<u64, 2>> { ord: SimdIntOrder::<u64, 2> { max_val: u64::MAX } },
            );
            return true;
        }
        if sz == 2 {
            simd_sort_bridge::<T, u16, SimdKernelV16Bit<u16>>(v, SimdKernelV16Bit::<u16> { max_val: u16::MAX });
            return true;
        }
        if sz == 1 {
            simd_sort_u8_bridge::<T>(v);
            return true;
        }
    } else if k == TypeTag::Float {
        if sz == 4 {
            simd_sort_bridge::<T, f32, SimdKernelV4<f32, u32, SimdF32Order>>(
                v,
                SimdKernelV4::<f32, u32, SimdF32Order> { ord: SimdF32Order {} },
            );
            return true;
        }
        if sz == 8 {
            simd_sort_bridge::<T, f64, SimdKernelV2<f64, u64, SimdF64Order>>(
                v,
                SimdKernelV2::<f64, u64, SimdF64Order> { ord: SimdF64Order {} },
            );
            return true;
        }
    }
    return false;
}

@always_inline
fn simd_select_bridge<T: Ord, E: Ord + Copy, S: SimdSortKernel<E>>(v: []mut T, k: usize, kern: S)
    requires k < v.len() && sizeof(T) == sizeof(E) && type_info::<T>().kind == type_info::<E>().kind && (type_info::<E>().kind == TypeTag::Int || type_info::<
        E
    >().kind == TypeTag::Uint || type_info::<E>().kind == TypeTag::Float) && type_info::<T>().name.len() <= 3 && type_info::<
        E
    >().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures forall a in 0..k as int { !T::less(&v.view()[k as int], &v.view()[a]) }
    ensures forall b in k as int + 1..v.view().len() as int { !T::less(&v.view()[b], &v.view()[k as int]) }
    panics if true
{
    let ve = unsafe SliceMut::<E> { ptr: v.ptr as *mut E, len: v.len };
    simd_select_with::<E, S>(ve, k, kern);
}

@always_inline
pub(package) fn simd_select_dispatch<T: Ord>(v: []mut T, k: usize) bool
    requires k < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures |handled| handled ==> seq_perm(v.view(), old(v.view())) && forall a in 0..k as int {
        !T::less(&v.view()[k as int], &v.view()[a])
    } && forall b in k as int + 1..v.view().len() as int { !T::less(&v.view()[b], &v.view()[k as int]) }
    ensures |handled| !handled ==> v.view() == old(v.view())
    panics if true
{
    let ti = type_info::<T>();
    if ti.name.len() > 3 {
        return false;
    }
    let tag = ti.kind;
    let sz = sizeof(T);
    if tag == TypeTag::Int {
        if sz == 4 {
            simd_select_bridge::<T, i32, SimdKernelV4<i32, i32, SimdIntOrder<i32, 4>>>(
                v,
                k,
                SimdKernelV4::<i32, i32, SimdIntOrder<i32, 4>> { ord: SimdIntOrder::<i32, 4> { max_val: i32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_select_bridge::<T, i64, SimdKernelV2<i64, i64, SimdIntOrder<i64, 2>>>(
                v,
                k,
                SimdKernelV2::<i64, i64, SimdIntOrder<i64, 2>> { ord: SimdIntOrder::<i64, 2> { max_val: i64::MAX } },
            );
            return true;
        }
        if sz == 2 {
            simd_select_bridge::<T, i16, SimdKernelV16Bit<i16>>(v, k, SimdKernelV16Bit::<i16> { max_val: i16::MAX });
            return true;
        }
        if sz == 1 {
            simd_sort_i8_bridge::<T>(v);

            assert forall a in 0..k as int { !T::less(&v.view()[k as int], &v.view()[a]) } && forall b in k as int + 1..v.view().len() as int {
                !T::less(&v.view()[b], &v.view()[k as int])
            } by {
                seq_sorted_range_from_less::<T, OrdLess<T>>(v.view(), 0, v.view().len());
                partitioned_from_sorted::<T, OrdLess<T>>(OrdLess::<T> {}, v.view(), 0, k as int, v.view().len());
                seq_partitioned_ord::<T>(v.view(), k as int);
            };
            return true;
        }
    } else if tag == TypeTag::Uint {
        if sz == 4 {
            simd_select_bridge::<T, u32, SimdKernelV4<u32, u32, SimdIntOrder<u32, 4>>>(
                v,
                k,
                SimdKernelV4::<u32, u32, SimdIntOrder<u32, 4>> { ord: SimdIntOrder::<u32, 4> { max_val: u32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_select_bridge::<T, u64, SimdKernelV2<u64, u64, SimdIntOrder<u64, 2>>>(
                v,
                k,
                SimdKernelV2::<u64, u64, SimdIntOrder<u64, 2>> { ord: SimdIntOrder::<u64, 2> { max_val: u64::MAX } },
            );
            return true;
        }
        if sz == 2 {
            simd_select_bridge::<T, u16, SimdKernelV16Bit<u16>>(v, k, SimdKernelV16Bit::<u16> { max_val: u16::MAX });
            return true;
        }
        if sz == 1 {
            simd_sort_u8_bridge::<T>(v);

            assert forall a in 0..k as int { !T::less(&v.view()[k as int], &v.view()[a]) } && forall b in k as int + 1..v.view().len() as int {
                !T::less(&v.view()[b], &v.view()[k as int])
            } by {
                seq_sorted_range_from_less::<T, OrdLess<T>>(v.view(), 0, v.view().len());
                partitioned_from_sorted::<T, OrdLess<T>>(OrdLess::<T> {}, v.view(), 0, k as int, v.view().len());
                seq_partitioned_ord::<T>(v.view(), k as int);
            };
            return true;
        }
    } else if tag == TypeTag::Float {
        if sz == 4 {
            simd_select_bridge::<T, f32, SimdKernelV4<f32, u32, SimdF32Order>>(
                v,
                k,
                SimdKernelV4::<f32, u32, SimdF32Order> { ord: SimdF32Order {} },
            );
            return true;
        }
        if sz == 8 {
            simd_select_bridge::<T, f64, SimdKernelV2<f64, u64, SimdF64Order>>(
                v,
                k,
                SimdKernelV2::<f64, u64, SimdF64Order> { ord: SimdF64Order {} },
            );
            return true;
        }
    }
    return false;
}
