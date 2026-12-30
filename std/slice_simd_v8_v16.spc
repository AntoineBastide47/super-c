// SIMD 8/16-lane bitonic sort and byte counting sort.
import std::spec::seq as *;

lemma seq_bitonic_at_rev<K: Ord>(r: Seq<K>, s: Seq<K>, t: K)
    requires seq_is_rev(r, s) && seq_bitonic_at(s, t)
    ensures seq_bitonic_at(r, t)
{
    let n = s.len() as int;
    let p0 = bit_p(s, t);
    let q0 = bit_q(s, t);
    let inner0 = bit_in(s, t);
    let rp = n - q0;
    let rq = n - p0;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant inner0 ==> forall i in 0..k { K::less(&r[i], &t) == (rp <= i && i < rq) }
        invariant !inner0 ==> forall i in 0..k { K::less(&r[i], &t) == (i < rp || rq <= i) }
        decreases n - k
    {
        assert r[k] == s[n - 1 - k] by {};
        k += 1;
    }
    seq_bitonic_canon(r, t, rp, rq, inner0);
}

lemma seq_bitonic_up_to_rev<K: SimdMax>(r: Seq<K>, s: Seq<K>)
    requires seq_is_rev(r, s)
    requires seq_bitonic_up_to(s, s.len())
    ensures seq_bitonic_up_to(r, r.len())
{
    let n = s.len() as int;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant seq_bitonic_up_to(r, k as nat)
        decreases n - k
    {
        assert r[k] == s[n - 1 - k] by {};
        seq_bitonic_up_to_get(s, s.len(), n - 1 - k);
        seq_bitonic_at_rev(r, s, r[k]);
        k += 1;
    }
}

lemma seq_is_rev_4<K>(r: Seq<K>, s: Seq<K>)
    requires r.len() == 4 && s.len() == 4
    requires r[0] == s[3] && r[1] == s[2] && r[2] == s[1] && r[3] == s[0]
    ensures seq_is_rev(r, s)
{
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { r[q] == s[3 - q] }
        decreases 4 - k
    {
        if k == 0 {
            assert r[0] == s[3] by {};
        } else if k == 1 {
            assert r[1] == s[2] by {};
        } else if k == 2 {
            assert r[2] == s[1] by {};
        } else {
            assert r[3] == s[0] by {};
        }
        k += 1;
    }
}

lemma seq_cx_pair_4<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == 4 && b.len() == 4 && lo.len() == 4 && hi.len() == 4
    requires lo[0] == if K::less(&a[0], &b[0]) {
        a[0]
    } else {
        b[0]
    }
    requires hi[0] == if K::less(&b[0], &a[0]) {
        a[0]
    } else {
        b[0]
    }
    requires lo[1] == if K::less(&a[1], &b[1]) {
        a[1]
    } else {
        b[1]
    }
    requires hi[1] == if K::less(&b[1], &a[1]) {
        a[1]
    } else {
        b[1]
    }
    requires lo[2] == if K::less(&a[2], &b[2]) {
        a[2]
    } else {
        b[2]
    }
    requires hi[2] == if K::less(&b[2], &a[2]) {
        a[2]
    } else {
        b[2]
    }
    requires lo[3] == if K::less(&a[3], &b[3]) {
        a[3]
    } else {
        b[3]
    }
    requires hi[3] == if K::less(&b[3], &a[3]) {
        a[3]
    } else {
        b[3]
    }
    ensures seq_cx_pair(a, b, lo, hi)
{
    cx2_pair_ok(a[0], b[0], lo[0], hi[0]);
    cx2_pair_ok(a[1], b[1], lo[1], hi[1]);
    cx2_pair_ok(a[2], b[2], lo[2], hi[2]);
    cx2_pair_ok(a[3], b[3], lo[3], hi[3]);
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k {
            lo[q] == a[q] && hi[q] == b[q] && !K::less(&b[q], &a[q]) || lo[q] == b[q] && hi[q] == a[q] && !K::less(
                &a[q],
                &b[q],
            )
        }
        decreases 4 - k
    {
        if k == 0 {
            if !K::less(&a[0], &b[0]) {
                assert lo[0] == b[0] && hi[0] == a[0] by {};
            } else {
                assert lo[0] == a[0] && hi[0] == b[0] && !K::less(&b[0], &a[0]) by {};
            }
        } else if k == 1 {
            if !K::less(&a[1], &b[1]) {
                assert lo[1] == b[1] && hi[1] == a[1] by {};
            } else {
                assert lo[1] == a[1] && hi[1] == b[1] && !K::less(&b[1], &a[1]) by {};
            }
        } else if k == 2 {
            if !K::less(&a[2], &b[2]) {
                assert lo[2] == b[2] && hi[2] == a[2] by {};
            } else {
                assert lo[2] == a[2] && hi[2] == b[2] && !K::less(&b[2], &a[2]) by {};
            }
        } else {
            if !K::less(&a[3], &b[3]) {
                assert lo[3] == b[3] && hi[3] == a[3] by {};
            } else {
                assert lo[3] == a[3] && hi[3] == b[3] && !K::less(&b[3], &a[3]) by {};
            }
        }
        k += 1;
    }
}

spec fn seq_half_part4<K: Ord>(s: Seq<K>) bool {
    return s.len() == 4 && !K::less(&s[2], &s[0]) && !K::less(&s[3], &s[0]) && !K::less(&s[2], &s[1]) && !K::less(
        &s[3],
        &s[1],
    );
}

lemma bitonic_clean4_s2<K: SimdMax>(a: Seq<K>, b: Seq<K>)
    requires a.len() == 4 && b.len() == 4
    requires seq_bitonic_up_to(a, 4)
    requires b[0] == if K::less(&a[0], &a[2]) {
        a[0]
    } else {
        a[2]
    }
    requires b[2] == if K::less(&a[2], &a[0]) {
        a[0]
    } else {
        a[2]
    }
    requires b[1] == if K::less(&a[1], &a[3]) {
        a[1]
    } else {
        a[3]
    }
    requires b[3] == if K::less(&a[3], &a[1]) {
        a[1]
    } else {
        a[3]
    }
    ensures seq_half_part4(b)
    ensures seq_perm(b, a)
{
    let a0 = Seq::<K>::empty().push(a[0]).push(a[1]);
    let a1 = Seq::<K>::empty().push(a[2]).push(a[3]);
    let lo = Seq::<K>::empty().push(b[0]).push(b[1]);
    let hi = Seq::<K>::empty().push(b[2]).push(b[3]);
    let aa = a0.concat(a1);
    let bb = lo.concat(hi);
    assert a[0] == aa[0] && a[1] == aa[1] && a[2] == aa[2] && a[3] == aa[3] by {};
    assert b[0] == bb[0] && b[1] == bb[1] && b[2] == bb[2] && b[3] == bb[3] by {};
    assert a == aa by {};
    assert b == bb by {};
    seq_bitonic_up_to_eq(a, aa, 4);
    cx2_pair_ok(a[0], a[2], b[0], b[2]);
    cx2_pair_ok(a[1], a[3], b[1], b[3]);
    assert seq_cx_pair(a0, a1, lo, hi) by {};
    bitonic_half_clean_up_to(a0, a1, lo, hi);
    seq_eq_sorted_perm_only(bb, a, aa);
    seq_perm_sym(bb, a);
    seq_eq_sorted_perm_only(a, b, bb);
    seq_perm_sym(a, b);
}

lemma seq_cat2_direct_match<T>(a: Seq<T>, b: Seq<T>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires forall q in 0..a.len() { q < lim ==> a[q] == s[base + q] }
    requires forall q in 0..b.len() { q < lim - a.len() as int ==> b[q] == s[base + a.len() as int + q] }
    ensures forall q in 0..a.concat(b).len() { q < lim ==> a.concat(b)[q] == s[base + q] }
{
    let c = a.concat(b);
    let la = a.len() as int;
    let lc = c.len() as int;
    let mut k: int = 0;
    while k < lc
        invariant 0 <= k && k <= lc
        invariant forall q in 0..k { q < lim ==> c[q] == s[base + q] }
        decreases lc - k
    {
        if k < lim {
            if k < la {
                assert c[k] == a[k] by {};
            } else {
                assert c[k] == b[k - la] by {};
            }
        }
        k += 1;
    }
}

lemma seq_cat4_direct_match<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>, d: Seq<T>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires forall q in 0..a.len() { q < lim ==> a[q] == s[base + q] }
    requires forall q in 0..b.len() { q < lim - a.len() as int ==> b[q] == s[base + a.len() as int + q] }
    requires forall q in 0..c.len() {
        q < lim - (a.len() + b.len()) as int ==> c[q] == s[base + (a.len() + b.len()) as int + q]
    }
    requires forall q in 0..d.len() {
        q < lim - (a.len() + b.len() + c.len()) as int ==> d[q] == s[base + (a.len() + b.len() + c.len()) as int + q]
    }
    ensures forall q in 0..a.concat(b).concat(c.concat(d)).len() {
        q < lim ==> a.concat(b).concat(c.concat(d))[q] == s[base + q]
    }
{
    seq_cat2_direct_match(a, b, s, base, lim);
    seq_cat2_direct_match(c, d, s, base + (a.len() + b.len()) as int, lim - (a.len() + b.len()) as int);
    seq_cat2_direct_match(a.concat(b), c.concat(d), s, base, lim);
}

lemma seq_eq_outside_preserve_match<T>(
    sv: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    mod_lo: int,
    mod_hi: int,
    base: int,
    lim: int,
)
    requires seq_eq_outside(s2, s1, mod_lo, mod_hi)
    requires 0 <= base && base + sv.len() as int <= mod_lo && base + lim <= s1.len()
    requires forall q in 0..sv.len() { q < lim ==> sv[q] == s1[base + q] }
    ensures forall q in 0..sv.len() { q < lim ==> sv[q] == s2[base + q] }
{
    let n = sv.len() as int;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { q < lim ==> sv[q] == s2[base + q] }
        decreases n - k
    {
        if k < lim {
            seq_eq_outside_at(s2, s1, mod_lo, mod_hi, base + k);
        }
        k += 1;
    }
}

lemma simd_sort_finish_padded_direct<T: SimdMax>(
    s0: Seq<T>,
    s1: Seq<T>,
    lo: int,
    hi: int,
    padded: Seq<T>,
    sorted_k: Seq<T>,
    max_val: T,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    requires max_val == T::max_spec()
    requires hi - lo <= padded.len() && sorted_k.len() == padded.len()
    requires seq_perm(sorted_k, padded) && seq_sorted(sorted_k)
    requires forall q in 0..padded.len() { q < hi - lo ==> padded[q] == s0[lo + q] }
    requires forall q in 0..padded.len() { hi - lo <= q ==> padded[q] == max_val }
    requires forall q in 0..sorted_k.len() { q < hi - lo ==> sorted_k[q] == s1[lo + q] }
    ensures seq_eq_outside(s1, s0, lo, hi)
    ensures seq_perm(s1, s0)
    ensures seq_sorted_range::<T, OrdLess<T>>(s1, lo, hi)
{
    let n = hi - lo;
    let orig_t = s0.subrange(lo, hi);
    let out_t = s1.subrange(lo, hi);
    let orig_k = padded.take(n);
    let sorted_n = sorted_k.take(n);
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            orig_k[q] == orig_t[q] && !T::less(&max_val, &orig_k[q]) && sorted_n[q] == out_t[q]
        }
        decreases n - k
    {
        assert orig_k[k] == padded[k] && sorted_n[k] == sorted_k[k] && orig_t[k] == s0[lo + k] && out_t[k] == s1[lo + k] by {};
        T::max_is_top(orig_t[k], max_val);
        k += 1;
    }
    assert orig_t == orig_k by {};
    assert out_t == sorted_n by {};
    assert forall q in n..padded.len() as int { padded[q] == max_val } by {};
    seq_sorted_unpad(orig_k, padded, sorted_k, max_val);
    seq_eq_sorted_perm(out_t, sorted_n, orig_t, orig_k);
    seq_subrange_replace_perm_sorted(s0, s1, lo, hi);
}

lemma simd_rev8<K: SimdElement>(br: Simd<K, 8>, b: Simd<K, 8>)
    requires br[0] == b[7] && br[1] == b[6] && br[2] == b[5] && br[3] == b[4] && br[4] == b[3] && br[5] == b[2] && br[6] == b[1] && br[7] == b[0]
    ensures seq_is_rev(simd_seq(br), simd_seq(b))
{
    simd_seq_props(b);
    simd_seq_props(br);
    let sb = simd_seq(b);
    let sbr = simd_seq(br);

    assert sbr[0] == sb[7] && sbr[1] == sb[6] && sbr[2] == sb[5] && sbr[3] == sb[4] && sbr[4] == sb[3] && sbr[5] == sb[2] && sbr[6] == sb[1] && sbr[7] == sb[0] by {};
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k { sbr[q] == sb[7 - q] }
        decreases 8 - k
    {
        if k == 0 {
            assert sbr[0] == sb[7] by {};
        } else if k == 1 {
            assert sbr[1] == sb[6] by {};
        } else if k == 2 {
            assert sbr[2] == sb[5] by {};
        } else if k == 3 {
            assert sbr[3] == sb[4] by {};
        } else if k == 4 {
            assert sbr[4] == sb[3] by {};
        } else if k == 5 {
            assert sbr[5] == sb[2] by {};
        } else if k == 6 {
            assert sbr[6] == sb[1] by {};
        } else {
            assert sbr[7] == sb[0] by {};
        }
        k += 1;
    }
}

lemma simd_v8_direct_match<T: SimdElement>(v: Simd<T, 8>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires 0 < lim ==> v[0] == s[base]
    requires 1 < lim ==> v[1] == s[base + 1]
    requires 2 < lim ==> v[2] == s[base + 2]
    requires 3 < lim ==> v[3] == s[base + 3]
    requires 4 < lim ==> v[4] == s[base + 4]
    requires 5 < lim ==> v[5] == s[base + 5]
    requires 6 < lim ==> v[6] == s[base + 6]
    requires 7 < lim ==> v[7] == s[base + 7]
    ensures simd_seq(v).len() == 8
    ensures forall q in 0..simd_seq(v).len() { q < lim ==> simd_seq(v)[q] == s[base + q] }
{
    simd_seq_props(v);
    let sv = simd_seq(v);

    assert sv[0] == v[0] && sv[1] == v[1] && sv[2] == v[2] && sv[3] == v[3] && sv[4] == v[4] && sv[5] == v[5] && sv[6] == v[6] && sv[7] == v[7] by {};
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k { q < lim ==> sv[q] == s[base + q] }
        decreases 8 - k
    {
        if k == 0 {
            assert 0 < lim ==> sv[0] == s[base] by {};
        } else if k == 1 {
            assert 1 < lim ==> sv[1] == s[base + 1] by {};
        } else if k == 2 {
            assert 2 < lim ==> sv[2] == s[base + 2] by {};
        } else if k == 3 {
            assert 3 < lim ==> sv[3] == s[base + 3] by {};
        } else if k == 4 {
            assert 4 < lim ==> sv[4] == s[base + 4] by {};
        } else if k == 5 {
            assert 5 < lim ==> sv[5] == s[base + 5] by {};
        } else if k == 6 {
            assert 6 < lim ==> sv[6] == s[base + 6] by {};
        } else {
            assert 7 < lim ==> sv[7] == s[base + 7] by {};
        }
        k += 1;
    }
}

lemma simd_v8_pad_match<K: SimdElement>(v: Simd<K, 8>, lim: int, max_k: K)
    requires lim <= 0 ==> v[0] == max_k
    requires lim <= 1 ==> v[1] == max_k
    requires lim <= 2 ==> v[2] == max_k
    requires lim <= 3 ==> v[3] == max_k
    requires lim <= 4 ==> v[4] == max_k
    requires lim <= 5 ==> v[5] == max_k
    requires lim <= 6 ==> v[6] == max_k
    requires lim <= 7 ==> v[7] == max_k
    ensures simd_seq(v).len() == 8
    ensures forall q in 0..simd_seq(v).len() { lim <= q ==> simd_seq(v)[q] == max_k }
{
    simd_seq_props(v);
    let sv = simd_seq(v);

    assert sv[0] == v[0] && sv[1] == v[1] && sv[2] == v[2] && sv[3] == v[3] && sv[4] == v[4] && sv[5] == v[5] && sv[6] == v[6] && sv[7] == v[7] by {};
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k { lim <= q ==> sv[q] == max_k }
        decreases 8 - k
    {
        if k == 0 {
            assert lim <= 0 ==> sv[0] == max_k by {};
        } else if k == 1 {
            assert lim <= 1 ==> sv[1] == max_k by {};
        } else if k == 2 {
            assert lim <= 2 ==> sv[2] == max_k by {};
        } else if k == 3 {
            assert lim <= 3 ==> sv[3] == max_k by {};
        } else if k == 4 {
            assert lim <= 4 ==> sv[4] == max_k by {};
        } else if k == 5 {
            assert lim <= 5 ==> sv[5] == max_k by {};
        } else if k == 6 {
            assert lim <= 6 ==> sv[6] == max_k by {};
        } else {
            assert lim <= 7 ==> sv[7] == max_k by {};
        }
        k += 1;
    }
}

@always_inline
const fn simd_load_v8_at<T: SimdElement + Copy>(v: []mut T, off: usize) Simd<T, 8>
    requires off <= v.len() && 8 <= v.len() - off
    ensures |r| simd_seq(r).len() == 8
    ensures |r| forall q in 0..8 as int { simd_seq(r)[q] == v.view()[off as int + q] }
    panics if false
{
    let r = unsafe load_unaligned::<T, 8>(v.ptr + off);
    simd_v8_direct_match(r, v.view(), off as int, 8);
    return r;
}

@always_inline
const fn simd_store_v8_at<T: SimdElement + Copy>(v: []mut T, off: usize, t: Simd<T, 8>)
    requires off <= v.len() && 8 <= v.len() - off
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), off as int, off as int + 8)
    ensures simd_seq(t).len() == 8
    ensures forall q in 0..8 as int { simd_seq(t)[q] == v.view()[off as int + q] }
    panics if false
{
    ghost let s0 = v.view();
    unsafe store_unaligned(v.ptr + off, t);
    seq_eq_outside_from_take_skip(v.view(), s0, off as int, off as int + 8);
    simd_v8_direct_match(t, v.view(), off as int, 8);
}

@always_inline
const fn simd_load_tail_v8<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) Simd<T, 8>
    requires base <= hi && hi <= v.len() && hi - base <= 8
    ensures |r| simd_seq(r).len() == 8
    ensures |r| forall q in 0..8 as int { q < hi as int - base as int ==> simd_seq(r)[q] == v.view()[base as int + q] }
    ensures |r| forall q in 0..8 as int { hi as int - base as int <= q ==> simd_seq(r)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 8] = [max_val; 8];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..8 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r = Simd::<T, 8>::from_array(buf);
    simd_v8_direct_match(r, v.view(), base as int, count as int);
    simd_v8_pad_match(r, count as int, max_val);
    return r;
}

@always_inline
const fn simd_load_tail2_v8<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) (
    Simd<T, 8>,
    Simd<T, 8>
)
    requires base <= hi && hi <= v.len() && hi - base <= 16
    ensures |r| simd_seq(r.0).len() == 8 && simd_seq(r.1).len() == 8
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(r.0)[q] == v.view()[base as int + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int <= q ==> simd_seq(r.0)[q] == max_val }
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int - 8 ==> simd_seq(r.1)[q] == v.view()[base as int + 8 + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int - 8 <= q ==> simd_seq(r.1)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 16] = [max_val; 16];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..16 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r0 = Simd::<T, 8>::from_array([buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7]]);
    let r1 = Simd::<T, 8>::from_array([buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15]]);
    simd_v8_direct_match(r0, v.view(), base as int, count as int);
    simd_v8_direct_match(r1, v.view(), base as int + 8, count as int - 8);
    simd_v8_pad_match(r0, count as int, max_val);
    simd_v8_pad_match(r1, count as int - 8, max_val);
    return (r0, r1);
}

@always_inline
const fn simd_load_tail4_v8<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) (
    Simd<T, 8>,
    Simd<T, 8>,
    Simd<T, 8>,
    Simd<T, 8>
)
    requires base <= hi && hi <= v.len() && hi - base <= 32
    ensures |r| simd_seq(r.0).len() == 8 && simd_seq(r.1).len() == 8 && simd_seq(r.2).len() == 8 && simd_seq(r.3).len() == 8
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(r.0)[q] == v.view()[base as int + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int <= q ==> simd_seq(r.0)[q] == max_val }
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int - 8 ==> simd_seq(r.1)[q] == v.view()[base as int + 8 + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int - 8 <= q ==> simd_seq(r.1)[q] == max_val }
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int - 16 ==> simd_seq(r.2)[q] == v.view()[base as int + 16 + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int - 16 <= q ==> simd_seq(r.2)[q] == max_val }
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int - 24 ==> simd_seq(r.3)[q] == v.view()[base as int + 24 + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int - 24 <= q ==> simd_seq(r.3)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 32] = [max_val; 32];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..32 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r0 = Simd::<T, 8>::from_array([buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7]]);
    let r1 = Simd::<T, 8>::from_array([buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15]]);
    let r2 = Simd::<T, 8>::from_array([buf[16], buf[17], buf[18], buf[19], buf[20], buf[21], buf[22], buf[23]]);
    let r3 = Simd::<T, 8>::from_array([buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31]]);
    simd_v8_direct_match(r0, v.view(), base as int, count as int);
    simd_v8_direct_match(r1, v.view(), base as int + 8, count as int - 8);
    simd_v8_direct_match(r2, v.view(), base as int + 16, count as int - 16);
    simd_v8_direct_match(r3, v.view(), base as int + 24, count as int - 24);
    simd_v8_pad_match(r0, count as int, max_val);
    simd_v8_pad_match(r1, count as int - 8, max_val);
    simd_v8_pad_match(r2, count as int - 16, max_val);
    simd_v8_pad_match(r3, count as int - 24, max_val);
    return (r0, r1, r2, r3);
}

@always_inline
const fn simd_clean_v8_s1<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    requires seq_bitonic_up_to(simd_seq(v), 8)
    ensures |v1| seq_bitonic_up_to(simd_seq(v1).take(4), 4)
    ensures |v1| seq_bitonic_up_to(simd_seq(v1).skip(4), 4)
    ensures |v1| seq_perm(
        simd_seq(v1).take(4).concat(simd_seq(v1).skip(4)),
        simd_seq(v).take(4).concat(simd_seq(v).skip(4)),
    )
    ensures |v1| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v1).skip(4)[j], &simd_seq(v1).take(4)[i]) }
    }
    panics if false
{
    let m4 = Mask::<8>::from_array([false, false, false, false, true, true, true, true]);
    let s4 = swizzle(v, [4, 5, 6, 7, 0, 1, 2, 3]);
    let v1 = m4.choose(v.max(s4), v.min(s4));
    simd_seq_props(v);
    simd_seq_props(v1);
    ghost let a = simd_seq(v).take(4);
    ghost let b = simd_seq(v).skip(4);
    ghost let lo = simd_seq(v1).take(4);
    ghost let hi = simd_seq(v1).skip(4);
    assert simd_seq(v) == a.concat(b) by {};
    seq_bitonic_up_to_eq(simd_seq(v), a.concat(b), 8);
    seq_cx_pair_4(a, b, lo, hi);
    bitonic_half_clean_up_to(a, b, lo, hi);
    return v1;
}

@always_inline
const fn simd_clean_v8_s2<K: SimdMax>(v1: Simd<K, 8>) Simd<K, 8>
    requires seq_bitonic_up_to(simd_seq(v1).take(4), 4)
    requires seq_bitonic_up_to(simd_seq(v1).skip(4), 4)
    ensures |v2| seq_half_part4(simd_seq(v2).take(4)) && seq_perm(simd_seq(v2).take(4), simd_seq(v1).take(4))
    ensures |v2| seq_half_part4(simd_seq(v2).skip(4)) && seq_perm(simd_seq(v2).skip(4), simd_seq(v1).skip(4))
    panics if false
{
    let m2 = Mask::<8>::from_array([false, false, true, true, false, false, true, true]);
    let s2 = swizzle(v1, [2, 3, 0, 1, 6, 7, 4, 5]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    simd_seq_props(v1);
    simd_seq_props(v2);
    bitonic_clean4_s2(simd_seq(v1).take(4), simd_seq(v2).take(4));
    bitonic_clean4_s2(simd_seq(v1).skip(4), simd_seq(v2).skip(4));
    return v2;
}

@always_inline
const fn simd_clean_v8_tail<K: SimdMax>(v1: Simd<K, 8>) Simd<K, 8>
    requires seq_bitonic_up_to(simd_seq(v1).take(4), 4)
    requires seq_bitonic_up_to(simd_seq(v1).skip(4), 4)
    ensures |r| seq_sorted(simd_seq(r).take(4)) && seq_perm(simd_seq(r).take(4), simd_seq(v1).take(4))
    ensures |r| seq_sorted(simd_seq(r).skip(4)) && seq_perm(simd_seq(r).skip(4), simd_seq(v1).skip(4))
    panics if false
{
    let v2 = simd_clean_v8_s2(v1);
    let r = simd_sort_v8_p1a(v2);
    simd_seq_props(v1);
    simd_seq_props(v2);
    simd_seq_props(r);
    perm_trans_cf(simd_seq(r).take(4), simd_seq(v2).take(4), simd_seq(v1).take(4));
    perm_trans_cf(simd_seq(r).skip(4), simd_seq(v2).skip(4), simd_seq(v1).skip(4));
    return r;
}

@always_inline
const fn simd_clean_v8<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    requires seq_bitonic_up_to(simd_seq(v), 8)
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let v1 = simd_clean_v8_s1(v);
    let r = simd_clean_v8_tail(v1);
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(r);
        let a = simd_seq(v).take(4);
        let b = simd_seq(v).skip(4);
        let lo = simd_seq(v1).take(4);
        let hi = simd_seq(v1).skip(4);
        let r_lo = simd_seq(r).take(4);
        let r_hi = simd_seq(r).skip(4);
        bitonic_combine_cleaned(a, b, lo, hi, r_lo, r_hi);
        assert simd_seq(r) == r_lo.concat(r_hi) by {};
        assert simd_seq(v) == a.concat(b) by {};
        seq_eq_sorted_perm(simd_seq(r), r_lo.concat(r_hi), simd_seq(v), a.concat(b));
    };
    return r;
}

@always_inline
const fn simd_sort_v8_p1a<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    ensures |v1| !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    ensures |v1| !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    ensures |v1| seq_perm(simd_seq(v1).take(4), simd_seq(v).take(4))
    ensures |v1| seq_perm(simd_seq(v1).skip(4), simd_seq(v).skip(4))
    ensures |v1| seq_half_part4(simd_seq(v).take(4)) ==> seq_sorted(simd_seq(v1).take(4))
    ensures |v1| seq_half_part4(simd_seq(v).skip(4)) ==> seq_sorted(simd_seq(v1).skip(4))
    panics if false
{
    let m1 = Mask::<8>::from_array([false, true, false, true, false, true, false, true]);
    let s1 = swizzle(v, [1, 0, 3, 2, 5, 4, 7, 6]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    simd_seq_props(v);
    simd_seq_props(v1);
    bitonic_sort4_stage1(simd_seq(v).take(4), simd_seq(v1).take(4));
    bitonic_sort4_stage1(simd_seq(v).skip(4), simd_seq(v1).skip(4));
    return v1;
}

@always_inline
const fn simd_sort_v8_p1b_s2<K: SimdMax>(v1: Simd<K, 8>) Simd<K, 8>
    requires !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    requires !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    ensures |v2| seq_half_part4(simd_seq(v2).take(4)) && seq_perm(simd_seq(v2).take(4), simd_seq(v1).take(4))
    ensures |v2| seq_half_part4(simd_seq(v2).skip(4)) && seq_perm(simd_seq(v2).skip(4), simd_seq(v1).skip(4))
    panics if false
{
    let m2 = Mask::<8>::from_array([false, false, true, true, false, false, true, true]);
    let s2 = swizzle(v1, [3, 2, 1, 0, 7, 6, 5, 4]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    simd_seq_props(v1);
    simd_seq_props(v2);
    bitonic_sort4_s2(simd_seq(v1).take(4), simd_seq(v2).take(4));
    bitonic_sort4_s2(simd_seq(v1).skip(4), simd_seq(v2).skip(4));
    return v2;
}

@always_inline
const fn simd_sort_v8_p1b<K: SimdMax>(v1: Simd<K, 8>) Simd<K, 8>
    requires !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    requires !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    ensures |r| seq_sorted(simd_seq(r).take(4)) && seq_sorted(simd_seq(r).skip(4))
    ensures |r| seq_perm(simd_seq(r).take(4), simd_seq(v1).take(4))
    ensures |r| seq_perm(simd_seq(r).skip(4), simd_seq(v1).skip(4))
    panics if false
{
    let v2 = simd_sort_v8_p1b_s2(v1);
    let v3 = simd_sort_v8_p1a(v2);
    simd_seq_props(v1);
    simd_seq_props(v2);
    simd_seq_props(v3);
    perm_trans_cf(simd_seq(v3).take(4), simd_seq(v2).take(4), simd_seq(v1).take(4));
    perm_trans_cf(simd_seq(v3).skip(4), simd_seq(v2).skip(4), simd_seq(v1).skip(4));
    return v3;
}

@always_inline
const fn simd_sort_v8_p1<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    ensures |r| seq_sorted(simd_seq(r).take(4)) && seq_sorted(simd_seq(r).skip(4))
    ensures |r| seq_perm(simd_seq(r).take(4), simd_seq(v).take(4))
    ensures |r| seq_perm(simd_seq(r).skip(4), simd_seq(v).skip(4))
    panics if false
{
    let v1 = simd_sort_v8_p1a(v);
    let v3 = simd_sort_v8_p1b(v1);
    simd_seq_props(v);
    simd_seq_props(v1);
    simd_seq_props(v3);
    perm_trans_cf(simd_seq(v3).take(4), simd_seq(v1).take(4), simd_seq(v).take(4));
    perm_trans_cf(simd_seq(v3).skip(4), simd_seq(v1).skip(4), simd_seq(v).skip(4));
    return v3;
}

lemma seq_all_ge_rev<K: Ord>(lo: Seq<K>, hi_rev: Seq<K>, hi_sw: Seq<K>)
    requires lo.len() == hi_rev.len() && seq_is_rev(hi_sw, hi_rev)
    requires forall i in 0..lo.len() as int { forall j in 0..hi_rev.len() as int { !K::less(&hi_rev[j], &lo[i]) } }
    ensures forall i in 0..lo.len() as int { forall j in 0..hi_sw.len() as int { !K::less(&hi_sw[j], &lo[i]) } }
{
    let n = lo.len() as int;
    let mut ii: int = 0;
    while ii < n
        invariant 0 <= ii && ii <= n
        invariant forall p in 0..ii { forall q in 0..n { !K::less(&hi_sw[q], &lo[p]) } }
        decreases n - ii
    {
        let mut jj: int = 0;
        while jj < n
            invariant 0 <= jj && jj <= n
            invariant forall q in 0..jj { !K::less(&hi_sw[q], &lo[ii]) }
            decreases n - jj
        {
            assert hi_sw[jj] == hi_rev[n - 1 - jj] by {};
            jj += 1;
        }
        ii += 1;
    }
}

lemma bitonic_rev_cx_half<K: SimdMax>(a: Seq<K>, b: Seq<K>, rb: Seq<K>, lo: Seq<K>, hi_rev: Seq<K>, hi_sw: Seq<K>)
    requires a.len() == b.len() && a.len() > 0
    requires seq_sorted(a) && seq_sorted(b)
    requires seq_is_rev(rb, b)
    requires seq_cx_pair(a, rb, lo, hi_rev)
    requires seq_is_rev(hi_sw, hi_rev)
    ensures seq_bitonic_up_to(lo, lo.len())
    ensures seq_bitonic_up_to(hi_sw, hi_sw.len())
    ensures seq_perm(lo.concat(hi_sw), a.concat(b))
    ensures forall i in 0..lo.len() as int { forall j in 0..hi_sw.len() as int { !K::less(&hi_sw[j], &lo[i]) } }
{
    seq_rev_perm(rb, b);
    seq_perm_refl(a);
    seq_perm_concat(a, rb, a, b);
    bitonic_up_to_from_sorted_rev(a, b, rb);
    bitonic_half_clean_up_to(a, rb, lo, hi_rev);
    seq_bitonic_up_to_rev(hi_sw, hi_rev);
    seq_rev_perm(hi_sw, hi_rev);
    seq_perm_refl(lo);
    seq_perm_concat(lo, hi_sw, lo, hi_rev);
    perm_trans_cf(lo.concat(hi_sw), lo.concat(hi_rev), a.concat(rb));
    perm_trans_cf(lo.concat(hi_sw), a.concat(rb), a.concat(b));
    seq_all_ge_rev(lo, hi_rev, hi_sw);
}

@always_inline
const fn simd_sort_v8_p2<K: SimdMax>(v3: Simd<K, 8>) Simd<K, 8>
    requires seq_sorted(simd_seq(v3).take(4)) && seq_sorted(simd_seq(v3).skip(4))
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).take(4), 4)
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).skip(4), 4)
    ensures |v4| seq_perm(
        simd_seq(v4).take(4).concat(simd_seq(v4).skip(4)),
        simd_seq(v3).take(4).concat(simd_seq(v3).skip(4)),
    )
    ensures |v4| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v4).skip(4)[j], &simd_seq(v4).take(4)[i]) }
    }
    panics if false
{
    let m4 = Mask::<8>::from_array([false, false, false, false, true, true, true, true]);
    let s4 = swizzle(v3, [7, 6, 5, 4, 3, 2, 1, 0]);
    let v4 = m4.choose(v3.max(s4), v3.min(s4));
    simd_seq_props(v3);
    simd_seq_props(v4);
    ghost let a = simd_seq(v3).take(4);
    ghost let b = simd_seq(v3).skip(4);
    ghost let rb = Seq::<K>::empty().push(v3[7]).push(v3[6]).push(v3[5]).push(v3[4]);
    ghost let lo = simd_seq(v4).take(4);
    ghost let hi_rev = Seq::<K>::empty().push(v4[7]).push(v4[6]).push(v4[5]).push(v4[4]);
    ghost let hi_sw = simd_seq(v4).skip(4);
    seq_is_rev_4(rb, b);
    seq_cx_pair_4(a, rb, lo, hi_rev);
    seq_is_rev_4(hi_sw, hi_rev);
    bitonic_rev_cx_half(a, b, rb, lo, hi_rev, hi_sw);
    return v4;
}

@always_inline
const fn simd_sort_v8<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let v3 = simd_sort_v8_p1(v);
    let v4 = simd_sort_v8_p2(v3);
    let r = simd_clean_v8_tail(v4);
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v3);
        simd_seq_props(v4);
        simd_seq_props(r);
        let lo = simd_seq(v4).take(4);
        let hi = simd_seq(v4).skip(4);
        let r_lo = simd_seq(r).take(4);
        let r_hi = simd_seq(r).skip(4);
        seq_perm_concat(simd_seq(v3).take(4), simd_seq(v3).skip(4), simd_seq(v).take(4), simd_seq(v).skip(4));
        perm_trans_cf(
            lo.concat(hi),
            simd_seq(v3).take(4).concat(simd_seq(v3).skip(4)),
            simd_seq(v).take(4).concat(simd_seq(v).skip(4)),
        );
        bitonic_combine_cleaned(simd_seq(v).take(4), simd_seq(v).skip(4), lo, hi, r_lo, r_hi);
        assert simd_seq(r) == r_lo.concat(r_hi) by {};
        assert simd_seq(v) == simd_seq(v).take(4).concat(simd_seq(v).skip(4)) by {};
        seq_eq_sorted_perm(simd_seq(r), r_lo.concat(r_hi), simd_seq(v), simd_seq(v).take(4).concat(simd_seq(v).skip(4)));
    };
    return r;
}

// 8-lane `SimdBitonic` lane-reversal and intra-vector bitonic sort primitives.
struct SimdBitonic8 {}

extend<K: SimdMax> SimdBitonic8 as SimdBitonic<K, 8> {
    @always_inline
    pub const fn rev(v: Simd<K, 8>) Simd<K, 8> {
        let r = swizzle(v, [7, 6, 5, 4, 3, 2, 1, 0]);
        simd_rev8(r, v);
        return r;
    }

    @always_inline
    pub const fn clean(v: Simd<K, 8>) Simd<K, 8> {
        return simd_clean_v8(v);
    }
}

@always_inline
const fn simd_store_v8_32<T: SimdMax>(
    v: []mut T,
    lo: usize,
    hi: usize,
    r0: Simd<T, 8>,
    r1: Simd<T, 8>,
    r2: Simd<T, 8>,
    r3: Simd<T, 8>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..32 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == v.view()[lo as int + q]
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    simd_store_v8_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 8, lo as int, hi as int);
    simd_store_v8_at(v, lo + 8, r1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 8, lo as int + 16, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    let out: [T; 16] = [
        r2[0],
        r2[1],
        r2[2],
        r2[3],
        r2[4],
        r2[5],
        r2[6],
        r2[7],
        r3[0],
        r3[1],
        r3[2],
        r3[3],
        r3[4],
        r3[5],
        r3[6],
        r3[7],
    ];
    simd_store_tail::<T, 16>(v, lo + 16, hi, out);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s2, lo as int + 16, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s2, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r1), s2, sf, lo as int + 16, hi as int, lo as int + 8, n as int - 8);
    seq_eq_outside_widen(sf, s2, lo as int + 16, hi as int, lo as int + 8, hi as int);
    seq_eq_outside_widen(s2, s1, lo as int + 8, lo as int + 16, lo as int + 8, hi as int);
    seq_eq_outside_trans(sf, s2, s1, lo as int + 8, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 8, hi as int, lo as int, n as int);
    simd_v8_direct_match(r2, sf, lo as int + 16, n as int - 16);
    simd_v8_direct_match(r3, sf, lo as int + 24, n as int - 24);
    seq_cat4_direct_match(simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3), sf, lo as int, n as int);
}

@always_inline
const fn simd_store_v8_64<T: SimdMax>(
    v: []mut T,
    lo: usize,
    hi: usize,
    r0: Simd<T, 8>,
    r1: Simd<T, 8>,
    r2: Simd<T, 8>,
    r3: Simd<T, 8>,
    r4: Simd<T, 8>,
    r5: Simd<T, 8>,
    r6: Simd<T, 8>,
    r7: Simd<T, 8>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 32 && hi - lo <= 64
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..64 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        )[q] == v.view()[lo as int + q]
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    simd_store_v8_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 8, lo as int, hi as int);
    simd_store_v8_at(v, lo + 8, r1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 8, lo as int + 16, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    simd_store_v8_at(v, lo + 16, r2);
    ghost let s3 = v.view();
    seq_eq_outside_widen(s3, s2, lo as int + 16, lo as int + 24, lo as int, hi as int);
    seq_eq_outside_trans(s3, s2, s0, lo as int, hi as int);
    simd_store_v8_at(v, lo + 24, r3);
    ghost let s4 = v.view();
    seq_eq_outside_widen(s4, s3, lo as int + 24, lo as int + 32, lo as int, hi as int);
    seq_eq_outside_trans(s4, s3, s0, lo as int, hi as int);
    let out: [T; 32] = [
        r4[0],
        r4[1],
        r4[2],
        r4[3],
        r4[4],
        r4[5],
        r4[6],
        r4[7],
        r5[0],
        r5[1],
        r5[2],
        r5[3],
        r5[4],
        r5[5],
        r5[6],
        r5[7],
        r6[0],
        r6[1],
        r6[2],
        r6[3],
        r6[4],
        r6[5],
        r6[6],
        r6[7],
        r7[0],
        r7[1],
        r7[2],
        r7[3],
        r7[4],
        r7[5],
        r7[6],
        r7[7],
    ];
    simd_store_tail::<T, 32>(v, lo + 32, hi, out);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s4, lo as int + 32, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s4, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r3), s4, sf, lo as int + 32, hi as int, lo as int + 24, n as int - 24);
    seq_eq_outside_widen(sf, s4, lo as int + 32, hi as int, lo as int + 24, hi as int);
    seq_eq_outside_widen(s4, s3, lo as int + 24, lo as int + 32, lo as int + 24, hi as int);
    seq_eq_outside_trans(sf, s4, s3, lo as int + 24, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r2), s3, sf, lo as int + 24, hi as int, lo as int + 16, n as int - 16);
    seq_eq_outside_widen(sf, s3, lo as int + 24, hi as int, lo as int + 16, hi as int);
    seq_eq_outside_widen(s3, s2, lo as int + 16, lo as int + 24, lo as int + 16, hi as int);
    seq_eq_outside_trans(sf, s3, s2, lo as int + 16, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r1), s2, sf, lo as int + 16, hi as int, lo as int + 8, n as int - 8);
    seq_eq_outside_widen(sf, s2, lo as int + 16, hi as int, lo as int + 8, hi as int);
    seq_eq_outside_widen(s2, s1, lo as int + 8, lo as int + 16, lo as int + 8, hi as int);
    seq_eq_outside_trans(sf, s2, s1, lo as int + 8, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 8, hi as int, lo as int, n as int);
    simd_v8_direct_match(r4, sf, lo as int + 32, n as int - 32);
    simd_v8_direct_match(r5, sf, lo as int + 40, n as int - 40);
    simd_v8_direct_match(r6, sf, lo as int + 48, n as int - 48);
    simd_v8_direct_match(r7, sf, lo as int + 56, n as int - 56);
    ghost let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
    ghost let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
    seq_cat4_direct_match(simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3), sf, lo as int, n as int);
    seq_cat4_direct_match(simd_seq(r4), simd_seq(r5), simd_seq(r6), simd_seq(r7), sf, lo as int + 32, n as int - 32);
    seq_cat2_direct_match(sr_lo, sr_hi, sf, lo as int, n as int);
}

const fn simd_sort_small_v8_64<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 32 && hi - lo <= 64
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let a_in0 = simd_load_v8_at(v, lo);
    let a_in1 = simd_load_v8_at(v, lo + 8);
    let a_in2 = simd_load_v8_at(v, lo + 16);
    let a_in3 = simd_load_v8_at(v, lo + 24);
    simd_v8_pad_match(a_in0, n as int, max_val);
    simd_v8_pad_match(a_in1, n as int - 8, max_val);
    simd_v8_pad_match(a_in2, n as int - 16, max_val);
    simd_v8_pad_match(a_in3, n as int - 24, max_val);
    seq_cat4_direct_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(a_in2), simd_seq(a_in3), s0, lo as int, n as int);
    seq_cat4_pad_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(a_in2), simd_seq(a_in3), n as int, max_val);
    let sa0 = simd_sort_v8(a_in0);
    let sa1 = simd_sort_v8(a_in1);
    let sa2 = simd_sort_v8(a_in2);
    let sa3 = simd_sort_v8(a_in3);
    let (l0, l1) = simd_merge2::<T, 8, SimdBitonic8>(sa0, sa1);
    let (l2, l3) = simd_merge2::<T, 8, SimdBitonic8>(sa2, sa3);
    let (a0, a1, a2, a3) = simd_merge4::<T, 8, SimdBitonic8>(l0, l1, l2, l3);
    let (b_in0, b_in1, b_in2, b_in3) = simd_load_tail4_v8(v, lo + 32, hi, max_val);
    seq_cat4_direct_match(
        simd_seq(b_in0),
        simd_seq(b_in1),
        simd_seq(b_in2),
        simd_seq(b_in3),
        s0,
        lo as int + 32,
        n as int - 32,
    );
    seq_cat4_pad_match(simd_seq(b_in0), simd_seq(b_in1), simd_seq(b_in2), simd_seq(b_in3), n as int - 32, max_val);
    let sb0 = simd_sort_v8(b_in0);
    let sb1 = simd_sort_v8(b_in1);
    let sb2 = simd_sort_v8(b_in2);
    let sb3 = simd_sort_v8(b_in3);
    let (m0, m1) = simd_merge2::<T, 8, SimdBitonic8>(sb0, sb1);
    let (m2, m3) = simd_merge2::<T, 8, SimdBitonic8>(sb2, sb3);
    let (b0, b1, b2, b3) = simd_merge4::<T, 8, SimdBitonic8>(m0, m1, m2, m3);
    let (r0, r1, r2, r3, r4, r5, r6, r7) = simd_merge8::<T, 8, SimdBitonic8>(a0, a1, a2, a3, b0, b1, b2, b3);
    simd_store_v8_64(v, lo, hi, r0, r1, r2, r3, r4, r5, r6, r7);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        simd_seq_props(r4);
        simd_seq_props(r5);
        simd_seq_props(r6);
        simd_seq_props(r7);
        let sa_in01 = simd_seq(a_in0).concat(simd_seq(a_in1));
        let sa_in23 = simd_seq(a_in2).concat(simd_seq(a_in3));
        let sb_in01 = simd_seq(b_in0).concat(simd_seq(b_in1));
        let sb_in23 = simd_seq(b_in2).concat(simd_seq(b_in3));
        let sa_in = sa_in01.concat(sa_in23);
        let sb_in = sb_in01.concat(sb_in23);
        let padded = sa_in.concat(sb_in);
        let sa = simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3)));
        let sb = simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3)));
        let sl01 = simd_seq(l0).concat(simd_seq(l1));
        let sl23 = simd_seq(l2).concat(simd_seq(l3));
        let sm01 = simd_seq(m0).concat(simd_seq(m1));
        let sm23 = simd_seq(m2).concat(simd_seq(m3));
        let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
        let sorted_k = sr_lo.concat(sr_hi);
        seq_perm_concat(simd_seq(sa0), simd_seq(sa1), simd_seq(a_in0), simd_seq(a_in1));
        perm_trans_cf(sl01, simd_seq(sa0).concat(simd_seq(sa1)), sa_in01);
        seq_perm_concat(simd_seq(sa2), simd_seq(sa3), simd_seq(a_in2), simd_seq(a_in3));
        perm_trans_cf(sl23, simd_seq(sa2).concat(simd_seq(sa3)), sa_in23);
        seq_perm_concat(sl01, sl23, sa_in01, sa_in23);
        perm_trans_cf(sa, sl01.concat(sl23), sa_in);
        seq_perm_concat(simd_seq(sb0), simd_seq(sb1), simd_seq(b_in0), simd_seq(b_in1));
        perm_trans_cf(sm01, simd_seq(sb0).concat(simd_seq(sb1)), sb_in01);
        seq_perm_concat(simd_seq(sb2), simd_seq(sb3), simd_seq(b_in2), simd_seq(b_in3));
        perm_trans_cf(sm23, simd_seq(sb2).concat(simd_seq(sb3)), sb_in23);
        seq_perm_concat(sm01, sm23, sb_in01, sb_in23);
        perm_trans_cf(sb, sm01.concat(sm23), sb_in);
        seq_perm_concat(sa, sb, sa_in, sb_in);
        perm_trans_cf(sorted_k, sa.concat(sb), padded);
        seq_cat2_direct_match(sa_in, sb_in, s0, lo as int, n as int);
        seq_cat2_pad_match(sa_in, sb_in, n as int, max_val);
        simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v8_32<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let a_in0 = simd_load_v8_at(v, lo);
    let a_in1 = simd_load_v8_at(v, lo + 8);
    simd_v8_pad_match(a_in0, n as int, max_val);
    simd_v8_pad_match(a_in1, n as int - 8, max_val);
    let sa0 = simd_sort_v8(a_in0);
    let sa1 = simd_sort_v8(a_in1);
    let (a0, a1) = simd_merge2::<T, 8, SimdBitonic8>(sa0, sa1);
    let (b_in0, b_in1) = simd_load_tail2_v8(v, lo + 16, hi, max_val);
    seq_cat4_direct_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(b_in0), simd_seq(b_in1), s0, lo as int, n as int);
    seq_cat4_pad_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(b_in0), simd_seq(b_in1), n as int, max_val);
    let sb0 = simd_sort_v8(b_in0);
    let sb1 = simd_sort_v8(b_in1);
    let (b0, b1) = simd_merge2::<T, 8, SimdBitonic8>(sb0, sb1);
    let (r0, r1, r2, r3) = simd_merge4::<T, 8, SimdBitonic8>(a0, a1, b0, b1);
    simd_store_v8_32(v, lo, hi, r0, r1, r2, r3);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        let sa_in = simd_seq(a_in0).concat(simd_seq(a_in1));
        let sb_in = simd_seq(b_in0).concat(simd_seq(b_in1));
        let padded = sa_in.concat(sb_in);
        let sorted_k = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        seq_perm_concat(simd_seq(sa0), simd_seq(sa1), simd_seq(a_in0), simd_seq(a_in1));
        perm_trans_cf(simd_seq(a0).concat(simd_seq(a1)), simd_seq(sa0).concat(simd_seq(sa1)), sa_in);
        seq_perm_concat(simd_seq(sb0), simd_seq(sb1), simd_seq(b_in0), simd_seq(b_in1));
        perm_trans_cf(simd_seq(b0).concat(simd_seq(b1)), simd_seq(sb0).concat(simd_seq(sb1)), sb_in);
        seq_perm_concat(simd_seq(a0).concat(simd_seq(a1)), simd_seq(b0).concat(simd_seq(b1)), sa_in, sb_in);
        perm_trans_cf(sorted_k, simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))), padded);
        simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v8_16<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0_in = simd_load_v8_at(v, lo);
    let v0 = simd_sort_v8(v0_in);
    let v1_in = simd_load_tail_v8(v, lo + 8, hi, max_val);
    let v1 = simd_sort_v8(v1_in);
    let (r0, r1) = simd_merge2::<T, 8, SimdBitonic8>(v0, v1);
    simd_store_v8_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 8, lo as int, hi as int);
    simd_store_tail::<T, 8>(v, lo + 8, hi, r1.to_array());
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s1, lo as int + 8, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s1, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 8, hi as int, lo as int, n as int);

    assert seq_eq_outside(sf, s0, lo as int, hi as int) && seq_perm(sf, s0) && seq_sorted_range::<T, OrdLess<T>>(
        sf,
        lo as int,
        hi as int,
    ) by {
        simd_v8_pad_match(v0_in, n as int, max_val);
        simd_v8_direct_match(r1, sf, lo as int + 8, n as int - 8);
        let padded = simd_seq(v0_in).concat(simd_seq(v1_in));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1));
        seq_perm_concat(simd_seq(v0), simd_seq(v1), simd_seq(v0_in), simd_seq(v1_in));
        perm_trans_cf(sorted_k, simd_seq(v0).concat(simd_seq(v1)), padded);
        seq_cat2_direct_match(simd_seq(v0_in), simd_seq(v1_in), s0, lo as int, n as int);
        seq_cat2_pad_match(simd_seq(v0_in), simd_seq(v1_in), n as int, max_val);
        seq_cat2_direct_match(simd_seq(r0), simd_seq(r1), sf, lo as int, n as int);
        simd_sort_finish_padded_direct(s0, sf, lo as int, hi as int, padded, sorted_k, max_val);
    };
}

pub(package) const fn simd_sort_small_v8<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo <= 64
    requires max_val == T::max_spec()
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
        if a > b {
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
    if n <= 8 {
        let v_in = simd_load_tail_v8(v, lo, hi, max_val);
        let r = simd_sort_v8(v_in);
        simd_store_tail::<T, 8>(v, lo, hi, r.to_array());
        seq_take_skip_from_eq_outside(v.view(), s0, lo as int, hi as int);

        assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
            T,
            OrdLess<T>
        >(v.view(), lo as int, hi as int) by {
            simd_v8_direct_match(r, v.view(), lo as int, n as int);
            simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, simd_seq(v_in), simd_seq(r), max_val);
        };
        return;
    }
    if n <= 16 {
        simd_sort_small_v8_16(v, lo, hi, max_val);
        return;
    }
    if n <= 32 {
        simd_sort_small_v8_32(v, lo, hi, max_val);
        return;
    }
    simd_sort_small_v8_64(v, lo, hi, max_val);
}

lemma seq_is_rev_8<K>(r: Seq<K>, s: Seq<K>)
    requires r.len() == 8 && s.len() == 8
    requires r[0] == s[7] && r[1] == s[6] && r[2] == s[5] && r[3] == s[4] && r[4] == s[3] && r[5] == s[2] && r[6] == s[1] && r[7] == s[0]
    ensures seq_is_rev(r, s)
{
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k { r[q] == s[7 - q] }
        decreases 8 - k
    {
        if k == 0 {
            assert r[0] == s[7] by {};
        } else if k == 1 {
            assert r[1] == s[6] by {};
        } else if k == 2 {
            assert r[2] == s[5] by {};
        } else if k == 3 {
            assert r[3] == s[4] by {};
        } else if k == 4 {
            assert r[4] == s[3] by {};
        } else if k == 5 {
            assert r[5] == s[2] by {};
        } else if k == 6 {
            assert r[6] == s[1] by {};
        } else {
            assert r[7] == s[0] by {};
        }
        k += 1;
    }
}

lemma seq_cx_pair_8<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == 8 && b.len() == 8 && lo.len() == 8 && hi.len() == 8
    requires lo[0] == if K::less(&a[0], &b[0]) {
        a[0]
    } else {
        b[0]
    }
    requires hi[0] == if K::less(&b[0], &a[0]) {
        a[0]
    } else {
        b[0]
    }
    requires lo[1] == if K::less(&a[1], &b[1]) {
        a[1]
    } else {
        b[1]
    }
    requires hi[1] == if K::less(&b[1], &a[1]) {
        a[1]
    } else {
        b[1]
    }
    requires lo[2] == if K::less(&a[2], &b[2]) {
        a[2]
    } else {
        b[2]
    }
    requires hi[2] == if K::less(&b[2], &a[2]) {
        a[2]
    } else {
        b[2]
    }
    requires lo[3] == if K::less(&a[3], &b[3]) {
        a[3]
    } else {
        b[3]
    }
    requires hi[3] == if K::less(&b[3], &a[3]) {
        a[3]
    } else {
        b[3]
    }
    requires lo[4] == if K::less(&a[4], &b[4]) {
        a[4]
    } else {
        b[4]
    }
    requires hi[4] == if K::less(&b[4], &a[4]) {
        a[4]
    } else {
        b[4]
    }
    requires lo[5] == if K::less(&a[5], &b[5]) {
        a[5]
    } else {
        b[5]
    }
    requires hi[5] == if K::less(&b[5], &a[5]) {
        a[5]
    } else {
        b[5]
    }
    requires lo[6] == if K::less(&a[6], &b[6]) {
        a[6]
    } else {
        b[6]
    }
    requires hi[6] == if K::less(&b[6], &a[6]) {
        a[6]
    } else {
        b[6]
    }
    requires lo[7] == if K::less(&a[7], &b[7]) {
        a[7]
    } else {
        b[7]
    }
    requires hi[7] == if K::less(&b[7], &a[7]) {
        a[7]
    } else {
        b[7]
    }
    ensures seq_cx_pair(a, b, lo, hi)
{
    seq_cx_pair_4(a.take(4), b.take(4), lo.take(4), hi.take(4));
    seq_cx_pair_4(a.skip(4), b.skip(4), lo.skip(4), hi.skip(4));
    seq_cx_pair_concat(a.take(4), a.skip(4), b.take(4), b.skip(4), lo.take(4), lo.skip(4), hi.take(4), hi.skip(4));
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k {
            lo[q] == a[q] && hi[q] == b[q] && !K::less(&b[q], &a[q]) || lo[q] == b[q] && hi[q] == a[q] && !K::less(
                &a[q],
                &b[q],
            )
        }
        decreases 8 - k
    {
        if k < 4 {
            assert a.take(4)[k] == a[k] && b.take(4)[k] == b[k] && lo.take(4)[k] == lo[k] && hi.take(4)[k] == hi[k] by {};
        } else {
            assert a.skip(4)[k - 4] == a[k] && b.skip(4)[k - 4] == b[k] && lo.skip(4)[k - 4] == lo[k] && hi.skip(4)[k - 4] == hi[k] by {};
        }
        k += 1;
    }
}

lemma simd_rev16<K: SimdElement>(br: Simd<K, 16>, b: Simd<K, 16>)
    requires br[0] == b[15] && br[1] == b[14] && br[2] == b[13] && br[3] == b[12] && br[4] == b[11] && br[5] == b[10] && br[6] == b[9] && br[7] == b[8] && br[8] == b[7] && br[9] == b[6] && br[10] == b[5] && br[11] == b[4] && br[12] == b[3] && br[13] == b[2] && br[14] == b[1] && br[15] == b[0]
    ensures seq_is_rev(simd_seq(br), simd_seq(b))
{
    simd_seq_props(b);
    simd_seq_props(br);
    let sb = simd_seq(b);
    let sbr = simd_seq(br);
    let mut k: int = 0;
    while k < 16
        invariant 0 <= k && k <= 16
        invariant forall q in 0..k { sbr[q] == sb[15 - q] }
        decreases 16 - k
    {
        if k == 0 {
            assert sbr[0] == sb[15] by {};
        } else if k == 1 {
            assert sbr[1] == sb[14] by {};
        } else if k == 2 {
            assert sbr[2] == sb[13] by {};
        } else if k == 3 {
            assert sbr[3] == sb[12] by {};
        } else if k == 4 {
            assert sbr[4] == sb[11] by {};
        } else if k == 5 {
            assert sbr[5] == sb[10] by {};
        } else if k == 6 {
            assert sbr[6] == sb[9] by {};
        } else if k == 7 {
            assert sbr[7] == sb[8] by {};
        } else if k == 8 {
            assert sbr[8] == sb[7] by {};
        } else if k == 9 {
            assert sbr[9] == sb[6] by {};
        } else if k == 10 {
            assert sbr[10] == sb[5] by {};
        } else if k == 11 {
            assert sbr[11] == sb[4] by {};
        } else if k == 12 {
            assert sbr[12] == sb[3] by {};
        } else if k == 13 {
            assert sbr[13] == sb[2] by {};
        } else if k == 14 {
            assert sbr[14] == sb[1] by {};
        } else {
            assert sbr[15] == sb[0] by {};
        }
        k += 1;
    }
}

lemma simd_v16_direct_match<T: SimdElement>(v: Simd<T, 16>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires 0 < lim ==> v[0] == s[base]
    requires 1 < lim ==> v[1] == s[base + 1]
    requires 2 < lim ==> v[2] == s[base + 2]
    requires 3 < lim ==> v[3] == s[base + 3]
    requires 4 < lim ==> v[4] == s[base + 4]
    requires 5 < lim ==> v[5] == s[base + 5]
    requires 6 < lim ==> v[6] == s[base + 6]
    requires 7 < lim ==> v[7] == s[base + 7]
    requires 8 < lim ==> v[8] == s[base + 8]
    requires 9 < lim ==> v[9] == s[base + 9]
    requires 10 < lim ==> v[10] == s[base + 10]
    requires 11 < lim ==> v[11] == s[base + 11]
    requires 12 < lim ==> v[12] == s[base + 12]
    requires 13 < lim ==> v[13] == s[base + 13]
    requires 14 < lim ==> v[14] == s[base + 14]
    requires 15 < lim ==> v[15] == s[base + 15]
    ensures simd_seq(v).len() == 16
    ensures forall q in 0..simd_seq(v).len() { q < lim ==> simd_seq(v)[q] == s[base + q] }
{
    simd_seq_props(v);
    let sv = simd_seq(v);
    let mut k: int = 0;
    while k < 16
        invariant 0 <= k && k <= 16
        invariant forall q in 0..k { q < lim ==> sv[q] == s[base + q] }
        decreases 16 - k
    {
        if k == 0 {
            assert 0 < lim ==> sv[0] == s[base] by {};
        } else if k == 1 {
            assert 1 < lim ==> sv[1] == s[base + 1] by {};
        } else if k == 2 {
            assert 2 < lim ==> sv[2] == s[base + 2] by {};
        } else if k == 3 {
            assert 3 < lim ==> sv[3] == s[base + 3] by {};
        } else if k == 4 {
            assert 4 < lim ==> sv[4] == s[base + 4] by {};
        } else if k == 5 {
            assert 5 < lim ==> sv[5] == s[base + 5] by {};
        } else if k == 6 {
            assert 6 < lim ==> sv[6] == s[base + 6] by {};
        } else if k == 7 {
            assert 7 < lim ==> sv[7] == s[base + 7] by {};
        } else if k == 8 {
            assert 8 < lim ==> sv[8] == s[base + 8] by {};
        } else if k == 9 {
            assert 9 < lim ==> sv[9] == s[base + 9] by {};
        } else if k == 10 {
            assert 10 < lim ==> sv[10] == s[base + 10] by {};
        } else if k == 11 {
            assert 11 < lim ==> sv[11] == s[base + 11] by {};
        } else if k == 12 {
            assert 12 < lim ==> sv[12] == s[base + 12] by {};
        } else if k == 13 {
            assert 13 < lim ==> sv[13] == s[base + 13] by {};
        } else if k == 14 {
            assert 14 < lim ==> sv[14] == s[base + 14] by {};
        } else {
            assert 15 < lim ==> sv[15] == s[base + 15] by {};
        }
        k += 1;
    }
}

lemma simd_v16_pad_match<K: SimdElement>(v: Simd<K, 16>, lim: int, max_k: K)
    requires lim <= 0 ==> v[0] == max_k
    requires lim <= 1 ==> v[1] == max_k
    requires lim <= 2 ==> v[2] == max_k
    requires lim <= 3 ==> v[3] == max_k
    requires lim <= 4 ==> v[4] == max_k
    requires lim <= 5 ==> v[5] == max_k
    requires lim <= 6 ==> v[6] == max_k
    requires lim <= 7 ==> v[7] == max_k
    requires lim <= 8 ==> v[8] == max_k
    requires lim <= 9 ==> v[9] == max_k
    requires lim <= 10 ==> v[10] == max_k
    requires lim <= 11 ==> v[11] == max_k
    requires lim <= 12 ==> v[12] == max_k
    requires lim <= 13 ==> v[13] == max_k
    requires lim <= 14 ==> v[14] == max_k
    requires lim <= 15 ==> v[15] == max_k
    ensures simd_seq(v).len() == 16
    ensures forall q in 0..simd_seq(v).len() { lim <= q ==> simd_seq(v)[q] == max_k }
{
    simd_seq_props(v);
    let sv = simd_seq(v);
    let mut k: int = 0;
    while k < 16
        invariant 0 <= k && k <= 16
        invariant forall q in 0..k { lim <= q ==> sv[q] == max_k }
        decreases 16 - k
    {
        if k == 0 {
            assert lim <= 0 ==> sv[0] == max_k by {};
        } else if k == 1 {
            assert lim <= 1 ==> sv[1] == max_k by {};
        } else if k == 2 {
            assert lim <= 2 ==> sv[2] == max_k by {};
        } else if k == 3 {
            assert lim <= 3 ==> sv[3] == max_k by {};
        } else if k == 4 {
            assert lim <= 4 ==> sv[4] == max_k by {};
        } else if k == 5 {
            assert lim <= 5 ==> sv[5] == max_k by {};
        } else if k == 6 {
            assert lim <= 6 ==> sv[6] == max_k by {};
        } else if k == 7 {
            assert lim <= 7 ==> sv[7] == max_k by {};
        } else if k == 8 {
            assert lim <= 8 ==> sv[8] == max_k by {};
        } else if k == 9 {
            assert lim <= 9 ==> sv[9] == max_k by {};
        } else if k == 10 {
            assert lim <= 10 ==> sv[10] == max_k by {};
        } else if k == 11 {
            assert lim <= 11 ==> sv[11] == max_k by {};
        } else if k == 12 {
            assert lim <= 12 ==> sv[12] == max_k by {};
        } else if k == 13 {
            assert lim <= 13 ==> sv[13] == max_k by {};
        } else if k == 14 {
            assert lim <= 14 ==> sv[14] == max_k by {};
        } else {
            assert lim <= 15 ==> sv[15] == max_k by {};
        }
        k += 1;
    }
}

@always_inline
const fn simd_load_v16_at<T: SimdElement + Copy>(v: []mut T, off: usize) Simd<T, 16>
    requires off <= v.len() && 16 <= v.len() - off
    ensures |r| simd_seq(r).len() == 16
    ensures |r| forall q in 0..16 as int { simd_seq(r)[q] == v.view()[off as int + q] }
    panics if false
{
    let r = unsafe load_unaligned::<T, 16>(v.ptr + off);
    simd_v16_direct_match(r, v.view(), off as int, 16);
    return r;
}

@always_inline
const fn simd_store_v16_at<T: SimdElement + Copy>(v: []mut T, off: usize, t: Simd<T, 16>)
    requires off <= v.len() && 16 <= v.len() - off
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), off as int, off as int + 16)
    ensures simd_seq(t).len() == 16
    ensures forall q in 0..16 as int { simd_seq(t)[q] == v.view()[off as int + q] }
    panics if false
{
    ghost let s0 = v.view();
    unsafe store_unaligned(v.ptr + off, t);
    seq_eq_outside_from_take_skip(v.view(), s0, off as int, off as int + 16);
    simd_v16_direct_match(t, v.view(), off as int, 16);
}

@always_inline
const fn simd_load_tail_v16<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) Simd<T, 16>
    requires base <= hi && hi <= v.len() && hi - base <= 16
    ensures |r| simd_seq(r).len() == 16
    ensures |r| forall q in 0..16 as int { q < hi as int - base as int ==> simd_seq(r)[q] == v.view()[base as int + q] }
    ensures |r| forall q in 0..16 as int { hi as int - base as int <= q ==> simd_seq(r)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 16] = [max_val; 16];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..16 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r = Simd::<T, 16>::from_array(buf);
    simd_v16_direct_match(r, v.view(), base as int, count as int);
    simd_v16_pad_match(r, count as int, max_val);
    return r;
}

@always_inline
const fn simd_load_tail2_v16<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) (
    Simd<T, 16>,
    Simd<T, 16>
)
    requires base <= hi && hi <= v.len() && hi - base <= 32
    ensures |r| simd_seq(r.0).len() == 16 && simd_seq(r.1).len() == 16
    ensures |r| forall q in 0..16 as int {
        q < hi as int - base as int ==> simd_seq(r.0)[q] == v.view()[base as int + q]
    }
    ensures |r| forall q in 0..16 as int { hi as int - base as int <= q ==> simd_seq(r.0)[q] == max_val }
    ensures |r| forall q in 0..16 as int {
        q < hi as int - base as int - 16 ==> simd_seq(r.1)[q] == v.view()[base as int + 16 + q]
    }
    ensures |r| forall q in 0..16 as int { hi as int - base as int - 16 <= q ==> simd_seq(r.1)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 32] = [max_val; 32];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..32 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r0 = Simd::<T, 16>::from_array(
        [
            buf[0],
            buf[1],
            buf[2],
            buf[3],
            buf[4],
            buf[5],
            buf[6],
            buf[7],
            buf[8],
            buf[9],
            buf[10],
            buf[11],
            buf[12],
            buf[13],
            buf[14],
            buf[15],
        ],
    );
    let r1 = Simd::<T, 16>::from_array(
        [
            buf[16],
            buf[17],
            buf[18],
            buf[19],
            buf[20],
            buf[21],
            buf[22],
            buf[23],
            buf[24],
            buf[25],
            buf[26],
            buf[27],
            buf[28],
            buf[29],
            buf[30],
            buf[31],
        ],
    );
    simd_v16_direct_match(r0, v.view(), base as int, count as int);
    simd_v16_direct_match(r1, v.view(), base as int + 16, count as int - 16);
    simd_v16_pad_match(r0, count as int, max_val);
    simd_v16_pad_match(r1, count as int - 16, max_val);
    return (r0, r1);
}

@always_inline
const fn simd_clean_v16_s1<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v), 16)
    ensures |v1| seq_bitonic_up_to(simd_seq(v1).take(8), 8)
    ensures |v1| seq_bitonic_up_to(simd_seq(v1).skip(8), 8)
    ensures |v1| seq_perm(
        simd_seq(v1).take(8).concat(simd_seq(v1).skip(8)),
        simd_seq(v).take(8).concat(simd_seq(v).skip(8)),
    )
    ensures |v1| forall i in 0..8 as int {
        forall j in 0..8 as int { !K::less(&simd_seq(v1).skip(8)[j], &simd_seq(v1).take(8)[i]) }
    }
    panics if false
{
    let m8 = Mask::<16>::from_array(
        [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true],
    );
    let s8 = swizzle(v, [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]);
    let v1 = m8.choose(v.max(s8), v.min(s8));
    simd_seq_props(v);
    simd_seq_props(v1);
    ghost let a = simd_seq(v).take(8);
    ghost let b = simd_seq(v).skip(8);
    ghost let lo = simd_seq(v1).take(8);
    ghost let hi = simd_seq(v1).skip(8);
    assert simd_seq(v) == a.concat(b) by {};
    seq_bitonic_up_to_eq(simd_seq(v), a.concat(b), 16);
    seq_cx_pair_8(a, b, lo, hi);
    bitonic_half_clean_up_to(a, b, lo, hi);
    return v1;
}

lemma bitonic_clean_half<K: SimdMax>(whole: Seq<K>, a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == b.len() && a.len() > 0
    requires whole == a.concat(b)
    requires seq_bitonic_up_to(whole, whole.len())
    requires seq_cx_pair(a, b, lo, hi)
    ensures seq_bitonic_up_to(lo, lo.len())
    ensures seq_bitonic_up_to(hi, hi.len())
    ensures seq_perm(lo.concat(hi), whole)
    ensures forall i in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[i]) } }
{
    seq_bitonic_up_to_eq(whole, a.concat(b), whole.len());
    bitonic_half_clean_up_to(a, b, lo, hi);
    seq_eq_sorted_perm_only(lo.concat(hi), whole, a.concat(b));
}

@always_inline
const fn simd_clean_v16_s2<K: SimdMax>(v1: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v1).take(8), 8)
    requires seq_bitonic_up_to(simd_seq(v1).skip(8), 8)
    ensures |v2| seq_bitonic_up_to(simd_seq(v2).subrange(0, 4), 4)
    ensures |v2| seq_bitonic_up_to(simd_seq(v2).subrange(4, 8), 4)
    ensures |v2| seq_bitonic_up_to(simd_seq(v2).subrange(8, 12), 4)
    ensures |v2| seq_bitonic_up_to(simd_seq(v2).subrange(12, 16), 4)
    ensures |v2| seq_perm(simd_seq(v2).subrange(0, 4).concat(simd_seq(v2).subrange(4, 8)), simd_seq(v1).take(8))
    ensures |v2| seq_perm(simd_seq(v2).subrange(8, 12).concat(simd_seq(v2).subrange(12, 16)), simd_seq(v1).skip(8))
    ensures |v2| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v2).subrange(4, 8)[j], &simd_seq(v2).subrange(0, 4)[i]) }
    }
    ensures |v2| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v2).subrange(12, 16)[j], &simd_seq(v2).subrange(8, 12)[i]) }
    }
    panics if false
{
    let m4 = Mask::<16>::from_array(
        [false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true],
    );
    let s4 = swizzle(v1, [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]);
    let v2 = m4.choose(v1.max(s4), v1.min(s4));
    simd_seq_props(v1);
    simd_seq_props(v2);
    ghost let a0 = simd_seq(v1).subrange(0, 4);
    ghost let b0 = simd_seq(v1).subrange(4, 8);
    ghost let lo0 = simd_seq(v2).subrange(0, 4);
    ghost let hi0 = simd_seq(v2).subrange(4, 8);
    assert simd_seq(v1).take(8) == a0.concat(b0) by {};
    seq_cx_pair_4(a0, b0, lo0, hi0);
    bitonic_clean_half(simd_seq(v1).take(8), a0, b0, lo0, hi0);
    ghost let a1 = simd_seq(v1).subrange(8, 12);
    ghost let b1 = simd_seq(v1).subrange(12, 16);
    ghost let lo1 = simd_seq(v2).subrange(8, 12);
    ghost let hi1 = simd_seq(v2).subrange(12, 16);
    assert simd_seq(v1).skip(8) == a1.concat(b1) by {};
    seq_cx_pair_4(a1, b1, lo1, hi1);
    bitonic_clean_half(simd_seq(v1).skip(8), a1, b1, lo1, hi1);
    return v2;
}

pub(package) lemma seq_eq_sorted_perm_only<K>(a: Seq<K>, oa: Seq<K>, ob: Seq<K>)
    requires oa == ob
    requires seq_perm(a, ob)
    ensures seq_perm(a, oa)
{
    assert forall i in 0..oa.len() as int { oa[i] == ob[i] } by {};
    let mut k: int = 0;
    while k < a.len() as int
        invariant 0 <= k && k <= a.len() as int
        invariant forall q in 0..k {
            seq_count(a, a[q]) == seq_count(oa, a[q]) && seq_count(a, oa[q]) == seq_count(oa, oa[q])
        }
        decreases a.len() as int - k
    {
        seq_count_eq(oa, ob, a[k]);
        seq_perm_count(a, ob, a[k]);
        seq_count_eq(oa, ob, oa[k]);
        seq_perm_count(a, ob, oa[k]);
        k += 1;
    }
    seq_perm_intro(a, oa);
}

@always_inline
const fn simd_clean_v16_s3<K: SimdMax>(v2: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v2).subrange(0, 4), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(4, 8), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(8, 12), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(12, 16), 4)
    ensures |v3| seq_half_part4(simd_seq(v3).subrange(0, 4)) && seq_perm(
        simd_seq(v3).subrange(0, 4),
        simd_seq(v2).subrange(0, 4),
    )
    ensures |v3| seq_half_part4(simd_seq(v3).subrange(4, 8)) && seq_perm(
        simd_seq(v3).subrange(4, 8),
        simd_seq(v2).subrange(4, 8),
    )
    ensures |v3| seq_half_part4(simd_seq(v3).subrange(8, 12)) && seq_perm(
        simd_seq(v3).subrange(8, 12),
        simd_seq(v2).subrange(8, 12),
    )
    ensures |v3| seq_half_part4(simd_seq(v3).subrange(12, 16)) && seq_perm(
        simd_seq(v3).subrange(12, 16),
        simd_seq(v2).subrange(12, 16),
    )
    panics if false
{
    let m2 = Mask::<16>::from_array(
        [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true],
    );
    let s2 = swizzle(v2, [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13]);
    let v3 = m2.choose(v2.max(s2), v2.min(s2));
    simd_seq_props(v2);
    simd_seq_props(v3);
    bitonic_clean4_s2(simd_seq(v2).subrange(0, 4), simd_seq(v3).subrange(0, 4));
    bitonic_clean4_s2(simd_seq(v2).subrange(4, 8), simd_seq(v3).subrange(4, 8));
    bitonic_clean4_s2(simd_seq(v2).subrange(8, 12), simd_seq(v3).subrange(8, 12));
    bitonic_clean4_s2(simd_seq(v2).subrange(12, 16), simd_seq(v3).subrange(12, 16));
    return v3;
}

@always_inline
const fn simd_clean_v16_tail<K: SimdMax>(v2: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v2).subrange(0, 4), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(4, 8), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(8, 12), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(12, 16), 4)
    ensures |r| seq_sorted(simd_seq(r).subrange(0, 4)) && seq_perm(
        simd_seq(r).subrange(0, 4),
        simd_seq(v2).subrange(0, 4),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(4, 8)) && seq_perm(
        simd_seq(r).subrange(4, 8),
        simd_seq(v2).subrange(4, 8),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(8, 12)) && seq_perm(
        simd_seq(r).subrange(8, 12),
        simd_seq(v2).subrange(8, 12),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(12, 16)) && seq_perm(
        simd_seq(r).subrange(12, 16),
        simd_seq(v2).subrange(12, 16),
    )
    panics if false
{
    let v3 = simd_clean_v16_s3(v2);
    let r = simd_sort_v16_p1a(v3);
    simd_seq_props(v2);
    simd_seq_props(v3);
    simd_seq_props(r);
    perm_trans_cf(simd_seq(r).subrange(0, 4), simd_seq(v3).subrange(0, 4), simd_seq(v2).subrange(0, 4));
    perm_trans_cf(simd_seq(r).subrange(4, 8), simd_seq(v3).subrange(4, 8), simd_seq(v2).subrange(4, 8));
    perm_trans_cf(simd_seq(r).subrange(8, 12), simd_seq(v3).subrange(8, 12), simd_seq(v2).subrange(8, 12));
    perm_trans_cf(simd_seq(r).subrange(12, 16), simd_seq(v3).subrange(12, 16), simd_seq(v2).subrange(12, 16));
    return r;
}

@always_inline
const fn simd_clean_v16_halves<K: SimdMax>(v1: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v1).take(8), 8)
    requires seq_bitonic_up_to(simd_seq(v1).skip(8), 8)
    ensures |r| seq_sorted(simd_seq(r).take(8)) && seq_perm(simd_seq(r).take(8), simd_seq(v1).take(8))
    ensures |r| seq_sorted(simd_seq(r).skip(8)) && seq_perm(simd_seq(r).skip(8), simd_seq(v1).skip(8))
    panics if false
{
    let v2 = simd_clean_v16_s2(v1);
    let r = simd_clean_v16_tail(v2);
    assert seq_sorted(simd_seq(r).take(8)) && seq_perm(simd_seq(r).take(8), simd_seq(v1).take(8)) by {
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(r);
        let lo = simd_seq(v2).subrange(0, 4);
        let hi = simd_seq(v2).subrange(4, 8);
        let r0 = simd_seq(r).subrange(0, 4);
        let r1 = simd_seq(r).subrange(4, 8);
        let a0 = simd_seq(v1).subrange(0, 4);
        let a1 = simd_seq(v1).subrange(4, 8);
        assert simd_seq(v1).take(8) == a0.concat(a1) by {};
        seq_eq_sorted_perm_only(lo.concat(hi), a0.concat(a1), simd_seq(v1).take(8));
        bitonic_combine_cleaned(a0, a1, lo, hi, r0, r1);
        assert simd_seq(r).take(8) == r0.concat(r1) by {};
        seq_eq_sorted_perm(simd_seq(r).take(8), r0.concat(r1), simd_seq(v1).take(8), a0.concat(a1));
    };
    assert seq_sorted(simd_seq(r).skip(8)) && seq_perm(simd_seq(r).skip(8), simd_seq(v1).skip(8)) by {
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(r);
        let lo = simd_seq(v2).subrange(8, 12);
        let hi = simd_seq(v2).subrange(12, 16);
        let r0 = simd_seq(r).subrange(8, 12);
        let r1 = simd_seq(r).subrange(12, 16);
        let a0 = simd_seq(v1).subrange(8, 12);
        let a1 = simd_seq(v1).subrange(12, 16);
        assert simd_seq(v1).skip(8) == a0.concat(a1) by {};
        seq_eq_sorted_perm_only(lo.concat(hi), a0.concat(a1), simd_seq(v1).skip(8));
        bitonic_combine_cleaned(a0, a1, lo, hi, r0, r1);
        assert simd_seq(r).skip(8) == r0.concat(r1) by {};
        seq_eq_sorted_perm(simd_seq(r).skip(8), r0.concat(r1), simd_seq(v1).skip(8), a0.concat(a1));
    };
    return r;
}

@always_inline
const fn simd_clean_v16<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v), 16)
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let v1 = simd_clean_v16_s1(v);
    let r = simd_clean_v16_halves(v1);
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(r);
        let a = simd_seq(v).take(8);
        let b = simd_seq(v).skip(8);
        let lo = simd_seq(v1).take(8);
        let hi = simd_seq(v1).skip(8);
        let r0 = simd_seq(r).take(8);
        let r1 = simd_seq(r).skip(8);
        bitonic_combine_cleaned(a, b, lo, hi, r0, r1);
        assert simd_seq(r) == r0.concat(r1) by {};
        assert simd_seq(v) == a.concat(b) by {};
        seq_eq_sorted_perm(simd_seq(r), r0.concat(r1), simd_seq(v), a.concat(b));
    };
    return r;
}

lemma bitonic_sort4_stage1<K: SimdMax>(v: Seq<K>, a: Seq<K>)
    requires v.len() == 4 && a.len() == 4
    requires a[0] == if K::less(&v[0], &v[1]) {
        v[0]
    } else {
        v[1]
    }
    requires a[1] == if K::less(&v[1], &v[0]) {
        v[0]
    } else {
        v[1]
    }
    requires a[2] == if K::less(&v[2], &v[3]) {
        v[2]
    } else {
        v[3]
    }
    requires a[3] == if K::less(&v[3], &v[2]) {
        v[2]
    } else {
        v[3]
    }
    ensures !K::less(&a[1], &a[0]) && !K::less(&a[3], &a[2])
    ensures seq_perm(a, v)
    ensures seq_half_part4(v) ==> seq_sorted(a)
{
    let p0 = Seq::<K>::empty().push(v[0]).push(v[1]);
    let p1 = Seq::<K>::empty().push(v[2]).push(v[3]);
    let a0 = Seq::<K>::empty().push(a[0]).push(a[1]);
    let a1 = Seq::<K>::empty().push(a[2]).push(a[3]);
    let vv = p0.concat(p1);
    let aa = a0.concat(a1);
    assert v[0] == vv[0] && v[1] == vv[1] && v[2] == vv[2] && v[3] == vv[3] by {};
    assert a[0] == aa[0] && a[1] == aa[1] && a[2] == aa[2] && a[3] == aa[3] by {};
    assert v == vv by {};
    assert a == aa by {};
    cx2_pair_ok(v[0], v[1], a[0], a[1]);
    cx2_pair_ok(v[2], v[3], a[2], a[3]);
    seq_perm_concat(a0, a1, p0, p1);
    seq_eq_sorted_perm_only(aa, v, vv);
    seq_perm_sym(aa, v);
    seq_eq_sorted_perm_only(v, a, aa);
    seq_perm_sym(v, a);
    if seq_half_part4(v) {
        assert !K::less(&a[2], &a[1]) by {};
        let mut k: int = 0;
        while k < 3
            invariant 0 <= k && k <= 3
            invariant forall i in 0..k { !K::less(&a[i + 1], &a[i]) }
            decreases 3 - k
        {
            if k == 0 {
                assert !K::less(&a[1], &a[0]) by {};
            } else if k == 1 {
                assert !K::less(&a[2], &a[1]) by {};
            } else {
                assert !K::less(&a[3], &a[2]) by {};
            }
            k += 1;
        }
    }
}

lemma bitonic_sort4_s2<K: SimdMax>(a: Seq<K>, b: Seq<K>)
    requires a.len() == 4 && b.len() == 4
    requires !K::less(&a[1], &a[0]) && !K::less(&a[3], &a[2])
    requires b[0] == if K::less(&a[0], &a[3]) {
        a[0]
    } else {
        a[3]
    }
    requires b[3] == if K::less(&a[3], &a[0]) {
        a[0]
    } else {
        a[3]
    }
    requires b[1] == if K::less(&a[1], &a[2]) {
        a[1]
    } else {
        a[2]
    }
    requires b[2] == if K::less(&a[2], &a[1]) {
        a[1]
    } else {
        a[2]
    }
    ensures seq_half_part4(b)
    ensures seq_perm(b, a)
{
    let a0 = Seq::<K>::empty().push(a[0]).push(a[1]);
    let a1 = Seq::<K>::empty().push(a[2]).push(a[3]);
    let ra1 = Seq::<K>::empty().push(a[3]).push(a[2]);
    let lo = Seq::<K>::empty().push(b[0]).push(b[1]);
    let hi = Seq::<K>::empty().push(b[3]).push(b[2]);
    let hi_sw = Seq::<K>::empty().push(b[2]).push(b[3]);
    let aa = a0.concat(a1);
    let bb = lo.concat(hi_sw);
    assert a[0] == aa[0] && a[1] == aa[1] && a[2] == aa[2] && a[3] == aa[3] by {};
    assert b[0] == bb[0] && b[1] == bb[1] && b[2] == bb[2] && b[3] == bb[3] by {};
    assert a == aa by {};
    assert b == bb by {};
    assert seq_sorted(a0) && seq_sorted(a1) by {};
    assert seq_is_rev(ra1, a1) by {};
    cx2_pair_ok(a[0], a[3], b[0], b[3]);
    cx2_pair_ok(a[1], a[2], b[1], b[2]);
    assert seq_cx_pair(a0, ra1, lo, hi) by {};
    assert seq_is_rev(hi_sw, hi) by {};
    bitonic_rev_cx_half(a0, a1, ra1, lo, hi, hi_sw);
    seq_eq_sorted_perm_only(bb, a, aa);
    seq_perm_sym(bb, a);
    seq_eq_sorted_perm_only(a, b, bb);
    seq_perm_sym(a, b);
}

@always_inline
const fn simd_sort_v16_p1a<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    ensures |v1| !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    ensures |v1| !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    ensures |v1| !K::less(&simd_seq(v1)[9], &simd_seq(v1)[8]) && !K::less(&simd_seq(v1)[11], &simd_seq(v1)[10])
    ensures |v1| !K::less(&simd_seq(v1)[13], &simd_seq(v1)[12]) && !K::less(&simd_seq(v1)[15], &simd_seq(v1)[14])
    ensures |v1| seq_perm(simd_seq(v1).subrange(0, 4), simd_seq(v).subrange(0, 4))
    ensures |v1| seq_perm(simd_seq(v1).subrange(4, 8), simd_seq(v).subrange(4, 8))
    ensures |v1| seq_perm(simd_seq(v1).subrange(8, 12), simd_seq(v).subrange(8, 12))
    ensures |v1| seq_perm(simd_seq(v1).subrange(12, 16), simd_seq(v).subrange(12, 16))
    ensures |v1| seq_half_part4(simd_seq(v).subrange(0, 4)) ==> seq_sorted(simd_seq(v1).subrange(0, 4))
    ensures |v1| seq_half_part4(simd_seq(v).subrange(4, 8)) ==> seq_sorted(simd_seq(v1).subrange(4, 8))
    ensures |v1| seq_half_part4(simd_seq(v).subrange(8, 12)) ==> seq_sorted(simd_seq(v1).subrange(8, 12))
    ensures |v1| seq_half_part4(simd_seq(v).subrange(12, 16)) ==> seq_sorted(simd_seq(v1).subrange(12, 16))
    panics if false
{
    let m1 = Mask::<16>::from_array(
        [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true],
    );
    let s1 = swizzle(v, [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    simd_seq_props(v);
    simd_seq_props(v1);
    bitonic_sort4_stage1(simd_seq(v).subrange(0, 4), simd_seq(v1).subrange(0, 4));
    bitonic_sort4_stage1(simd_seq(v).subrange(4, 8), simd_seq(v1).subrange(4, 8));
    bitonic_sort4_stage1(simd_seq(v).subrange(8, 12), simd_seq(v1).subrange(8, 12));
    bitonic_sort4_stage1(simd_seq(v).subrange(12, 16), simd_seq(v1).subrange(12, 16));
    return v1;
}

@always_inline
const fn simd_sort_v16_p1b_s2<K: SimdMax>(v1: Simd<K, 16>) Simd<K, 16>
    requires !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    requires !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    requires !K::less(&simd_seq(v1)[9], &simd_seq(v1)[8]) && !K::less(&simd_seq(v1)[11], &simd_seq(v1)[10])
    requires !K::less(&simd_seq(v1)[13], &simd_seq(v1)[12]) && !K::less(&simd_seq(v1)[15], &simd_seq(v1)[14])
    ensures |v2| seq_half_part4(simd_seq(v2).subrange(0, 4)) && seq_perm(
        simd_seq(v2).subrange(0, 4),
        simd_seq(v1).subrange(0, 4),
    )
    ensures |v2| seq_half_part4(simd_seq(v2).subrange(4, 8)) && seq_perm(
        simd_seq(v2).subrange(4, 8),
        simd_seq(v1).subrange(4, 8),
    )
    ensures |v2| seq_half_part4(simd_seq(v2).subrange(8, 12)) && seq_perm(
        simd_seq(v2).subrange(8, 12),
        simd_seq(v1).subrange(8, 12),
    )
    ensures |v2| seq_half_part4(simd_seq(v2).subrange(12, 16)) && seq_perm(
        simd_seq(v2).subrange(12, 16),
        simd_seq(v1).subrange(12, 16),
    )
    panics if false
{
    let m2 = Mask::<16>::from_array(
        [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true],
    );
    let s2 = swizzle(v1, [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    simd_seq_props(v1);
    simd_seq_props(v2);
    bitonic_sort4_s2(simd_seq(v1).subrange(0, 4), simd_seq(v2).subrange(0, 4));
    bitonic_sort4_s2(simd_seq(v1).subrange(4, 8), simd_seq(v2).subrange(4, 8));
    bitonic_sort4_s2(simd_seq(v1).subrange(8, 12), simd_seq(v2).subrange(8, 12));
    bitonic_sort4_s2(simd_seq(v1).subrange(12, 16), simd_seq(v2).subrange(12, 16));
    return v2;
}

@always_inline
const fn simd_sort_v16_p1b<K: SimdMax>(v1: Simd<K, 16>) Simd<K, 16>
    requires !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    requires !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    requires !K::less(&simd_seq(v1)[9], &simd_seq(v1)[8]) && !K::less(&simd_seq(v1)[11], &simd_seq(v1)[10])
    requires !K::less(&simd_seq(v1)[13], &simd_seq(v1)[12]) && !K::less(&simd_seq(v1)[15], &simd_seq(v1)[14])
    ensures |r| seq_sorted(simd_seq(r).subrange(0, 4)) && seq_perm(
        simd_seq(r).subrange(0, 4),
        simd_seq(v1).subrange(0, 4),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(4, 8)) && seq_perm(
        simd_seq(r).subrange(4, 8),
        simd_seq(v1).subrange(4, 8),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(8, 12)) && seq_perm(
        simd_seq(r).subrange(8, 12),
        simd_seq(v1).subrange(8, 12),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(12, 16)) && seq_perm(
        simd_seq(r).subrange(12, 16),
        simd_seq(v1).subrange(12, 16),
    )
    panics if false
{
    let v2 = simd_sort_v16_p1b_s2(v1);
    let v3 = simd_sort_v16_p1a(v2);
    simd_seq_props(v1);
    simd_seq_props(v2);
    simd_seq_props(v3);
    perm_trans_cf(simd_seq(v3).subrange(0, 4), simd_seq(v2).subrange(0, 4), simd_seq(v1).subrange(0, 4));
    perm_trans_cf(simd_seq(v3).subrange(4, 8), simd_seq(v2).subrange(4, 8), simd_seq(v1).subrange(4, 8));
    perm_trans_cf(simd_seq(v3).subrange(8, 12), simd_seq(v2).subrange(8, 12), simd_seq(v1).subrange(8, 12));
    perm_trans_cf(simd_seq(v3).subrange(12, 16), simd_seq(v2).subrange(12, 16), simd_seq(v1).subrange(12, 16));
    return v3;
}

@always_inline
const fn simd_sort_v16_p1<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    ensures |r| seq_sorted(simd_seq(r).subrange(0, 4)) && seq_perm(
        simd_seq(r).subrange(0, 4),
        simd_seq(v).subrange(0, 4),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(4, 8)) && seq_perm(
        simd_seq(r).subrange(4, 8),
        simd_seq(v).subrange(4, 8),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(8, 12)) && seq_perm(
        simd_seq(r).subrange(8, 12),
        simd_seq(v).subrange(8, 12),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(12, 16)) && seq_perm(
        simd_seq(r).subrange(12, 16),
        simd_seq(v).subrange(12, 16),
    )
    panics if false
{
    let v1 = simd_sort_v16_p1a(v);
    let v3 = simd_sort_v16_p1b(v1);
    assert simd_seq(v).len() == 16 && simd_seq(v1).len() == 16 && simd_seq(v3).len() == 16 by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(v3);
    };

    assert seq_perm(simd_seq(v3).subrange(0, 4), simd_seq(v).subrange(0, 4)) && seq_perm(
        simd_seq(v3).subrange(4, 8),
        simd_seq(v).subrange(4, 8),
    ) && seq_perm(simd_seq(v3).subrange(8, 12), simd_seq(v).subrange(8, 12)) && seq_perm(
        simd_seq(v3).subrange(12, 16),
        simd_seq(v).subrange(12, 16),
    ) by {
        perm_trans_cf(simd_seq(v3).subrange(0, 4), simd_seq(v1).subrange(0, 4), simd_seq(v).subrange(0, 4));
        perm_trans_cf(simd_seq(v3).subrange(4, 8), simd_seq(v1).subrange(4, 8), simd_seq(v).subrange(4, 8));
        perm_trans_cf(simd_seq(v3).subrange(8, 12), simd_seq(v1).subrange(8, 12), simd_seq(v).subrange(8, 12));
        perm_trans_cf(simd_seq(v3).subrange(12, 16), simd_seq(v1).subrange(12, 16), simd_seq(v).subrange(12, 16));
    };
    return v3;
}

@always_inline
const fn simd_sort_v16_p2a<K: SimdMax>(v3: Simd<K, 16>) Simd<K, 16>
    requires seq_sorted(simd_seq(v3).subrange(0, 4))
    requires seq_sorted(simd_seq(v3).subrange(4, 8))
    requires seq_sorted(simd_seq(v3).subrange(8, 12))
    requires seq_sorted(simd_seq(v3).subrange(12, 16))
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).subrange(0, 4), 4)
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).subrange(4, 8), 4)
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).subrange(8, 12), 4)
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).subrange(12, 16), 4)
    ensures |v4| seq_perm(
        simd_seq(v4).subrange(0, 4).concat(simd_seq(v4).subrange(4, 8)),
        simd_seq(v3).subrange(0, 4).concat(simd_seq(v3).subrange(4, 8)),
    )
    ensures |v4| seq_perm(
        simd_seq(v4).subrange(8, 12).concat(simd_seq(v4).subrange(12, 16)),
        simd_seq(v3).subrange(8, 12).concat(simd_seq(v3).subrange(12, 16)),
    )
    ensures |v4| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v4).subrange(4, 8)[j], &simd_seq(v4).subrange(0, 4)[i]) }
    }
    ensures |v4| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v4).subrange(12, 16)[j], &simd_seq(v4).subrange(8, 12)[i]) }
    }
    panics if false
{
    let m4 = Mask::<16>::from_array(
        [false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true],
    );
    let s4 = swizzle(v3, [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]);
    let v4 = m4.choose(v3.max(s4), v3.min(s4));
    simd_seq_props(v3);
    simd_seq_props(v4);
    ghost let a0 = simd_seq(v3).subrange(0, 4);
    ghost let b0 = simd_seq(v3).subrange(4, 8);
    ghost let rb0 = Seq::<K>::empty().push(v3[7]).push(v3[6]).push(v3[5]).push(v3[4]);
    ghost let lo0 = simd_seq(v4).subrange(0, 4);
    ghost let hi_rev0 = Seq::<K>::empty().push(v4[7]).push(v4[6]).push(v4[5]).push(v4[4]);
    ghost let hi_sw0 = simd_seq(v4).subrange(4, 8);
    seq_is_rev_4(rb0, b0);
    seq_cx_pair_4(a0, rb0, lo0, hi_rev0);
    seq_is_rev_4(hi_sw0, hi_rev0);
    bitonic_rev_cx_half(a0, b0, rb0, lo0, hi_rev0, hi_sw0);
    ghost let a1 = simd_seq(v3).subrange(8, 12);
    ghost let b1 = simd_seq(v3).subrange(12, 16);
    ghost let rb1 = Seq::<K>::empty().push(v3[15]).push(v3[14]).push(v3[13]).push(v3[12]);
    ghost let lo1 = simd_seq(v4).subrange(8, 12);
    ghost let hi_rev1 = Seq::<K>::empty().push(v4[15]).push(v4[14]).push(v4[13]).push(v4[12]);
    ghost let hi_sw1 = simd_seq(v4).subrange(12, 16);
    seq_is_rev_4(rb1, b1);
    seq_cx_pair_4(a1, rb1, lo1, hi_rev1);
    seq_is_rev_4(hi_sw1, hi_rev1);
    bitonic_rev_cx_half(a1, b1, rb1, lo1, hi_rev1, hi_sw1);
    return v4;
}

@always_inline
const fn simd_sort_v16_p3a<K: SimdMax>(v6: Simd<K, 16>) Simd<K, 16>
    requires seq_sorted(simd_seq(v6).take(8))
    requires seq_sorted(simd_seq(v6).skip(8))
    ensures |v7| seq_bitonic_up_to(simd_seq(v7).take(8), 8)
    ensures |v7| seq_bitonic_up_to(simd_seq(v7).skip(8), 8)
    ensures |v7| seq_perm(
        simd_seq(v7).take(8).concat(simd_seq(v7).skip(8)),
        simd_seq(v6).take(8).concat(simd_seq(v6).skip(8)),
    )
    ensures |v7| forall i in 0..8 as int {
        forall j in 0..8 as int { !K::less(&simd_seq(v7).skip(8)[j], &simd_seq(v7).take(8)[i]) }
    }
    panics if false
{
    let m8 = Mask::<16>::from_array(
        [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true],
    );
    let s7 = swizzle(v6, [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
    let v7 = m8.choose(v6.max(s7), v6.min(s7));
    simd_seq_props(v6);
    simd_seq_props(v7);
    ghost let a = simd_seq(v6).take(8);
    ghost let b = simd_seq(v6).skip(8);
    ghost let rb = Seq::<K>::empty().push(v6[15]).push(v6[14]).push(v6[13]).push(v6[12]).push(v6[11]).push(v6[10]).push(
        v6[9],
    ).push(v6[8]);
    ghost let lo = simd_seq(v7).take(8);
    ghost let hi_rev = Seq::<K>::empty().push(v7[15]).push(v7[14]).push(v7[13]).push(v7[12]).push(v7[11]).push(v7[10]).push(
        v7[9],
    ).push(v7[8]);
    ghost let hi_sw = simd_seq(v7).skip(8);
    seq_is_rev_8(rb, b);
    seq_cx_pair_8(a, rb, lo, hi_rev);
    seq_is_rev_8(hi_sw, hi_rev);
    bitonic_rev_cx_half(a, b, rb, lo, hi_rev, hi_sw);
    return v7;
}

@always_inline
const fn simd_sort_v16<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let v3 = simd_sort_v16_p1(v);
    let v4 = simd_sort_v16_p2a(v3);
    let v6 = simd_clean_v16_tail(v4);
    assert seq_sorted(simd_seq(v6).take(8)) && seq_perm(simd_seq(v6).take(8), simd_seq(v).take(8)) by {
        simd_seq_props(v);
        simd_seq_props(v3);
        simd_seq_props(v4);
        simd_seq_props(v6);
        let a0 = simd_seq(v3).subrange(0, 4);
        let a1 = simd_seq(v3).subrange(4, 8);
        let lo = simd_seq(v4).subrange(0, 4);
        let hi = simd_seq(v4).subrange(4, 8);
        let r0 = simd_seq(v6).subrange(0, 4);
        let r1 = simd_seq(v6).subrange(4, 8);
        let o0 = simd_seq(v).subrange(0, 4);
        let o1 = simd_seq(v).subrange(4, 8);
        bitonic_combine_cleaned(a0, a1, lo, hi, r0, r1);
        seq_perm_concat(a0, a1, o0, o1);
        perm_trans_cf(r0.concat(r1), a0.concat(a1), o0.concat(o1));
        assert simd_seq(v6).take(8) == r0.concat(r1) by {};
        assert simd_seq(v).take(8) == o0.concat(o1) by {};
        seq_eq_sorted_perm(simd_seq(v6).take(8), r0.concat(r1), simd_seq(v).take(8), o0.concat(o1));
    };
    assert seq_sorted(simd_seq(v6).skip(8)) && seq_perm(simd_seq(v6).skip(8), simd_seq(v).skip(8)) by {
        simd_seq_props(v);
        simd_seq_props(v3);
        simd_seq_props(v4);
        simd_seq_props(v6);
        let a0 = simd_seq(v3).subrange(8, 12);
        let a1 = simd_seq(v3).subrange(12, 16);
        let lo = simd_seq(v4).subrange(8, 12);
        let hi = simd_seq(v4).subrange(12, 16);
        let r0 = simd_seq(v6).subrange(8, 12);
        let r1 = simd_seq(v6).subrange(12, 16);
        let o0 = simd_seq(v).subrange(8, 12);
        let o1 = simd_seq(v).subrange(12, 16);
        bitonic_combine_cleaned(a0, a1, lo, hi, r0, r1);
        seq_perm_concat(a0, a1, o0, o1);
        perm_trans_cf(r0.concat(r1), a0.concat(a1), o0.concat(o1));
        assert simd_seq(v6).skip(8) == r0.concat(r1) by {};
        assert simd_seq(v).skip(8) == o0.concat(o1) by {};
        seq_eq_sorted_perm(simd_seq(v6).skip(8), r0.concat(r1), simd_seq(v).skip(8), o0.concat(o1));
    };
    let v7 = simd_sort_v16_p3a(v6);
    let r = simd_clean_v16_halves(v7);
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v6);
        simd_seq_props(v7);
        simd_seq_props(r);
        let a = simd_seq(v6).take(8);
        let b = simd_seq(v6).skip(8);
        let lo = simd_seq(v7).take(8);
        let hi = simd_seq(v7).skip(8);
        let r0 = simd_seq(r).take(8);
        let r1 = simd_seq(r).skip(8);
        let o0 = simd_seq(v).take(8);
        let o1 = simd_seq(v).skip(8);
        bitonic_combine_cleaned(a, b, lo, hi, r0, r1);
        seq_perm_concat(a, b, o0, o1);
        perm_trans_cf(r0.concat(r1), a.concat(b), o0.concat(o1));
        assert simd_seq(r) == r0.concat(r1) by {};
        assert simd_seq(v) == o0.concat(o1) by {};
        seq_eq_sorted_perm(simd_seq(r), r0.concat(r1), simd_seq(v), o0.concat(o1));
    };
    return r;
}

// 16-lane `SimdBitonic` lane-reversal and intra-vector bitonic sort primitives.
struct SimdBitonic16 {}

extend<K: SimdMax> SimdBitonic16 as SimdBitonic<K, 16> {
    @always_inline
    pub const fn rev(v: Simd<K, 16>) Simd<K, 16> {
        let r = swizzle(v, [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
        simd_rev16(r, v);
        return r;
    }

    @always_inline
    pub const fn clean(v: Simd<K, 16>) Simd<K, 16> {
        return simd_clean_v16(v);
    }
}

@always_inline
const fn simd_store_v16_64<T: SimdMax>(
    v: []mut T,
    lo: usize,
    hi: usize,
    r0: Simd<T, 16>,
    r1: Simd<T, 16>,
    r2: Simd<T, 16>,
    r3: Simd<T, 16>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 32 && hi - lo <= 64
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..64 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == v.view()[lo as int + q]
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    simd_store_v16_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 16, lo as int, hi as int);
    simd_store_v16_at(v, lo + 16, r1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 16, lo as int + 32, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    let out: [T; 32] = [
        r2[0],
        r2[1],
        r2[2],
        r2[3],
        r2[4],
        r2[5],
        r2[6],
        r2[7],
        r2[8],
        r2[9],
        r2[10],
        r2[11],
        r2[12],
        r2[13],
        r2[14],
        r2[15],
        r3[0],
        r3[1],
        r3[2],
        r3[3],
        r3[4],
        r3[5],
        r3[6],
        r3[7],
        r3[8],
        r3[9],
        r3[10],
        r3[11],
        r3[12],
        r3[13],
        r3[14],
        r3[15],
    ];
    simd_store_tail::<T, 32>(v, lo + 32, hi, out);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s2, lo as int + 32, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s2, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r1), s2, sf, lo as int + 32, hi as int, lo as int + 16, n as int - 16);
    seq_eq_outside_widen(sf, s2, lo as int + 32, hi as int, lo as int + 16, hi as int);
    seq_eq_outside_widen(s2, s1, lo as int + 16, lo as int + 32, lo as int + 16, hi as int);
    seq_eq_outside_trans(sf, s2, s1, lo as int + 16, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 16, hi as int, lo as int, n as int);
    simd_v16_direct_match(r2, sf, lo as int + 32, n as int - 32);
    simd_v16_direct_match(r3, sf, lo as int + 48, n as int - 48);
    seq_cat4_direct_match(simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3), sf, lo as int, n as int);
}

const fn simd_sort_small_v16_64<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 32 && hi - lo <= 64
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let a_in0 = simd_load_v16_at(v, lo);
    let a_in1 = simd_load_v16_at(v, lo + 16);
    simd_v16_pad_match(a_in0, n as int, max_val);
    simd_v16_pad_match(a_in1, n as int - 16, max_val);
    let sa0 = simd_sort_v16(a_in0);
    let sa1 = simd_sort_v16(a_in1);
    let (a0, a1) = simd_merge2::<T, 16, SimdBitonic16>(sa0, sa1);
    let (b_in0, b_in1) = simd_load_tail2_v16(v, lo + 32, hi, max_val);
    seq_cat4_direct_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(b_in0), simd_seq(b_in1), s0, lo as int, n as int);
    seq_cat4_pad_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(b_in0), simd_seq(b_in1), n as int, max_val);
    let sb0 = simd_sort_v16(b_in0);
    let sb1 = simd_sort_v16(b_in1);
    let (b0, b1) = simd_merge2::<T, 16, SimdBitonic16>(sb0, sb1);
    let (r0, r1, r2, r3) = simd_merge4::<T, 16, SimdBitonic16>(a0, a1, b0, b1);
    simd_store_v16_64(v, lo, hi, r0, r1, r2, r3);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        let sa_in = simd_seq(a_in0).concat(simd_seq(a_in1));
        let sb_in = simd_seq(b_in0).concat(simd_seq(b_in1));
        let padded = sa_in.concat(sb_in);
        let sorted_k = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        seq_perm_concat(simd_seq(sa0), simd_seq(sa1), simd_seq(a_in0), simd_seq(a_in1));
        perm_trans_cf(simd_seq(a0).concat(simd_seq(a1)), simd_seq(sa0).concat(simd_seq(sa1)), sa_in);
        seq_perm_concat(simd_seq(sb0), simd_seq(sb1), simd_seq(b_in0), simd_seq(b_in1));
        perm_trans_cf(simd_seq(b0).concat(simd_seq(b1)), simd_seq(sb0).concat(simd_seq(sb1)), sb_in);
        seq_perm_concat(simd_seq(a0).concat(simd_seq(a1)), simd_seq(b0).concat(simd_seq(b1)), sa_in, sb_in);
        perm_trans_cf(sorted_k, simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))), padded);
        simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v16_32<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0_in = simd_load_v16_at(v, lo);
    let v0 = simd_sort_v16(v0_in);
    let v1_in = simd_load_tail_v16(v, lo + 16, hi, max_val);
    let v1 = simd_sort_v16(v1_in);
    let (r0, r1) = simd_merge2::<T, 16, SimdBitonic16>(v0, v1);
    simd_store_v16_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 16, lo as int, hi as int);
    simd_store_tail::<T, 16>(v, lo + 16, hi, r1.to_array());
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s1, lo as int + 16, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s1, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 16, hi as int, lo as int, n as int);

    assert seq_eq_outside(sf, s0, lo as int, hi as int) && seq_perm(sf, s0) && seq_sorted_range::<T, OrdLess<T>>(
        sf,
        lo as int,
        hi as int,
    ) by {
        simd_v16_pad_match(v0_in, n as int, max_val);
        simd_v16_direct_match(r1, sf, lo as int + 16, n as int - 16);
        let padded = simd_seq(v0_in).concat(simd_seq(v1_in));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1));
        seq_perm_concat(simd_seq(v0), simd_seq(v1), simd_seq(v0_in), simd_seq(v1_in));
        perm_trans_cf(sorted_k, simd_seq(v0).concat(simd_seq(v1)), padded);
        seq_cat2_direct_match(simd_seq(v0_in), simd_seq(v1_in), s0, lo as int, n as int);
        seq_cat2_pad_match(simd_seq(v0_in), simd_seq(v1_in), n as int, max_val);
        seq_cat2_direct_match(simd_seq(r0), simd_seq(r1), sf, lo as int, n as int);
        simd_sort_finish_padded_direct(s0, sf, lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v16<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo <= 64
    requires max_val == T::max_spec()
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
        if a > b {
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
    if n <= 16 {
        let v_in = simd_load_tail_v16(v, lo, hi, max_val);
        let r = simd_sort_v16(v_in);
        simd_store_tail::<T, 16>(v, lo, hi, r.to_array());
        seq_take_skip_from_eq_outside(v.view(), s0, lo as int, hi as int);

        assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
            T,
            OrdLess<T>
        >(v.view(), lo as int, hi as int) by {
            simd_v16_direct_match(r, v.view(), lo as int, n as int);
            simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, simd_seq(v_in), simd_seq(r), max_val);
        };
        return;
    }
    if n <= 32 {
        simd_sort_small_v16_32(v, lo, hi, max_val);
        return;
    }
    simd_sort_small_v16_64(v, lo, hi, max_val);
}

pub(package) lemma seq_count_le_len<T>(s: Seq<T>, x: T)
    ensures seq_count(s, x) <= s.len()
    decreases s.len()
{
    if s.len() > 0 {
        seq_count_le_len(s.take(s.len() - 1), x);
    }
}

lemma seq_count_fill_range<T>(s0: Seq<T>, s1: Seq<T>, pos: int, len: int, val: T, x: T)
    requires 0 <= pos && 0 <= len && pos + len <= s0.len() && s1.len() == s0.len()
    requires forall q in 0..pos { s1[q] == s0[q] }
    requires forall q in pos..pos + len { s1[q] == val }
    ensures seq_count(s1.take(pos + len), x) as int == seq_count(s0.take(pos), x) as int + if val == x {
        len
    } else {
        0
    }
{
    assert s1.take(pos) == s0.take(pos) by {};
    let mut k: int = 0;
    while k < len
        invariant 0 <= k && k <= len
        invariant seq_count(s1.take(pos + k), x) as int == seq_count(s0.take(pos), x) as int + if val == x {
            k
        } else {
            0
        }
        decreases len - k
    {
        assert s1.take(pos + k + 1) == s1.take(pos + k).push(val) by {};
        seq_count_push(s1.take(pos + k), val, x);
        k += 1;
    }
}

@always_inline
const fn simd_fill_bucket<T: SimdInt + Copy>(v: []mut T, pos0: usize, count: usize, val: T)
    requires pos0 <= v.len() && count <= v.len() - pos0
    ensures v.view().len() == old(v.view()).len()
    ensures forall q in 0..pos0 as int { v.view()[q] == old(v.view())[q] }
    ensures forall q in pos0 as int..(pos0 + count) as int { v.view()[q] == val }
    panics if false
{
    ghost let s0 = v.view();
    let target = pos0 + count;
    let mut pos = pos0;
    let mut c = count;
    if c >= 16 {
        let sv = Simd::<T, 16>::splat(val);
        while c >= 16
            invariant pos0 <= pos && pos <= target && c == target - pos && target <= v.len() && v.view().len() == s0.len()
            invariant forall q in 0..pos0 as int { v.view()[q] == s0[q] }
            invariant forall q in pos0 as int..pos as int { v.view()[q] == val }
            decreases c
        {
            unsafe store_unaligned(v.ptr + pos, sv);
            pos = pos.wrapping_add(16);
            c = c.wrapping_sub(16);
        }
    }
    while c > 0
        invariant pos0 <= pos && pos <= target && c == target - pos && target <= v.len() && v.view().len() == s0.len()
        invariant forall q in 0..pos0 as int { v.view()[q] == s0[q] }
        invariant forall q in pos0 as int..pos as int { v.view()[q] == val }
        decreases c
    {
        unsafe v.ptr[pos] = val;
        pos = pos.wrapping_add(1);
        c = c.wrapping_sub(1);
    }
}

spec fn seq_count_lt_u8(s: Seq<u8>, lim: int) nat
    decreases s.len()
{
    if s.len() == 0 {
        return 0;
    }
    let rest = seq_count_lt_u8(s.take(s.len() - 1), lim);
    return if s[s.len() - 1] as int < lim {
        rest + 1
    } else {
        rest
    };
}

lemma seq_count_lt_u8_props(s: Seq<u8>, b: int)
    requires 0 <= b && b < 256
    ensures seq_count_lt_u8(s, 0) == 0
    ensures seq_count_lt_u8(s, 256) == s.len()
    ensures seq_count_lt_u8(s, b + 1) == seq_count_lt_u8(s, b) + seq_count(s, b as u8)
    ensures seq_count_lt_u8(s, b + 1) <= s.len()
    decreases s.len()
{
    if s.len() > 0 {
        seq_count_lt_u8_props(s.take(s.len() - 1), b);
    }
}

spec fn i8_bucket(x: i8) int {
    return x as int + 128;
}

spec fn bucket_i8(b: int) i8 {
    return (b - 128) as i8;
}

lemma i8_xor80_props(x: i8, b: usize)
    requires b < 256
    ensures ((x as u8 ^ 0x80u8) as usize) as int == i8_bucket(x)
    ensures (b as u8 ^ 0x80u8) as i8 == bucket_i8(b as int)
{
    if x < 0 {
        assert (x as u8) as int == x as int + 256 by {};
        assert (x as u8 ^ 0x80u8) as int == x as int + 128 by {};
    } else {
        assert (x as u8) as int == x as int by {};
        assert (x as u8 ^ 0x80u8) as int == x as int + 128 by {};
    }
    if b < 128 {
        assert (b as u8 ^ 0x80u8) as int == b as int + 128 by {};
        assert ((b as u8 ^ 0x80u8) as i8) as int == b as int - 128 by {};
    } else {
        assert (b as u8 ^ 0x80u8) as int == b as int - 128 by {};
        assert ((b as u8 ^ 0x80u8) as i8) as int == b as int - 128 by {};
    }
}

spec fn seq_count_lt_i8(s: Seq<i8>, lim: int) nat
    decreases s.len()
{
    if s.len() == 0 {
        return 0;
    }
    let rest = seq_count_lt_i8(s.take(s.len() - 1), lim);
    return if i8_bucket(s[s.len() - 1]) < lim {
        rest + 1
    } else {
        rest
    };
}

lemma seq_count_lt_i8_props(s: Seq<i8>, b: int)
    requires 0 <= b && b < 256
    ensures seq_count_lt_i8(s, 0) == 0
    ensures seq_count_lt_i8(s, 256) == s.len()
    ensures seq_count_lt_i8(s, b + 1) == seq_count_lt_i8(s, b) + seq_count(s, bucket_i8(b))
    ensures seq_count_lt_i8(s, b + 1) <= s.len()
    decreases s.len()
{
    if s.len() > 0 {
        seq_count_lt_i8_props(s.take(s.len() - 1), b);
    }
}

lemma hist_update_u8(c0: [usize; 256], c1: [usize; 256], s0: Seq<u8>, i: int, x: u8)
    requires 0 <= i && i < s0.len() && s0[i] == x
    requires forall k in 0..256 as int { c0[k as usize] as int == seq_count(s0.take(i), k as u8) as int }
    requires c1[x as usize] as int == c0[x as usize] as int + 1
    requires forall k in 0..256 as int { k != x as int ==> c1[k as usize] == c0[k as usize] }
    ensures forall k in 0..256 as int { c1[k as usize] as int == seq_count(s0.take(i + 1), k as u8) as int }
{
    assert s0.take(i + 1) == s0.take(i).push(x) by {};
    let mut q: int = 0;
    while q < 256
        invariant 0 <= q && q <= 256
        invariant forall t in 0..q { c1[t as usize] as int == seq_count(s0.take(i + 1), t as u8) as int }
        decreases 256 - q
    {
        seq_count_push(s0.take(i), x, q as u8);
        assert c0[q as usize] as int == seq_count(s0.take(i), q as u8) as int by {};
        if q == x as int {
            assert q as usize == x as usize && q as u8 == x by {};
        } else {
            assert q as u8 != x && c1[q as usize] == c0[q as usize] by {};
        }
        q += 1;
    }
}

@always_inline
const fn simd_count_hist_u8(v: []mut u8, counts: &mut [usize; 256])
    requires forall k in 0..256 as int { (*counts)[k as usize] == 0 }
    ensures v.view() == old(v.view())
    ensures forall k in 0..256 as int { (*counts)[k as usize] as int == seq_count(v.view(), k as u8) as int }
    panics if false
{
    ghost let s0 = v.view();
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n && v.view() == s0
        invariant forall k in 0..256 as int {
            (*counts)[k as usize] as int == seq_count(s0.take(i as int), k as u8) as int
        }
        decreases n - i
    {
        let x = v[i];
        let b = x as usize;
        seq_count_le_len(s0.take(i as int), x);
        ghost let bi = b as int;
        assert 0 <= bi && bi < 256 && bi as usize == b && bi as u8 == x by {};
        assert (*counts)[bi as usize] as int == seq_count(s0.take(i as int), bi as u8) as int by {};
        ghost let c_before = *counts;
        assert c_before[b] <= i by {};
        (*counts)[b] = (*counts)[b].wrapping_add(1);
        hist_update_u8(c_before, *counts, s0, i as int, x);
        i += 1;
    }
    assert s0.take(n as int) == s0 by {};
}

lemma seq_count_fill_u8_all(sb: Seq<u8>, sn: Seq<u8>, pos: int, c: int, val: u8)
    requires 0 <= pos && 0 <= c && pos + c <= sb.len() as int && sn.len() == sb.len()
    requires forall i in 0..pos { sn[i] == sb[i] }
    requires forall i in pos..pos + c { sn[i] == val }
    ensures forall k in 0..256 as int {
        seq_count(sn.take(pos + c), k as u8) as int == seq_count(sb.take(pos), k as u8) as int + if val == k as u8 {
            c
        } else {
            0
        }
    }
{
    let mut q: int = 0;
    while q < 256
        invariant 0 <= q && q <= 256
        invariant forall t in 0..q {
            seq_count(sn.take(pos + c), t as u8) as int == seq_count(sb.take(pos), t as u8) as int + if val == t as u8 {
                c
            } else {
                0
            }
        }
        decreases 256 - q
    {
        seq_count_fill_range(sb, sn, pos, c, val, q as u8);
        q += 1;
    }
}

pub(package) const fn simd_sort_count_u8(v: []mut u8)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    ghost let s0 = v.view();
    let n = v.len();
    if n <= 64 {
        simd_sort_small_v16(v, 0, n, u8::MAX);
        seq_sorted_range_to_ord::<u8>(v.view());
        return;
    }
    if simd_is_sorted_vec::<u8, u8, 16, SimdIntOrder<u8, 16>>(
        unsafe Slice::<u8> { ptr: v.ptr, len: n },
        0,
        n,
        SimdIntOrder::<u8, 16> { max_val: u8::MAX },
    ) {
        seq_perm_refl(s0);
        seq_sorted_range_to_ord::<u8>(v.view());
        return;
    }
    let mut counts: [usize; 256] = [0; 256];
    simd_count_hist_u8(v, &mut counts);
    seq_count_lt_u8_props(s0, 0);
    let mut pos: usize = 0;
    let mut b: usize = 0;
    while b < 256
        invariant b <= 256 && v.view().len() == n as int
        invariant pos as int == seq_count_lt_u8(s0, b as int) as int && pos <= n
        invariant forall k in 0..256 as int { counts[k as usize] as int == seq_count(s0, k as u8) as int }
        invariant forall q in 0..pos as int { v.view()[q] as int < b as int }
        invariant forall q in 0..pos as int - 1 { !u8::less(&v.view()[q + 1], &v.view()[q]) }
        invariant forall k in 0..b as int { seq_count(v.view().take(pos as int), k as u8) == seq_count(s0, k as u8) }
        invariant forall k in b as int..256 { seq_count(v.view().take(pos as int), k as u8) == 0 }
        decreases 256 - b
    {
        seq_count_lt_u8_props(s0, b as int);
        let c = counts[b];
        if c > 0 {
            let val = b as u8;
            ghost let sb = v.view();
            simd_fill_bucket(v, pos, c, val);
            seq_count_fill_u8_all(sb, v.view(), pos as int, c as int, val);
            pos = pos.wrapping_add(c);
        }
        b += 1;
    }
    assert v.view().take(pos as int) == v.view() by {};
    seq_perm_intro(v.view(), s0);
}

lemma seq_perm_from_i8_counts(a: Seq<i8>, b: Seq<i8>)
    requires a.len() == b.len()
    requires forall k in 0..256 as int { seq_count(a, bucket_i8(k)) == seq_count(b, bucket_i8(k)) }
    ensures seq_perm(a, b)
{
    let n = a.len();
    let mut q: int = 0;
    while q < n
        invariant 0 <= q && q <= n
        invariant forall t in 0..q {
            seq_count(a, a[t]) == seq_count(b, a[t]) && seq_count(a, b[t]) == seq_count(b, b[t])
        }
        decreases n - q
    {
        let k1 = i8_bucket(a[q]);
        assert 0 <= k1 && k1 < 256 && bucket_i8(k1) == a[q] by {};
        assert seq_count(a, bucket_i8(k1)) == seq_count(b, bucket_i8(k1)) by {};
        let k2 = i8_bucket(b[q]);
        assert 0 <= k2 && k2 < 256 && bucket_i8(k2) == b[q] by {};
        assert seq_count(a, bucket_i8(k2)) == seq_count(b, bucket_i8(k2)) by {};
        q += 1;
    }
    seq_perm_intro(a, b);
}

lemma hist_update_i8(c0: [usize; 256], c1: [usize; 256], s0: Seq<i8>, i: int, x: i8, bi: int)
    requires 0 <= i && i < s0.len() && s0[i] == x && 0 <= bi && bi < 256 && bi == i8_bucket(x)
    requires forall k in 0..256 as int { c0[k as usize] as int == seq_count(s0.take(i), bucket_i8(k)) as int }
    requires c1[bi as usize] as int == c0[bi as usize] as int + 1
    requires forall k in 0..256 as int { k != bi ==> c1[k as usize] == c0[k as usize] }
    ensures forall k in 0..256 as int { c1[k as usize] as int == seq_count(s0.take(i + 1), bucket_i8(k)) as int }
{
    assert s0.take(i + 1) == s0.take(i).push(x) by {};
    let mut q: int = 0;
    while q < 256
        invariant 0 <= q && q <= 256
        invariant forall t in 0..q { c1[t as usize] as int == seq_count(s0.take(i + 1), bucket_i8(t)) as int }
        decreases 256 - q
    {
        seq_count_push(s0.take(i), x, bucket_i8(q));
        assert c0[q as usize] as int == seq_count(s0.take(i), bucket_i8(q)) as int by {};
        if q == bi {
            assert bucket_i8(q) == x by {};
        } else {
            assert bucket_i8(q) != x && c1[q as usize] == c0[q as usize] by {};
        }
        q += 1;
    }
}

lemma writeback_step_i8(sb: Seq<i8>, sn: Seq<i8>, s0: Seq<i8>, pos: int, c: int, b: int, val: i8)
    requires 0 <= b && b < 256 && val == bucket_i8(b)
    requires 0 <= pos && 0 < c && pos + c <= s0.len() && sb.len() == s0.len() && sn.len() == s0.len()
    requires c == seq_count(s0, bucket_i8(b)) as int
    requires forall q in 0..pos { sn[q] == sb[q] && i8_bucket(sb[q]) < b }
    requires forall q in 0..pos - 1 { !i8::less(&sb[q + 1], &sb[q]) }
    requires forall q in pos..pos + c { sn[q] == val }
    requires forall k in 0..b { seq_count(sb.take(pos), bucket_i8(k)) == seq_count(s0, bucket_i8(k)) }
    requires forall k in b..256 { seq_count(sb.take(pos), bucket_i8(k)) == 0 }
    ensures forall q in 0..pos + c { i8_bucket(sn[q]) < b + 1 }
    ensures forall q in 0..pos + c - 1 { !i8::less(&sn[q + 1], &sn[q]) }
    ensures forall k in 0..b + 1 { seq_count(sn.take(pos + c), bucket_i8(k)) == seq_count(s0, bucket_i8(k)) }
    ensures forall k in b + 1..256 { seq_count(sn.take(pos + c), bucket_i8(k)) == 0 }
{
    let mut q: int = 0;
    while q < 256
        invariant 0 <= q && q <= 256
        invariant forall k in 0..q {
            (k < b + 1 ==> seq_count(sn.take(pos + c), bucket_i8(k)) == seq_count(s0, bucket_i8(k))) && (k >= b + 1 ==> seq_count(
                sn.take(pos + c),
                bucket_i8(k),
            ) == 0)
        }
        decreases 256 - q
    {
        seq_count_fill_range(sb, sn, pos, c, val, bucket_i8(q));
        if q < b {
            assert bucket_i8(q) != val by {};
        } else if q == b {
            assert bucket_i8(q) == val && seq_count(sb.take(pos), bucket_i8(b)) == 0 by {};
        } else {
            assert bucket_i8(q) != val && seq_count(sb.take(pos), bucket_i8(q)) == 0 by {};
        }
        q += 1;
    }
}

@always_inline
const fn simd_count_hist_i8(v: []mut i8, counts: &mut [usize; 256])
    requires forall k in 0..256 as int { (*counts)[k as usize] == 0 }
    ensures v.view() == old(v.view())
    ensures forall k in 0..256 as int { (*counts)[k as usize] as int == seq_count(v.view(), bucket_i8(k)) as int }
    panics if false
{
    ghost let s0 = v.view();
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n && v.view() == s0
        invariant forall k in 0..256 as int {
            (*counts)[k as usize] as int == seq_count(s0.take(i as int), bucket_i8(k)) as int
        }
        decreases n - i
    {
        let x = v[i];
        let b = (x as u8 ^ 0x80u8) as usize;
        i8_xor80_props(x, 0);
        seq_count_le_len(s0.take(i as int), x);
        ghost let bi = b as int;
        assert 0 <= bi && bi < 256 && bi as usize == b && bucket_i8(bi) == x by {};
        assert (*counts)[bi as usize] as int == seq_count(s0.take(i as int), bucket_i8(bi)) as int by {};
        ghost let c_before = *counts;
        assert c_before[b] <= i by {};
        (*counts)[b] = (*counts)[b].wrapping_add(1);
        hist_update_i8(c_before, *counts, s0, i as int, x, bi);
        i += 1;
    }
    assert s0.take(n as int) == s0 by {};
}

pub(package) const fn simd_sort_count_i8(v: []mut i8)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    ghost let s0 = v.view();
    let n = v.len();
    if n <= 64 {
        simd_sort_small_v16(v, 0, n, i8::MAX);
        seq_sorted_range_to_ord::<i8>(v.view());
        return;
    }
    if simd_is_sorted_vec::<i8, i8, 16, SimdIntOrder<i8, 16>>(
        unsafe Slice::<i8> { ptr: v.ptr, len: n },
        0,
        n,
        SimdIntOrder::<i8, 16> { max_val: i8::MAX },
    ) {
        seq_perm_refl(s0);
        seq_sorted_range_to_ord::<i8>(v.view());
        return;
    }
    let mut counts: [usize; 256] = [0; 256];
    simd_count_hist_i8(v, &mut counts);
    seq_count_lt_i8_props(s0, 0);
    let mut pos: usize = 0;
    let mut b: usize = 0;
    while b < 256
        invariant b <= 256 && v.view().len() == n as int
        invariant pos as int == seq_count_lt_i8(s0, b as int) as int && pos <= n
        invariant forall k in 0..256 as int { counts[k as usize] as int == seq_count(s0, bucket_i8(k)) as int }
        invariant forall q in 0..pos as int { i8_bucket(v.view()[q]) < b as int }
        invariant forall q in 0..pos as int - 1 { !i8::less(&v.view()[q + 1], &v.view()[q]) }
        invariant forall k in 0..b as int {
            seq_count(v.view().take(pos as int), bucket_i8(k)) == seq_count(s0, bucket_i8(k))
        }
        invariant forall k in b as int..256 { seq_count(v.view().take(pos as int), bucket_i8(k)) == 0 }
        decreases 256 - b
    {
        seq_count_lt_i8_props(s0, b as int);
        let c = counts[b];
        if c > 0 {
            let val = (b as u8 ^ 0x80u8) as i8;
            i8_xor80_props(val, b);
            ghost let sb = v.view();
            simd_fill_bucket(v, pos, c, val);
            writeback_step_i8(sb, v.view(), s0, pos as int, c as int, b as int, val);
            pos = pos.wrapping_add(c);
        }
        b += 1;
    }
    assert v.view().take(pos as int) == v.view() by {};
    seq_perm_from_i8_counts(v.view(), s0);
}
