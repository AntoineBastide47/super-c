// Stable radix sort, median-of-medians selection, dedup, rotate, and bisect.
import std::spec::seq as *;
import std::spec::arith as arith;

spec fn radix_type_ok<T>(signed: bool) bool {
    return if signed {
        type_info::<T>().kind == TypeTag::Int || type_info::<T>().kind == TypeTag::Float && (sizeof(T) == 4 || sizeof(T) == 8)
    } else {
        type_info::<T>().kind == TypeTag::Uint
    };
}

@trusted
spec fn radix_key<T>(x: &T, signed: bool) u64;

@trusted
@always_inline
const fn read_radix_key<T>(v: []mut T, i: usize, signed: bool) u64
    requires i < v.len() && sizeof(T) > 0 && sizeof(T) <= 8
    ensures |k| k == radix_key::<T>(&v.view()[i as int], signed)
    ensures v.view() == old(v.view())
    panics if false
{
    let sz = sizeof(T);
    let mut k: u64 = 0;
    unsafe {
        memcpy(&mut k, v.ptr + i, sz);
    }
    if !signed {
        return k;
    }
    if type_info::<T>().kind == TypeTag::Float {
        if sz == 4 {
            let b = k as u32;
            let mask: u32 = if b >> 31 != 0 {
                0xFFFF_FFFFu32
            } else {
                0x8000_0000u32
            };
            return b ^ mask;
        }
        let mask: u64 = if k >> 63 != 0 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            0x8000_0000_0000_0000u64
        };
        return k ^ mask;
    }
    return k ^ 1u64 << (sz * 8 - 1) as u32;
}

spec fn pow256(d: int) int {
    return if d <= 0 {
        1
    } else if d == 1 {
        256
    } else if d == 2 {
        65536
    } else if d == 3 {
        16777216
    } else if d == 4 {
        4294967296
    } else if d == 5 {
        1099511627776
    } else if d == 6 {
        281474976710656
    } else if d == 7 {
        72057594037927936
    } else {
        18446744073709551616
    };
}

spec fn radix_byte(k: u64, d: int) int
    requires 0 <= d && d < 8
{
    return (k >> (d * 8) as u32 & 0xFFu64) as int;
}

spec fn radix_low(k: u64, d: int) int
    requires 0 <= d && d <= 8
{
    return k as int % pow256(d);
}

@trusted
lemma radix_byte_div_mod(k: u64, d: int)
    requires 0 <= d && d < 8
    ensures 0 <= radix_byte(k, d) && radix_byte(k, d) < 256
    ensures radix_byte(k, d) == k as int / pow256(d) % 256;

lemma radix_low_step_one(a: u64, d: int)
    requires 0 <= d && d < 8
    ensures pow256(d + 1) == pow256(d) * 256
    ensures 0 <= radix_low(a, d) && radix_low(a, d) < pow256(d)
    ensures radix_low(a, d + 1) == radix_low(a, d) + radix_byte(a, d) * pow256(d)
{
    radix_byte_div_mod(a, d);
    let p = pow256(d);
    let p1 = pow256(d + 1);
    assert p > 0 && p1 == p * 256 by {};
    let q = a as int / p;
    let r = a as int % p;
    arith::div_mod(a as int, p);
    let q2 = q / 256;
    let b = q % 256;
    arith::div_mod(q, 256);
    assert a as int == q2 * p1 + (r + b * p) by {};
    arith::mul_nonneg(b, p);
    arith::mul_le(b, 255, p);
    assert 0 <= r + b * p && r + b * p < p1 by {};
    arith::mod_unique(a as int, q2, r + b * p, p1);
}

lemma radix_low_step(a: u64, b: u64, d: int)
    requires 0 <= d && d < 8
    ensures radix_byte(a, d) < radix_byte(b, d) ==> radix_low(a, d + 1) < radix_low(b, d + 1)
    ensures radix_byte(a, d) == radix_byte(b, d) && radix_low(a, d) <= radix_low(b, d) ==> radix_low(a, d + 1) <= radix_low(
        b,
        d + 1,
    )
{
    radix_low_step_one(a, d);
    radix_low_step_one(b, d);
    if radix_byte(a, d) < radix_byte(b, d) {
        arith::mul_le(radix_byte(a, d) + 1, radix_byte(b, d), pow256(d));
    }
}

@trusted
lemma radix_key_props<T: Ord>(signed: bool, a: T, b: T)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    ensures T::less(&a, &b) == radix_key::<T>(&a, signed) < radix_key::<T>(&b, signed)
    ensures radix_key::<T>(&a, signed) == radix_key::<T>(&b, signed) ==> a == b
    ensures radix_key::<T>(&a, signed) as int < pow256(sizeof(T) as int);

spec fn radix_bucket_count<T>(s: Seq<T>, signed: bool, d: int, b: int) nat
    requires 0 <= d && d < 8
    decreases s.len()
{
    return if s.len() == 0 {
        0
    } else {
        let m = s.len() - 1;
        radix_bucket_count(s.take(m), signed, d, b) + if radix_byte(radix_key::<T>(&s[m], signed), d) == b {
            1
        } else {
            0
        }
    };
}

lemma radix_bucket_count_le<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8
    ensures radix_bucket_count(s, signed, d, b) <= s.len()
    decreases s.len()
{
    if s.len() > 0 {
        radix_bucket_count_le(s.take(s.len() - 1), signed, d, b);
    }
}

lemma radix_bucket_count_concat<T>(a: Seq<T>, c: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8
    ensures radix_bucket_count(a.concat(c), signed, d, b) == radix_bucket_count(a, signed, d, b) + radix_bucket_count(
        c,
        signed,
        d,
        b,
    )
    decreases c.len()
{
    if c.len() == 0 {
        assert a.concat(c) == a by {};
    } else {
        let m = c.len() - 1;
        assert a.concat(c).take(a.len() + m) == a.concat(c.take(m)) by {};
        radix_bucket_count_concat(a, c.take(m), signed, d, b);
    }
}

lemma seq_perm_remove_last<T>(a: Seq<T>, c: Seq<T>, j: int)
    requires a.len() > 0 && seq_perm(a, c) && 0 <= j && j < c.len() && c[j] == a[a.len() - 1]
    ensures seq_perm(a.take(a.len() - 1), c.take(j).concat(c.skip(j + 1)))
{
    seq_perm_len(a, c);
    let m = a.len() - 1;
    let x = a[m];
    let a1 = a.take(m);
    let cl = c.take(j);
    let cr = c.skip(j + 1);
    let c1 = cl.concat(cr);
    assert c == cl.push(x).concat(cr) && cl.push(x).take(j) == cl by {};
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall q in 0..k {
            seq_count(a1, a1[q]) == seq_count(c1, a1[q]) && seq_count(a1, c1[q]) == seq_count(c1, c1[q])
        }
        decreases m - k
    {
        seq_perm_count(a, c, a1[k]);
        seq_count_concat(cl.push(x), cr, a1[k]);
        seq_count_concat(cl, cr, a1[k]);
        seq_perm_count(a, c, c1[k]);
        seq_count_concat(cl.push(x), cr, c1[k]);
        seq_count_concat(cl, cr, c1[k]);
        k += 1;
    }
    seq_perm_intro(a1, c1);
}

lemma radix_bucket_count_perm<T>(a: Seq<T>, c: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && seq_perm(a, c)
    ensures radix_bucket_count(a, signed, d, b) == radix_bucket_count(c, signed, d, b)
    decreases a.len()
{
    seq_perm_len(a, c);
    if a.len() == 0 {
        return;
    }
    let m = a.len() - 1;
    let x = a[m];
    seq_perm_has(a, c, m);
    let mut j: int = 0;
    while j < c.len() && c[j] != x
        invariant 0 <= j && j <= c.len() && forall q in 0..j { c[q] != x }
        decreases c.len() - j
    {
        j += 1;
    }
    assert j < c.len() && c[j] == x by {};
    let a1 = a.take(m);
    let cl = c.take(j);
    let cr = c.skip(j + 1);
    let c1 = cl.concat(cr);
    assert c == cl.push(x).concat(cr) && cl.push(x).take(j) == cl by {};
    seq_perm_remove_last(a, c, j);
    radix_bucket_count_perm(a1, c1, signed, d, b);
    radix_bucket_count_concat(cl.push(x), cr, signed, d, b);
    radix_bucket_count_concat(cl, cr, signed, d, b);
}

lemma radix_bucket_count_all<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && radix_bucket_count(s, signed, d, b) == s.len()
    ensures forall k in 0..s.len() as int { radix_byte(radix_key::<T>(&s[k], signed), d) == b }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        let pre = s.take(m);
        radix_bucket_count_le(pre, signed, d, b);
        radix_bucket_count_all(pre, signed, d, b);
        let mut k: int = 0;
        while k < m
            invariant 0 <= k && k <= m && forall q in 0..k { radix_byte(radix_key::<T>(&s[q], signed), d) == b }
            decreases m - k
        {
            assert s[k] == pre[k] by {};
            k += 1;
        }
    }
}

lemma radix_bucket_count_prefix_lt<T>(s: Seq<T>, signed: bool, d: int, i: int, b: int)
    requires 0 <= d && d < 8 && 0 <= i && i < s.len() && radix_byte(radix_key::<T>(&s[i], signed), d) == b
    ensures radix_bucket_count(s.take(i), signed, d, b) < radix_bucket_count(s, signed, d, b)
{
    assert s == s.take(i + 1).concat(s.skip(i + 1)) && s.take(i + 1).take(i) == s.take(i) by {};
    radix_bucket_count_concat(s.take(i + 1), s.skip(i + 1), signed, d, b);
}

spec fn radix_bucket_start<T>(s: Seq<T>, signed: bool, d: int, b: int) nat
    requires 0 <= d && d < 8 && 0 <= b && b <= 256
    decreases b
{
    return if b <= 0 {
        0
    } else {
        radix_bucket_start(s, signed, d, b - 1) + radix_bucket_count(s, signed, d, b - 1)
    };
}

lemma radix_bucket_start_mono<T>(s: Seq<T>, signed: bool, d: int, b1: int, b2: int)
    requires 0 <= d && d < 8 && 0 <= b1 && b1 <= b2 && b2 <= 256
    ensures radix_bucket_start(s, signed, d, b1) <= radix_bucket_start(s, signed, d, b2)
    decreases b2 - b1
{
    if b1 < b2 {
        radix_bucket_start_mono(s, signed, d, b1, b2 - 1);
    }
}

lemma radix_bucket_start_step<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && s.len() > 0 && 0 <= b && b <= 256
    ensures radix_bucket_start(s, signed, d, b) == radix_bucket_start(s.take(s.len() - 1), signed, d, b) + if radix_byte(
        radix_key::<T>(&s[s.len() - 1], signed),
        d,
    ) < b {
        1
    } else {
        0
    }
    decreases b
{
    if b > 0 {
        radix_bucket_start_step(s, signed, d, b - 1);
    }
}

lemma radix_bucket_start_total<T>(s: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8
    ensures radix_bucket_start(s, signed, d, 256) == s.len()
    decreases s.len()
{
    if s.len() == 0 {
        let mut b: int = 0;
        while b < 256
            invariant 0 <= b && b <= 256 && radix_bucket_start(s, signed, d, b) == 0
            decreases 256 - b
        {
            b += 1;
        }
    } else {
        let m = s.len() - 1;
        radix_byte_div_mod(radix_key::<T>(&s[m], signed), d);
        radix_bucket_start_total(s.take(m), signed, d);
        radix_bucket_start_step(s, signed, d, 256);
    }
}

lemma radix_bucket_start_perm<T>(a: Seq<T>, c: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && 0 <= b && b <= 256 && seq_perm(a, c)
    ensures radix_bucket_start(a, signed, d, b) == radix_bucket_start(c, signed, d, b)
    decreases b
{
    if b > 0 {
        radix_bucket_start_perm(a, c, signed, d, b - 1);
        radix_bucket_count_perm(a, c, signed, d, b - 1);
    }
}

spec fn radix_filter_bucket<T>(s: Seq<T>, signed: bool, d: int, b: int) Seq<T>
    requires 0 <= d && d < 8
    decreases s.len()
{
    return if s.len() == 0 {
        Seq::<T>::empty()
    } else {
        let m = s.len() - 1;
        let prev = radix_filter_bucket(s.take(m), signed, d, b);
        if radix_byte(radix_key::<T>(&s[m], signed), d) == b {
            prev.push(s[m])
        } else {
            prev
        }
    };
}

lemma radix_filter_bucket_len<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8
    ensures radix_filter_bucket(s, signed, d, b).len() == radix_bucket_count(s, signed, d, b)
    decreases s.len()
{
    if s.len() > 0 {
        radix_filter_bucket_len(s.take(s.len() - 1), signed, d, b);
    }
}

lemma radix_filter_bucket_all<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8
    ensures forall k in 0..radix_filter_bucket(s, signed, d, b).len() as int {
        radix_byte(radix_key::<T>(&radix_filter_bucket(s, signed, d, b)[k], signed), d) == b
    }
    decreases s.len()
{
    if s.len() > 0 {
        radix_filter_bucket_all(s.take(s.len() - 1), signed, d, b);
    }
}

lemma radix_filter_bucket_count<T>(s: Seq<T>, signed: bool, d: int, b: int, x: T)
    requires 0 <= d && d < 8
    ensures seq_count(radix_filter_bucket(s, signed, d, b), x) == if radix_byte(radix_key::<T>(&x, signed), d) == b {
        seq_count(s, x)
    } else {
        0
    }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        let prev = radix_filter_bucket(s.take(m), signed, d, b);
        radix_filter_bucket_count(s.take(m), signed, d, b, x);
        if radix_byte(radix_key::<T>(&s[m], signed), d) == b {
            assert prev.push(s[m]).take(prev.len()) == prev by {};
        }
    }
}

@opaque
spec fn radix_sorted_low<T>(s: Seq<T>, signed: bool, d: int) bool
    requires 0 <= d && d <= 8
{
    return forall i in 0..s.len() as int - 1 {
        radix_low(radix_key::<T>(&s[i], signed), d) <= radix_low(radix_key::<T>(&s[i + 1], signed), d)
    };
}

lemma radix_sorted_low_pair<T>(s: Seq<T>, signed: bool, d: int, i: int, j: int)
    requires 0 <= d && d <= 8 && 0 <= i && i <= j && j < s.len() && radix_sorted_low(s, signed, d)
    ensures radix_low(radix_key::<T>(&s[i], signed), d) <= radix_low(radix_key::<T>(&s[j], signed), d)
    decreases j - i
{
    if i < j {
        radix_sorted_low_pair(s, signed, d, i, j - 1);
    }
}

lemma radix_sorted_low_take<T>(s: Seq<T>, signed: bool, d: int, m: int)
    requires 0 <= d && d <= 8 && 0 <= m && m <= s.len() && radix_sorted_low(s, signed, d)
    ensures radix_sorted_low(s.take(m), signed, d)
{}

lemma radix_sorted_low_zero<T>(s: Seq<T>, signed: bool)
    ensures radix_sorted_low(s, signed, 0)
{}

lemma radix_filter_bucket_bound<T>(s: Seq<T>, signed: bool, d: int, b: int, bound: int)
    requires 0 <= d && d < 8 && forall k in 0..s.len() as int { radix_low(radix_key::<T>(&s[k], signed), d) <= bound }
    ensures forall k in 0..radix_filter_bucket(s, signed, d, b).len() as int {
        radix_low(radix_key::<T>(&radix_filter_bucket(s, signed, d, b)[k], signed), d) <= bound
    }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        let pre = s.take(m);
        assert forall k in 0..m { radix_low(radix_key::<T>(&pre[k], signed), d) <= bound } by {};
        radix_filter_bucket_bound(pre, signed, d, b, bound);
    }
}

lemma radix_take_step<T>(s: Seq<T>, signed: bool, d: int, i: int, b: int)
    requires 0 <= d && d < 8 && 0 <= i && i < s.len()
    ensures radix_bucket_count(s.take(i + 1), signed, d, b) == radix_bucket_count(s.take(i), signed, d, b) + if radix_byte(
        radix_key::<T>(&s[i], signed),
        d,
    ) == b {
        1
    } else {
        0
    }
    ensures radix_filter_bucket(s.take(i + 1), signed, d, b) == if radix_byte(radix_key::<T>(&s[i], signed), d) == b {
        radix_filter_bucket(s.take(i), signed, d, b).push(s[i])
    } else {
        radix_filter_bucket(s.take(i), signed, d, b)
    }
{
    let cur = s.take(i + 1);
    assert cur.len() == i + 1 && cur.take(i) == s.take(i) && cur[i] == s[i] by {};
}

lemma radix_sorted_low_push<T>(fb: Seq<T>, x: T, signed: bool, d: int)
    requires 0 <= d && d <= 8 && radix_sorted_low(fb, signed, d)
    requires fb.len() == 0 || radix_low(radix_key::<T>(&fb[fb.len() - 1], signed), d) <= radix_low(
        radix_key::<T>(&x, signed),
        d,
    )
    ensures radix_sorted_low(fb.push(x), signed, d)
{
    let out = fb.push(x);
    if fb.len() > 0 {
        assert out[fb.len() - 1] == fb[fb.len() - 1] && out[fb.len()] == x by {};

        assert forall q in 0..out.len() as int - 1 {
            radix_low(radix_key::<T>(&out[q], signed), d) <= radix_low(radix_key::<T>(&out[q + 1], signed), d)
        } by {};
    }
}

lemma radix_filter_bucket_sorted<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && radix_sorted_low(s, signed, d)
    ensures radix_sorted_low(radix_filter_bucket(s, signed, d, b), signed, d)
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        let pre = s.take(m);
        radix_sorted_low_take(s, signed, d, m);
        radix_filter_bucket_sorted(pre, signed, d, b);
        if radix_byte(radix_key::<T>(&s[m], signed), d) == b {
            let bound = radix_low(radix_key::<T>(&s[m], signed), d);
            let mut k: int = 0;
            while k < m
                invariant 0 <= k && k <= m && forall q in 0..k {
                    radix_low(radix_key::<T>(&pre[q], signed), d) <= bound
                }
                decreases m - k
            {
                radix_sorted_low_pair(s, signed, d, k, m);
                k += 1;
            }
            radix_filter_bucket_bound(pre, signed, d, b, bound);
            radix_sorted_low_push(radix_filter_bucket(pre, signed, d, b), s[m], signed, d);
        }
    }
}

@opaque
spec fn radix_counts_row<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int) bool
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256
{
    return forall b in 0..256 as int { counts[d * 256 + b] as int == radix_bucket_count(s, signed, d, b) };
}

@opaque
spec fn radix_counts_ok<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d_from: int, sz: int) bool
    requires 0 <= d_from && d_from <= sz && sz <= 8 && counts.len() >= sz * 256
{
    return forall d in d_from..sz { radix_counts_row(counts, s, signed, d) };
}

@opaque
spec fn radix_counts_partial<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, d_done: int, sz: int) bool
    requires 0 <= i && i < s.len() && 0 <= d_done && d_done <= sz && sz <= 8 && counts.len() >= sz * 256
{
    return forall d in 0..d_done { radix_counts_row(counts, s.take(i + 1), signed, d) } && forall d in d_done..sz {
        radix_counts_row(counts, s.take(i), signed, d)
    };
}

lemma radix_counts_row_zero<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && forall q in d * 256..(d + 1) * 256 { counts[q] == 0 }
    ensures radix_counts_row(counts, s.take(0), signed, d)
{}

lemma radix_counts_zero<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, sz: int)
    requires 0 <= sz && sz <= 8 && counts.len() >= sz * 256 && forall q in 0..sz * 256 { counts[q] == 0 }
    ensures radix_counts_ok(counts, s.take(0), signed, 0, sz)
{
    let mut d: int = 0;
    while d < sz
        invariant 0 <= d && d <= sz && forall d2 in 0..d { radix_counts_row(counts, s.take(0), signed, d2) }
        decreases sz - d
    {
        radix_counts_row_zero(counts, s, signed, d);
        d += 1;
    }
}

lemma radix_counts_start_row<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, sz: int)
    requires 0 <= i && i < s.len() && 0 <= sz && sz <= 8 && counts.len() >= sz * 256
    requires radix_counts_ok(counts, s.take(i), signed, 0, sz)
    ensures radix_counts_partial(counts, s, signed, i, 0, sz)
{}

lemma radix_counts_row_eq<T>(c0: Seq<usize>, c1: Seq<usize>, s: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && c0.len() >= (d + 1) * 256 && c1.len() == c0.len()
    requires radix_counts_row(c0, s, signed, d) && forall b in 0..256 as int { c1[d * 256 + b] == c0[d * 256 + b] }
    ensures radix_counts_row(c1, s, signed, d)
{}

lemma radix_counts_row_inc<T>(c0: Seq<usize>, c1: Seq<usize>, s: Seq<T>, signed: bool, i: int, d: int, b0: int)
    requires 0 <= i && i < s.len() && 0 <= d && d < 8 && c0.len() >= (d + 1) * 256 && c1.len() == c0.len()
    requires b0 == radix_byte(radix_key::<T>(&s[i], signed), d) && 0 <= b0 && b0 < 256
    requires radix_counts_row(c0, s.take(i), signed, d)
    requires c0[d * 256 + b0] < usize::MAX && c1 == c0.update(d * 256 + b0, c0[d * 256 + b0] + 1)
    ensures radix_counts_row(c1, s.take(i + 1), signed, d)
{
    let cur = s.take(i + 1);
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && forall b2 in 0..b {
            c1[d * 256 + b2] as int == radix_bucket_count(cur, signed, d, b2)
        }
        decreases 256 - b
    {
        radix_take_step(s, signed, d, i, b);
        b += 1;
    }
}

lemma radix_counts_step<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    s: Seq<T>,
    signed: bool,
    i: int,
    d: int,
    sz: int,
    b0: int,
)
    requires 0 <= i && i < s.len() && 0 <= d && d < sz && sz <= 8 && counts0.len() >= sz * 256 && counts1.len() == counts0.len()
    requires b0 == radix_byte(radix_key::<T>(&s[i], signed), d) && 0 <= b0 && b0 < 256
    requires radix_counts_partial(counts0, s, signed, i, d, sz)
    requires counts0[d * 256 + b0] < usize::MAX && counts1 == counts0.update(d * 256 + b0, counts0[d * 256 + b0] + 1)
    ensures radix_counts_partial(counts1, s, signed, i, d + 1, sz)
{
    radix_counts_row_inc(counts0, counts1, s, signed, i, d, b0);
    let mut k: int = 0;
    while k < d
        invariant 0 <= k && k <= d && forall d2 in 0..k { radix_counts_row(counts1, s.take(i + 1), signed, d2) }
        decreases d - k
    {
        radix_counts_row_eq(counts0, counts1, s.take(i + 1), signed, k);
        k += 1;
    }
    let mut j = d + 1;
    while j < sz
        invariant d + 1 <= j && j <= sz && forall d2 in d + 1..j { radix_counts_row(counts1, s.take(i), signed, d2) }
        decreases sz - j
    {
        radix_counts_row_eq(counts0, counts1, s.take(i), signed, j);
        j += 1;
    }
}

lemma radix_counts_row_get_le<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, d: int, b0: int)
    requires 0 <= i && i < s.len() && 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && 0 <= b0 && b0 < 256
    requires radix_counts_row(counts, s.take(i), signed, d)
    ensures counts[d * 256 + b0] as int <= i
{
    radix_bucket_count_le(s.take(i), signed, d, b0);
}

lemma radix_counts_get_le<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, d: int, sz: int, b0: int)
    requires 0 <= i && i < s.len() && 0 <= d && d < sz && sz <= 8 && counts.len() >= sz * 256 && 0 <= b0 && b0 < 256
    requires radix_counts_partial(counts, s, signed, i, d, sz)
    ensures counts[d * 256 + b0] as int <= i
{
    radix_counts_row_get_le(counts, s, signed, i, d, b0);
}

lemma radix_counts_row_get_bucket<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && 0 <= b && b < 256
    requires radix_counts_row(counts, s, signed, d)
    ensures counts[d * 256 + b] as int == radix_bucket_count(s, signed, d, b)
{}

lemma radix_counts_get_bucket<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int, sz: int, b: int)
    requires 0 <= d && d < sz && sz <= 8 && counts.len() >= sz * 256 && 0 <= b && b < 256
    requires radix_counts_ok(counts, s, signed, d, sz)
    ensures counts[d * 256 + b] as int == radix_bucket_count(s, signed, d, b)
{
    radix_counts_row_get_bucket(counts, s, signed, d, b);
}

lemma radix_counts_finish_row<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, sz: int)
    requires 0 <= i && i < s.len() && 0 <= sz && sz <= 8 && counts.len() >= sz * 256
    requires radix_counts_partial(counts, s, signed, i, sz, sz)
    ensures radix_counts_ok(counts, s.take(i + 1), signed, 0, sz)
{}

lemma radix_counts_row_perm<T>(counts: Seq<usize>, a: Seq<T>, c: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && radix_counts_row(counts, a, signed, d) && seq_perm(
        c,
        a,
    )
    ensures radix_counts_row(counts, c, signed, d)
{
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256
        invariant forall b2 in 0..b { counts[d * 256 + b2] as int == radix_bucket_count(c, signed, d, b2) }
        decreases 256 - b
    {
        radix_bucket_count_perm(c, a, signed, d, b);
        b += 1;
    }
}

lemma radix_counts_perm<T>(counts: Seq<usize>, a: Seq<T>, c: Seq<T>, signed: bool, d_from: int, sz: int)
    requires 0 <= d_from && d_from <= sz && sz <= 8 && counts.len() >= sz * 256
    requires radix_counts_ok(counts, a, signed, d_from, sz) && seq_perm(c, a)
    ensures radix_counts_ok(counts, c, signed, d_from, sz)
{
    let mut d = d_from;
    while d < sz
        invariant d_from <= d && d <= sz && forall d2 in d_from..d { radix_counts_row(counts, c, signed, d2) }
        decreases sz - d
    {
        radix_counts_row_perm(counts, a, c, signed, d);
        d += 1;
    }
}

lemma radix_skip_adj<T>(s: Seq<T>, signed: bool, d: int, b0: int, i: int)
    requires 0 <= d && d < 8 && 0 <= i && i + 1 < s.len()
    requires radix_sorted_low(s, signed, d)
    requires radix_byte(radix_key::<T>(&s[i], signed), d) == b0 && radix_byte(radix_key::<T>(&s[i + 1], signed), d) == b0
    ensures radix_low(radix_key::<T>(&s[i], signed), d + 1) <= radix_low(radix_key::<T>(&s[i + 1], signed), d + 1)
{
    radix_low_step(radix_key::<T>(&s[i], signed), radix_key::<T>(&s[i + 1], signed), d);
}

lemma radix_skip_sorted<T>(s: Seq<T>, signed: bool, d: int, b0: int)
    requires 0 <= d && d < 8 && radix_sorted_low(s, signed, d) && radix_bucket_count(s, signed, d, b0) == s.len()
    ensures radix_sorted_low(s, signed, d + 1)
{
    radix_bucket_count_all(s, signed, d, b0);
    let mut i: int = 0;
    while i < s.len() as int - 1
        invariant 0 <= i && (s.len() < 2 || i <= s.len() as int - 1)
        invariant forall p in 0..i {
            radix_low(radix_key::<T>(&s[p], signed), d + 1) <= radix_low(radix_key::<T>(&s[p + 1], signed), d + 1)
        }
        decreases s.len() - i
    {
        radix_skip_adj(s, signed, d, b0, i);
        i += 1;
    }
}

lemma radix_counts_skip_step<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int, sz: int, b0: int)
    requires 0 <= d && d < sz && sz <= 8 && counts.len() >= sz * 256 && 0 <= b0 && b0 < 256
    requires radix_counts_ok(counts, s, signed, d, sz) && radix_sorted_low(s, signed, d)
    requires counts[d * 256 + b0] as int == s.len()
    ensures radix_counts_ok(counts, s, signed, d + 1, sz) && radix_sorted_low(s, signed, d + 1)
{
    radix_counts_get_bucket(counts, s, signed, d, sz, b0);
    radix_skip_sorted(s, signed, d, b0);
}

@opaque
spec fn radix_cursor_ok<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int, b: int) bool
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && counts.len() >= (d + 1) * 256 && 0 <= b && b < 256
{
    return counts[d * 256 + b] as int == radix_bucket_start(src, signed, d, b) + radix_bucket_count(
        src.take(i),
        signed,
        d,
        b,
    );
}

@opaque
spec fn radix_scatter_cursors<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int) bool
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && counts.len() >= (d + 1) * 256
{
    return forall b in 0..256 as int { radix_cursor_ok(counts, src, signed, d, i, b) };
}

@opaque
spec fn radix_bucket_ok<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, i: int, b: int) bool
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && dst.len() == src.len() && 0 <= b && b < 256
{
    let st = radix_bucket_start(src, signed, d, b);
    let cnt = radix_bucket_count(src.take(i), signed, d, b);
    return st + cnt <= dst.len() && dst.subrange(st, st + cnt) == radix_filter_bucket(src.take(i), signed, d, b);
}

@opaque
spec fn radix_scatter_buckets<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, i: int) bool
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && dst.len() == src.len()
{
    return forall b in 0..256 as int { radix_bucket_ok(dst, src, signed, d, i, b) };
}

lemma radix_bucket_ok_zero<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && 0 <= b && b < 256
    ensures radix_bucket_ok(dst, src, signed, d, 0, b)
{
    radix_bucket_start_total(src, signed, d);
    radix_bucket_start_mono(src, signed, d, b, 256);
    let st = radix_bucket_start(src, signed, d, b);
    assert dst.subrange(st, st) == Seq::<T>::empty() && radix_filter_bucket(src.take(0), signed, d, b) == Seq::<T>::empty() by {};
}

lemma radix_cursor_ok_zero<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && 0 <= b && b < 256
    requires counts[d * 256 + b] as int == radix_bucket_start(src, signed, d, b)
    ensures radix_cursor_ok(counts, src, signed, d, 0, b)
{}

lemma radix_prefix_init<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    dst: Seq<T>,
    signed: bool,
    d: int,
    sz: int,
)
    requires 0 <= d && d < sz && sz <= 8 && dst.len() == src.len() && counts0.len() >= sz * 256 && counts1.len() == counts0.len()
    requires radix_counts_ok(counts0, src, signed, d, sz)
    requires forall b in 0..256 as int { counts1[d * 256 + b] as int == radix_bucket_start(src, signed, d, b) }
    requires forall q in (d + 1) * 256..sz * 256 { counts1[q] == counts0[q] }
    ensures radix_counts_ok(counts1, src, signed, d + 1, sz)
    ensures radix_scatter_cursors(counts1, src, signed, d, 0)
    ensures radix_scatter_buckets(dst, src, signed, d, 0)
{
    let mut k = d + 1;
    while k < sz
        invariant d + 1 <= k && k <= sz && forall d2 in d + 1..k { radix_counts_row(counts1, src, signed, d2) }
        decreases sz - k
    {
        radix_counts_row_eq(counts0, counts1, src, signed, k);
        k += 1;
    }
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && forall b2 in 0..b {
            radix_cursor_ok(counts1, src, signed, d, 0, b2) && radix_bucket_ok(dst, src, signed, d, 0, b2)
        }
        decreases 256 - b
    {
        radix_cursor_ok_zero(counts1, src, signed, d, b);
        radix_bucket_ok_zero(dst, src, signed, d, b);
        b += 1;
    }
}

lemma radix_cursor_ok_read<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int, b0: int)
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && counts.len() >= (d + 1) * 256 && 0 <= b0 && b0 < 256
    requires radix_cursor_ok(counts, src, signed, d, i, b0)
    ensures counts[d * 256 + b0] as int == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
        src.take(i),
        signed,
        d,
        b0,
    )
{}

lemma radix_scatter_cursor_at<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int, b0: int)
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && counts.len() >= (d + 1) * 256 && 0 <= b0 && b0 < 256
    requires radix_scatter_cursors(counts, src, signed, d, i)
    ensures counts[d * 256 + b0] as int == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
        src.take(i),
        signed,
        d,
        b0,
    )
{
    radix_cursor_ok_read(counts, src, signed, d, i, b0);
}

lemma radix_scatter_pos_bound<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int, b0: int)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && counts.len() >= (d + 1) * 256
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires radix_scatter_cursors(counts, src, signed, d, i)
    ensures counts[d * 256 + b0] as int == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
        src.take(i),
        signed,
        d,
        b0,
    )
    ensures counts[d * 256 + b0] as int < src.len()
{
    radix_scatter_cursor_at(counts, src, signed, d, i, b0);
    radix_bucket_count_prefix_lt(src, signed, d, i, b0);

    assert radix_bucket_start(src, signed, d, b0 + 1) == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
        src,
        signed,
        d,
        b0,
    ) by {};
    radix_bucket_start_mono(src, signed, d, b0 + 1, 256);
    radix_bucket_start_total(src, signed, d);
}

lemma radix_counts_keep_above<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    signed: bool,
    d: int,
    sz: int,
    slot: int,
    val: usize,
)
    requires 0 <= d && d < sz && sz <= 8 && counts0.len() >= sz * 256 && counts1.len() == counts0.len()
    requires 0 <= slot && slot < (d + 1) * 256 && counts1 == counts0.update(slot, val)
    requires radix_counts_ok(counts0, src, signed, d + 1, sz)
    ensures radix_counts_ok(counts1, src, signed, d + 1, sz)
{
    let mut k = d + 1;
    while k < sz
        invariant d + 1 <= k && k <= sz && forall d2 in d + 1..k { radix_counts_row(counts1, src, signed, d2) }
        decreases sz - k
    {
        radix_counts_row_eq(counts0, counts1, src, signed, k);
        k += 1;
    }
}

lemma radix_cursor_ok_step<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    signed: bool,
    d: int,
    i: int,
    b0: int,
    b: int,
)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && counts0.len() >= (d + 1) * 256 && counts1.len() == counts0.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256 && 0 <= b && b < 256
    requires radix_cursor_ok(counts0, src, signed, d, i, b)
    requires counts0[d * 256 + b0] < usize::MAX && counts1 == counts0.update(d * 256 + b0, counts0[d * 256 + b0] + 1)
    ensures radix_cursor_ok(counts1, src, signed, d, i + 1, b)
{
    radix_take_step(src, signed, d, i, b);
}

lemma radix_scatter_step_cursors<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    signed: bool,
    d: int,
    i: int,
    b0: int,
)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && counts0.len() >= (d + 1) * 256 && counts1.len() == counts0.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires radix_scatter_cursors(counts0, src, signed, d, i)
    requires counts0[d * 256 + b0] < usize::MAX && counts1 == counts0.update(d * 256 + b0, counts0[d * 256 + b0] + 1)
    ensures radix_scatter_cursors(counts1, src, signed, d, i + 1)
{
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && forall b2 in 0..b { radix_cursor_ok(counts1, src, signed, d, i + 1, b2) }
        decreases 256 - b
    {
        radix_cursor_ok_step(counts0, counts1, src, signed, d, i, b0, b);
        b += 1;
    }
}

lemma radix_bucket_ok_hit<T>(dst0: Seq<T>, dst1: Seq<T>, src: Seq<T>, signed: bool, d: int, i: int, b0: int, pos: int)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && dst0.len() == src.len() && dst1.len() == src.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires pos == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(src.take(i), signed, d, b0) && pos < src.len()
    requires dst1 == dst0.update(pos, src[i]) && radix_bucket_ok(dst0, src, signed, d, i, b0)
    ensures radix_bucket_ok(dst1, src, signed, d, i + 1, b0)
{
    radix_take_step(src, signed, d, i, b0);
    let st = radix_bucket_start(src, signed, d, b0);
    let cnt0 = radix_bucket_count(src.take(i), signed, d, b0);
    let lhs = dst1.subrange(st, pos + 1);
    let rhs = dst0.subrange(st, pos).push(src[i]);
    assert lhs.len() == cnt0 + 1 && rhs.len() == cnt0 + 1 && forall q in 0..cnt0 + 1 { lhs[q] == rhs[q] } by {};
    assert lhs == rhs by {};

    assert dst1.subrange(st, st + radix_bucket_count(src.take(i + 1), signed, d, b0)) == radix_filter_bucket(
        src.take(i + 1),
        signed,
        d,
        b0,
    ) by {};
}

lemma radix_bucket_ok_miss<T>(
    dst0: Seq<T>,
    dst1: Seq<T>,
    src: Seq<T>,
    signed: bool,
    d: int,
    i: int,
    b0: int,
    b: int,
    pos: int,
)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && dst0.len() == src.len() && dst1.len() == src.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256 && 0 <= b && b < 256 && b != b0
    requires pos == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(src.take(i), signed, d, b0) && pos < src.len()
    requires dst1 == dst0.update(pos, src[i]) && radix_bucket_ok(dst0, src, signed, d, i, b)
    ensures radix_bucket_ok(dst1, src, signed, d, i + 1, b)
{
    radix_take_step(src, signed, d, i, b);
    let pre = src.take(i);
    let st = radix_bucket_start(src, signed, d, b);
    let cnt0 = radix_bucket_count(pre, signed, d, b);
    if b < b0 {
        radix_bucket_count_concat(pre, src.skip(i), signed, d, b);
        assert pre.concat(src.skip(i)) == src by {};
        assert radix_bucket_start(src, signed, d, b + 1) == st + radix_bucket_count(src, signed, d, b) by {};
        radix_bucket_start_mono(src, signed, d, b + 1, b0);
    } else {
        radix_bucket_count_prefix_lt(src, signed, d, i, b0);

        assert radix_bucket_start(src, signed, d, b0 + 1) == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
            src,
            signed,
            d,
            b0,
        ) by {};
        radix_bucket_start_mono(src, signed, d, b0 + 1, b);
    }
    let lhs = dst1.subrange(st, st + cnt0);
    let rhs = dst0.subrange(st, st + cnt0);
    assert lhs.len() == cnt0 && rhs.len() == cnt0 && forall q in 0..cnt0 { lhs[q] == rhs[q] } by {};
    assert lhs == rhs by {};

    assert dst1.subrange(st, st + radix_bucket_count(src.take(i + 1), signed, d, b)) == radix_filter_bucket(
        src.take(i + 1),
        signed,
        d,
        b,
    ) by {};
}

lemma radix_scatter_step_buckets<T>(
    dst0: Seq<T>,
    dst1: Seq<T>,
    src: Seq<T>,
    signed: bool,
    d: int,
    i: int,
    b0: int,
    pos: int,
)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && dst0.len() == src.len() && dst1.len() == src.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires pos == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(src.take(i), signed, d, b0) && pos < src.len()
    requires dst1 == dst0.update(pos, src[i]) && radix_scatter_buckets(dst0, src, signed, d, i)
    ensures radix_scatter_buckets(dst1, src, signed, d, i + 1)
{
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && forall b2 in 0..b { radix_bucket_ok(dst1, src, signed, d, i + 1, b2) }
        decreases 256 - b
    {
        if b == b0 {
            radix_bucket_ok_hit(dst0, dst1, src, signed, d, i, b0, pos);
        } else {
            radix_bucket_ok_miss(dst0, dst1, src, signed, d, i, b0, b, pos);
        }
        b += 1;
    }
}

lemma radix_bucket_ok_full<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && 0 <= b && b < 256
    requires radix_bucket_ok(dst, src, signed, d, src.len(), b)
    ensures radix_bucket_start(src, signed, d, b + 1) <= dst.len()
    ensures dst.subrange(radix_bucket_start(src, signed, d, b), radix_bucket_start(src, signed, d, b + 1)) == radix_filter_bucket(
        src,
        signed,
        d,
        b,
    )
{
    assert src.take(src.len()) == src by {};
}

lemma radix_scatter_count_one<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, x: T)
    requires 0 <= d && d < 8 && dst.len() == src.len() && radix_scatter_buckets(dst, src, signed, d, src.len())
    ensures seq_count(dst, x) == seq_count(src, x)
{
    radix_bucket_start_total(src, signed, d);
    let bx = radix_byte(radix_key::<T>(&x, signed), d);
    radix_byte_div_mod(radix_key::<T>(&x, signed), d);
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256
        invariant seq_count(dst.take(radix_bucket_start(src, signed, d, b)), x) == if bx < b {
            seq_count(src, x)
        } else {
            0
        }
        decreases 256 - b
    {
        let s0 = radix_bucket_start(src, signed, d, b);
        let s1 = radix_bucket_start(src, signed, d, b + 1);
        radix_bucket_ok_full(dst, src, signed, d, b);
        assert dst.take(s1) == dst.take(s0).concat(dst.subrange(s0, s1)) by {};
        seq_count_concat(dst.take(s0), dst.subrange(s0, s1), x);
        radix_filter_bucket_count(src, signed, d, b, x);
        b += 1;
    }
    assert dst.take(dst.len()) == dst by {};
}

lemma radix_scatter_finish_perm<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && radix_scatter_buckets(dst, src, signed, d, src.len())
    ensures seq_perm(dst, src)
{
    let mut k: int = 0;
    while k < dst.len()
        invariant 0 <= k && k <= dst.len()
        invariant forall q in 0..k {
            seq_count(dst, dst[q]) == seq_count(src, dst[q]) && seq_count(dst, src[q]) == seq_count(src, src[q])
        }
        decreases dst.len() - k
    {
        radix_scatter_count_one(dst, src, signed, d, dst[k]);
        radix_scatter_count_one(dst, src, signed, d, src[k]);
        k += 1;
    }
    seq_perm_intro(dst, src);
}

spec fn radix_find_bucket<T>(src: Seq<T>, signed: bool, d: int, idx: int, b: int) int
    requires 0 <= d && d < 8 && 0 <= b && b <= 256
    decreases 256 - b
{
    return if b >= 256 || idx < radix_bucket_start(src, signed, d, b + 1) {
        b
    } else {
        radix_find_bucket(src, signed, d, idx, b + 1)
    };
}

lemma radix_find_bucket_ok<T>(src: Seq<T>, signed: bool, d: int, idx: int, b: int)
    requires 0 <= d && d < 8 && 0 <= idx && idx < src.len() && 0 <= b && b <= 256 && radix_bucket_start(
        src,
        signed,
        d,
        b,
    ) <= idx
    ensures 0 <= radix_find_bucket(src, signed, d, idx, b) && radix_find_bucket(src, signed, d, idx, b) < 256
    ensures radix_bucket_start(src, signed, d, radix_find_bucket(src, signed, d, idx, b)) <= idx && idx < radix_bucket_start(
        src,
        signed,
        d,
        radix_find_bucket(src, signed, d, idx, b) + 1,
    )
    decreases 256 - b
{
    radix_bucket_start_total(src, signed, d);
    if b < 256 && radix_bucket_start(src, signed, d, b + 1) <= idx {
        radix_find_bucket_ok(src, signed, d, idx, b + 1);
    }
}

lemma radix_scatter_adj_sorted<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, p: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && 0 <= p && p + 1 < dst.len()
    requires radix_sorted_low(src, signed, d) && radix_scatter_buckets(dst, src, signed, d, src.len())
    ensures radix_low(radix_key::<T>(&dst[p], signed), d + 1) <= radix_low(radix_key::<T>(&dst[p + 1], signed), d + 1)
{
    radix_find_bucket_ok(src, signed, d, p, 0);
    radix_find_bucket_ok(src, signed, d, p + 1, 0);
    let bp = radix_find_bucket(src, signed, d, p, 0);
    let bq = radix_find_bucket(src, signed, d, p + 1, 0);
    let sp = radix_bucket_start(src, signed, d, bp);
    let sq = radix_bucket_start(src, signed, d, bq);
    let fp = radix_filter_bucket(src, signed, d, bp);
    let fq = radix_filter_bucket(src, signed, d, bq);
    radix_bucket_ok_full(dst, src, signed, d, bp);
    radix_bucket_ok_full(dst, src, signed, d, bq);
    radix_filter_bucket_len(src, signed, d, bp);
    radix_filter_bucket_all(src, signed, d, bp);
    radix_filter_bucket_len(src, signed, d, bq);
    radix_filter_bucket_all(src, signed, d, bq);
    assert dst[p] == fp[p - sp] && dst[p + 1] == fq[p + 1 - sq] by {};
    if bq < bp {
        radix_bucket_start_mono(src, signed, d, bq + 1, bp);
        assert false by {};
    }
    if bq == bp {
        radix_filter_bucket_sorted(src, signed, d, bp);
        radix_sorted_low_pair(fp, signed, d, p - sp, p + 1 - sp);
    }
    radix_low_step(radix_key::<T>(&dst[p], signed), radix_key::<T>(&dst[p + 1], signed), d);
}

lemma radix_scatter_finish_sorted<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && radix_sorted_low(src, signed, d) && radix_scatter_buckets(
        dst,
        src,
        signed,
        d,
        src.len(),
    )
    ensures radix_sorted_low(dst, signed, d + 1)
{
    let mut p: int = 0;
    while p < dst.len() as int - 1
        invariant 0 <= p && (dst.len() < 2 || p <= dst.len() as int - 1)
        invariant forall i in 0..p {
            radix_low(radix_key::<T>(&dst[i], signed), d + 1) <= radix_low(radix_key::<T>(&dst[i + 1], signed), d + 1)
        }
        decreases dst.len() - p
    {
        radix_scatter_adj_sorted(dst, src, signed, d, p);
        p += 1;
    }
}

lemma radix_filter_equiv_eq<T: Ord>(s: Seq<T>, x: T, signed: bool)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    ensures seq_filter_equiv(s, x).len() == seq_count(s, x)
    ensures forall k in 0..seq_filter_equiv(s, x).len() as int { seq_filter_equiv(s, x)[k] == x }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        radix_filter_equiv_eq(s.take(m), x, signed);
        radix_key_props::<T>(signed, s[m], x);
        radix_key_props::<T>(signed, x, s[m]);
        if T::equiv(&s[m], &x) {
            T::less_equiv(&s[m], &x, &x);
            T::less_equiv(&s[m], &x, &s[m]);
            T::less_irrefl(&x);
            T::less_irrefl(&s[m]);
        } else if s[m] == x {
            T::equiv_refl(&x);
        }
    }
}

lemma radix_sorted_to_ord<T: Ord>(s: Seq<T>, signed: bool)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    requires radix_sorted_low(s, signed, sizeof(T) as int)
    ensures seq_sorted(s)
{
    let sz = sizeof(T) as int;
    let mut i: int = 0;
    while i < s.len() as int - 1
        invariant 0 <= i && (s.len() < 2 || i <= s.len() as int - 1)
        invariant forall q in 0..i { !T::less(&s[q + 1], &s[q]) }
        decreases s.len() - i
    {
        radix_key_props::<T>(signed, s[i], s[i + 1]);
        radix_key_props::<T>(signed, s[i + 1], s[i]);
        arith::mod_unique(radix_key::<T>(&s[i], signed) as int, 0, radix_key::<T>(&s[i], signed) as int, pow256(sz));
        arith::mod_unique(
            radix_key::<T>(&s[i + 1], signed) as int,
            0,
            radix_key::<T>(&s[i + 1], signed) as int,
            pow256(sz),
        );
        i += 1;
    }
}

lemma radix_filter_equiv_same<T: Ord>(s: Seq<T>, s0: Seq<T>, x: T, signed: bool)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    requires seq_perm(s, s0)
    ensures seq_filter_equiv(s, x) == seq_filter_equiv(s0, x)
{
    seq_perm_count(s, s0, x);
    radix_filter_equiv_eq(s, x, signed);
    radix_filter_equiv_eq(s0, x, signed);
    let a = seq_filter_equiv(s, x);
    let b = seq_filter_equiv(s0, x);
    assert a.len() == b.len() && forall k in 0..a.len() as int { a[k] == b[k] } by {};
}

pub(package) lemma radix_perm_to_stable<T: Ord>(s: Seq<T>, s0: Seq<T>, signed: bool)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    requires seq_perm(s, s0)
    ensures seq_stable(s, s0)
{
    let mut j: int = 0;
    while j < s0.len()
        invariant 0 <= j && j <= s0.len()
        invariant forall q in 0..j { seq_filter_equiv(s, s0[q]) == seq_filter_equiv(s0, s0[q]) }
        decreases s0.len() - j
    {
        radix_filter_equiv_same(s, s0, s0[j], signed);
        j += 1;
    }
}

@always_inline
fn sort_radix_prefix_sum<T: Ord>(src: []mut T, dst: []mut T, counts: []mut usize, d: usize, signed: bool)
    requires src.len() > 0 && dst.len() == src.len() && sizeof(T) > 0 && sizeof(T) <= 8
    requires d < sizeof(T) && counts.len() >= sizeof(T) * 256
    requires radix_counts_ok(counts.view(), src.view(), signed, d as int, sizeof(T) as int)
    ensures src.view() == old(src.view()) && dst.view() == old(dst.view()) && counts.view().len() == old(counts.view()).len()
    ensures radix_counts_ok(counts.view(), src.view(), signed, d as int + 1, sizeof(T) as int)
    ensures radix_scatter_cursors(counts.view(), src.view(), signed, d as int, 0)
    ensures radix_scatter_buckets(dst.view(), src.view(), signed, d as int, 0)
    panics if false
{
    let sz = sizeof(T);
    let base = d * 256;
    ghost let c0 = counts.view();
    radix_bucket_start_total(src.view(), signed, d as int);
    let mut sum: usize = 0;
    let mut b: usize = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && counts.view().len() == c0.len() && src.view() == old(src.view()) && dst.view() == old(dst.view())
        invariant sum as int == radix_bucket_start(src.view(), signed, d as int, b as int)
        invariant forall q in 0..b as int {
            counts.view()[base as int + q] as int == radix_bucket_start(src.view(), signed, d as int, q)
        }
        invariant forall q in (base + b) as int..c0.len() as int { counts.view()[q] == c0[q] }
        decreases 256 - b as int
    {
        radix_bucket_start_mono(src.view(), signed, d as int, b as int + 1, 256);
        radix_counts_get_bucket(c0, src.view(), signed, d as int, sz as int, b as int);
        let c = counts[base + b];
        counts[base + b] = sum;
        sum += c;
        b += 1;
    }
    radix_prefix_init(c0, counts.view(), src.view(), dst.view(), signed, d as int, sz as int);
}

lemma radix_scatter_step_all<T>(
    dst0: Seq<T>,
    dst1: Seq<T>,
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    signed: bool,
    d: int,
    sz: int,
    i: int,
    b0: int,
    pos: usize,
)
    requires 0 <= d && d < sz && sz <= 8 && 0 <= i && i < src.len() && dst0.len() == src.len() && dst1.len() == src.len()
    requires counts0.len() >= sz * 256 && counts1.len() == counts0.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires pos == counts0[d * 256 + b0] && pos as int < src.len() && pos < usize::MAX
    requires dst1 == dst0.update(pos as int, src[i]) && counts1 == counts0.update(d * 256 + b0, pos + 1)
    requires radix_counts_ok(counts0, src, signed, d + 1, sz) && radix_scatter_cursors(counts0, src, signed, d, i) && radix_scatter_buckets(
        dst0,
        src,
        signed,
        d,
        i,
    )
    ensures radix_counts_ok(counts1, src, signed, d + 1, sz) && radix_scatter_cursors(counts1, src, signed, d, i + 1) && radix_scatter_buckets(
        dst1,
        src,
        signed,
        d,
        i + 1,
    )
{
    radix_scatter_cursor_at(counts0, src, signed, d, i, b0);
    radix_counts_keep_above(counts0, counts1, src, signed, d, sz, d * 256 + b0, pos + 1);
    radix_scatter_step_cursors(counts0, counts1, src, signed, d, i, b0);
    radix_scatter_step_buckets(dst0, dst1, src, signed, d, i, b0, pos as int);
}

lemma radix_scatter_finish_all<T>(dst: Seq<T>, src: Seq<T>, counts: Seq<usize>, signed: bool, d: int, sz: int)
    requires 0 <= d && d < sz && sz <= 8 && dst.len() == src.len() && counts.len() >= sz * 256
    requires radix_sorted_low(src, signed, d) && radix_counts_ok(counts, src, signed, d + 1, sz) && radix_scatter_buckets(
        dst,
        src,
        signed,
        d,
        src.len(),
    )
    ensures seq_perm(dst, src) && radix_counts_ok(counts, dst, signed, d + 1, sz) && radix_sorted_low(
        dst,
        signed,
        d + 1,
    )
{
    radix_scatter_finish_perm(dst, src, signed, d);
    radix_scatter_finish_sorted(dst, src, signed, d);
    radix_counts_perm(counts, src, dst, signed, d + 1, sz);
}

@always_inline
fn sort_radix_pass<T: Ord>(src: []mut T, dst: []mut T, counts: []mut usize, d: usize, signed: bool) bool
    requires src.len() > 0 && dst.len() == src.len() && sizeof(T) > 0 && sizeof(T) <= 8
    requires d < sizeof(T) && counts.len() >= sizeof(T) * 256
    requires radix_counts_ok(counts.view(), src.view(), signed, d as int, sizeof(T) as int)
    requires radix_sorted_low(src.view(), signed, d as int)
    ensures |swapped| src.view() == old(src.view()) && dst.view().len() == src.view().len() && counts.view().len() == old(counts.view()).len()
    ensures |swapped| !swapped ==> radix_counts_ok(counts.view(), src.view(), signed, d as int + 1, sizeof(T) as int) && radix_sorted_low(
        src.view(),
        signed,
        d as int + 1,
    )
    ensures |swapped| swapped ==> seq_perm(dst.view(), src.view()) && radix_counts_ok(
        counts.view(),
        dst.view(),
        signed,
        d as int + 1,
        sizeof(T) as int,
    ) && radix_sorted_low(dst.view(), signed, d as int + 1)
    panics if false
{
    let sz = sizeof(T);
    let n = src.len();
    let base = d * 256;
    let first = read_radix_key(src, 0, signed);
    let fb = (first >> (d * 8) as u32 & 0xFF) as usize;
    radix_byte_div_mod(first, d as int);
    if counts[base + fb] == n {
        radix_counts_skip_step(counts.view(), src.view(), signed, d as int, sz as int, fb as int);
        return false;
    }
    sort_radix_prefix_sum(src, dst, counts, d, signed);
    let mut i: usize = 0;
    while i < n
        invariant 0 <= i && i <= n && src.view() == old(src.view()) && dst.view().len() == n as int && counts.view().len() == old(counts.view()).len()
        invariant radix_counts_ok(counts.view(), src.view(), signed, d as int + 1, sz as int)
        invariant radix_scatter_cursors(counts.view(), src.view(), signed, d as int, i as int)
        invariant radix_scatter_buckets(dst.view(), src.view(), signed, d as int, i as int)
        decreases n as int - i as int
    {
        let k = read_radix_key(src, i, signed);
        let bk = (k >> (d * 8) as u32 & 0xFF) as usize;
        radix_byte_div_mod(k, d as int);
        radix_scatter_pos_bound(counts.view(), src.view(), signed, d as int, i as int, bk as int);
        let slot = base + bk;
        let pos = counts[slot];
        ghost let d_pre = dst.view();
        ghost let c_pre = counts.view();
        slice_copy_one(dst, pos, src, i);
        counts[slot] = pos + 1;
        radix_scatter_step_all(
            d_pre,
            dst.view(),
            c_pre,
            counts.view(),
            src.view(),
            signed,
            d as int,
            sz as int,
            i as int,
            bk as int,
            pos,
        );
        i += 1;
    }
    radix_scatter_finish_all(dst.view(), src.view(), counts.view(), signed, d as int, sz as int);
    return true;
}

@always_inline
fn sort_radix_body<T: Ord>(v: []mut T, buf: []mut T, counts: []mut usize, signed: bool)
    requires v.len() > 0 && buf.len() == v.len() && sizeof(T) > 0 && sizeof(T) <= 8 && counts.len() >= sizeof(T) * 256
    requires radix_type_ok::<T>(signed)
    ensures v.view().len() == old(v.view()).len() && seq_perm(v.view(), old(v.view())) && seq_sorted(v.view()) && seq_stable(
        v.view(),
        old(v.view()),
    )
    panics if false
{
    let sz = sizeof(T);
    let n = v.len();
    ghost let s0 = v.view();
    let total_slots = sz * 256;
    let mut z: usize = 0;
    while z < total_slots
        invariant 0 <= z && z <= total_slots && counts.view().len() == old(counts.view()).len() && v.view() == s0 && buf.view().len() == n as int
        invariant forall q in 0..z as int { counts.view()[q] == 0 }
        decreases total_slots as int - z as int
    {
        counts[z] = 0;
        z += 1;
    }
    radix_counts_zero(counts.view(), s0, signed, sz as int);
    let mut i: usize = 0;
    while i < n
        invariant 0 <= i && i <= n && v.view() == s0 && buf.view().len() == n as int && counts.view().len() == old(counts.view()).len()
        invariant radix_counts_ok(counts.view(), s0.take(i as int), signed, 0, sz as int)
        decreases n as int - i as int
    {
        let k = read_radix_key(v, i, signed);
        radix_counts_start_row(counts.view(), s0, signed, i as int, sz as int);
        let mut d: usize = 0;
        while d < sz
            invariant 0 <= d && d <= sz && v.view() == s0 && buf.view().len() == n as int && counts.view().len() == old(counts.view()).len()
            invariant radix_counts_partial(counts.view(), s0, signed, i as int, d as int, sz as int)
            decreases sz as int - d as int
        {
            let bk = (k >> (d * 8) as u32 & 0xFF) as usize;
            radix_byte_div_mod(k, d as int);
            radix_counts_get_le(counts.view(), s0, signed, i as int, d as int, sz as int, bk as int);
            ghost let c_pre = counts.view();
            let slot = d * 256 + bk;
            counts[slot] = counts[slot] + 1;
            radix_counts_step(c_pre, counts.view(), s0, signed, i as int, d as int, sz as int, bk as int);
            d += 1;
        }
        radix_counts_finish_row(counts.view(), s0, signed, i as int, sz as int);
        i += 1;
    }
    assert s0.take(n as int) == s0 by {};
    seq_perm_refl(s0);
    radix_sorted_low_zero(s0, signed);
    let mut in_buf = false;
    let mut d: usize = 0;
    while d < sz
        invariant 0 <= d && d <= sz && v.view().len() == n as int && buf.view().len() == n as int && counts.view().len() == old(counts.view()).len()
        invariant !in_buf ==> seq_perm(v.view(), s0) && radix_counts_ok(
            counts.view(),
            v.view(),
            signed,
            d as int,
            sz as int,
        ) && radix_sorted_low(v.view(), signed, d as int)
        invariant in_buf ==> seq_perm(buf.view(), s0) && radix_counts_ok(
            counts.view(),
            buf.view(),
            signed,
            d as int,
            sz as int,
        ) && radix_sorted_low(buf.view(), signed, d as int)
        decreases sz as int - d as int
    {
        if !in_buf {
            ghost let vp = v.view();
            if sort_radix_pass(v, buf, counts, d, signed) {
                seq_perm_trans(buf.view(), vp, s0);
                in_buf = true;
            }
        } else {
            ghost let bp = buf.view();
            if sort_radix_pass(buf, v, counts, d, signed) {
                seq_perm_trans(v.view(), bp, s0);
                in_buf = false;
            }
        }
        d += 1;
    }
    if in_buf {
        slice_copy(v, 0, buf, 0, n);
        assert v.view() == buf.view() by {};
    }
    radix_sorted_to_ord(v.view(), signed);
    radix_perm_to_stable(v.view(), s0, signed);
}

fn sort_radix_ord<T: Ord>(v: []mut T, buf: []mut T, signed: bool)
    requires v.len() > 0 && buf.len() == v.len() && sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    ensures v.view().len() == old(v.view()).len() && seq_perm(v.view(), old(v.view())) && seq_sorted(v.view()) && seq_stable(
        v.view(),
        old(v.view()),
    )
    panics if false
{
    let mut counts_arr: [usize; 2048] = [0; 2048];
    let counts = unsafe SliceMut::<usize> { ptr: &mut counts_arr[0], len: 2048 };
    sort_radix_body(v, buf, counts, signed);
}

pub(package) fn sort_stable_radix_in<T: Ord, A: Allocator>(v: []mut T, alloc0: A, signed: bool)
    requires v.len() >= 2 && sizeof(T) > 0 && sizeof(T) <= 8 && v.len() as int <= isize::MAX as int / sizeof(T) as int
    requires radix_type_ok::<T>(signed)
    ensures v.view().len() == old(v.view()).len() && seq_perm(v.view(), old(v.view())) && seq_sorted(v.view()) && seq_stable(
        v.view(),
        old(v.view()),
    )
    panics if true
{
    ghost let s0 = v.view();
    let n = v.len();
    if n >= 32 && !(v[1].cmp(&v[0]) < 0) {
        let (handled, sorted) = simd_is_sorted_mut_dispatch(v);
        if handled {
            if sorted {
                seq_perm_refl(s0);
                seq_stable_less_refl::<T, OrdLess<T>>(s0);
                assert seq_stable(s0, s0) by {
                    seq_stable_less_to_ord::<T>(s0, s0);
                };
                return;
            }
            let mut alloc = alloc0;
            let buf = (unsafe alloc.alloc(n * sizeof(T), alignof(T))) as *mut T;
            sort_radix_ord(v, unsafe SliceMut::<T> { ptr: buf, len: n }, signed);
            unsafe alloc.dealloc(buf, n * sizeof(T), alignof(T));
            return;
        }
    }
    let mut i: usize = 1;
    while i < n && !(v[i].cmp(&v[i - 1]) < 0)
        invariant 1 <= i && i <= n && v.view() == s0
        invariant forall k in 0..i as int - 1 { !T::less(&s0[k + 1], &s0[k]) }
        decreases n as int - i as int
    {
        i += 1;
    }
    if i == n {
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, OrdLess<T>>(s0);
        assert seq_sorted(s0) && seq_stable(s0, s0) by {
            seq_stable_less_to_ord::<T>(s0, s0);
        };
        return;
    }
    if i == 1 {
        let mut j: usize = 2;
        while j < n && v[j].cmp(&v[j - 1]) < 0
            invariant 2 <= j && j <= n && v.view() == s0
            invariant forall k in 0..j as int - 1 { T::less(&s0[k + 1], &s0[k]) }
            decreases n as int - j as int
        {
            j += 1;
        }
        if j == n {
            seq_reverse_slice(v, 0, n);
            assert seq_sorted(v.view()) && seq_stable(v.view(), s0) by {
                seq_eq_outside_from_take_skip(v.view(), s0, 0, n as int);
                seq_stable_less_strict_desc_rev::<T, OrdLess<T>>(OrdLess::<T> {}, s0, v.view(), 0, n as int);
                seq_sorted_range_to_ord::<T>(v.view());
                seq_stable_less_to_ord::<T>(v.view(), s0);
            };
            return;
        }
    }
    let mut alloc = alloc0;
    let buf = (unsafe alloc.alloc(n * sizeof(T), alignof(T))) as *mut T;
    sort_radix_ord(v, unsafe SliceMut::<T> { ptr: buf, len: n }, signed);
    unsafe alloc.dealloc(buf, n * sizeof(T), alignof(T));
}

lemma select_keep_outer<T, L: SortLess<T>>(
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
    requires range_le::<T, L>(sb, lo0, lo, lo, hi) && range_le::<T, L>(sb, lo, hi, hi, hi0)
    requires has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(s, lo, hi, hi, hi0)
    ensures has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
{
    seq_perm_trans(s, sb, s0);
    seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
    seq_eq_outside_trans(s, sb, s0, lo0, hi0);
    range_le_perm_right::<T, L>(s, sb, lo, hi, lo0, lo, lo, hi);
    range_le_perm_left::<T, L>(s, sb, lo, hi, lo, hi, hi, hi0);
    if has_pred {
        elem_le_range_perm::<T, L>(s, sb, pred, lo, hi);
    }
}

pub(package) lemma select_keep_cf<T, L: SortLess<T>>(
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    hi: int,
    hi0: int,
    mlo: int,
    mhi: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mlo && mlo <= mhi && mhi <= hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, mlo, mhi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi) && range_le::<T, L>(
        sb,
        lo,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
{
    if cell_free::<T>() {
        seq_eq_outside_widen(s, sb, mlo, mhi, lo, hi);
        if L::ordered() {
            select_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, has_pred, pred);
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

pub(package) lemma select_finish_sorted_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    lo0: int,
    lo: int,
    k: int,
    hi: int,
    hi0: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= k && k < hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo, hi) && range_le::<T, L>(
        s,
        lo0,
        lo,
        lo,
        hi,
    ) && range_le::<T, L>(s, lo, hi, hi, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(s, lo0, k, hi0)
{
    if cell_free::<T>() && L::ordered() {
        partitioned_from_sorted::<T, L>(less, s, lo, k, hi);
        partitioned_widen::<T, L>(s, lo0, lo, k, hi, hi0);
    }
}

pub(package) lemma select_finish_piv_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    lo0: int,
    lo: int,
    mid: int,
    hi: int,
    hi0: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(
        s,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(s, lo0, mid, hi0)
{
    if cell_free::<T>() && L::ordered() {
        partitioned_from_piv::<T, L>(less, s, lo, mid, hi);
        partitioned_widen::<T, L>(s, lo0, lo, mid, hi, hi0);
    }
}

pub(package) lemma select_widen_cf<T, L: SortLess<T>>(s: Seq<T>, lo0: int, lo: int, k: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= k && k < hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(s, lo, k, hi) && range_le::<T, L>(
        s,
        lo0,
        lo,
        lo,
        hi,
    ) && range_le::<T, L>(s, lo, hi, hi, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(s, lo0, k, hi0)
{
    if cell_free::<T>() && L::ordered() {
        partitioned_widen::<T, L>(s, lo0, lo, k, hi, hi0);
    }
}

pub(package) lemma select_narrow_left_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    lo0: int,
    lo: int,
    mid: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(
        s,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, mid) && range_le::<T, L>(
        s,
        lo,
        mid,
        mid,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, mid)
{
    if cell_free::<T>() && L::ordered() {
        range_le_from_piv::<T, L>(less, s, lo, mid, hi);
        range_le_sub::<T, L>(s, lo0, lo, lo, hi, lo0, lo, lo, mid);
        range_le_sub::<T, L>(s, lo, hi, hi, hi0, lo, mid, hi, hi0);
        range_le_join_right::<T, L>(s, lo, mid, mid, hi, hi0);
        if has_pred {
            assert elem_le_range::<T, L>(s, pred, lo, mid) by {};
        }
    }
}

pub(package) lemma select_narrow_right_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    lo0: int,
    lo: int,
    mid: int,
    hi: int,
    hi0: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(
        s,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, mid + 1, mid + 1, hi) && range_le::<T, L>(
        s,
        mid + 1,
        hi,
        hi,
        hi0,
    )
{
    if cell_free::<T>() && L::ordered() {
        range_le_from_piv::<T, L>(less, s, lo, mid, hi);
        range_le_sub::<T, L>(s, lo, hi, hi, hi0, mid + 1, hi, hi, hi0);
        range_le_sub::<T, L>(s, lo0, lo, lo, hi, lo0, lo, mid + 1, hi);
        range_le_join_left::<T, L>(s, lo0, lo, mid + 1, mid + 1, hi);
    }
}

pub(package) lemma select_eq_step_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo: int,
    lo2: int,
    hi: int,
    n0: int,
    pred: int,
)
    requires 0 <= pred && pred < lo && lo < lo2 && lo2 <= hi && hi <= n0 && n0 == s0.len()
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0) && seq_eq_outside(s, sb, lo, hi)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, 0, lo, lo, hi) && range_le::<T, L>(
        sb,
        lo,
        hi,
        hi,
        n0,
    )
    requires cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(sb, pred, lo, hi) && !L::lt_spec(
        &sb[pred],
        &s[lo],
    )
    requires cell_free::<T>() && L::ordered() ==> forall q in lo..lo2 { !L::lt_spec(&s[lo], &s[q]) } && forall q in lo2..hi {
        L::lt_spec(&s[lo], &s[q])
    }
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, 0, n0)
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, 0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        n0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, 0, lo2, lo2, hi) && range_le::<T, L>(
        s,
        lo2,
        hi,
        hi,
        n0,
    )
    ensures cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, pred, lo2, hi)
    ensures cell_free::<T>() && L::ordered() ==> forall k in lo..lo2 { seq_partitioned_range::<T, L>(s, lo, k, hi) }
{
    if cell_free::<T>() {
        seq_eq_outside_refl(sb, 0, n0);
        seq_eq_outside_refl(s, 0, n0);
        seq_eq_outside_widen(s, sb, lo, hi, 0, n0);
        seq_eq_outside_refl(s0, 0, n0);
        if L::ordered() {
            select_keep_outer::<T, L>(s, sb, s0, 0, lo, hi, n0, true, pred);
            seq_eq_outside_at(s, sb, lo, hi, pred);
            equal_prefix_facts::<T, L>(less, s, pred, lo, lo2, hi);
            range_le_sub::<T, L>(s, 0, lo, lo, hi, 0, lo, lo2, hi);
            range_le_join_left::<T, L>(s, 0, lo, lo2, lo2, hi);
            range_le_sub::<T, L>(s, lo, hi, hi, n0, lo2, hi, hi, n0);
        } else {
            seq_perm_trans(s, sb, s0);
        }
        assert seq_eq_outside(s, s0, 0, n0) by {
            seq_perm_len(s, s0);
        };
    }
}

// Deterministic worst-case O(n) median-of-medians selection partitioning `v[lo0..hi0]` around index `k`.
// Used as the fallback when `sort_select`'s introselect partition budget is exhausted.
pub(package) fn select_mom<T, L: SortLess<T>>(v: []mut T, lo0: usize, hi0: usize, k: usize, less: L)
    requires lo0 <= k && k < hi0 && hi0 <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo0 as int, hi0 as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(
        v.view(),
        lo0 as int,
        k as int,
        hi0 as int,
    )
    decreases hi0 as int - lo0 as int
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo0 as int, lo0 as int, lo0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo0 as int, hi0 as int, hi0 as int, hi0 as int);
    let mut lo = lo0;
    let mut hi = hi0;
    while lo < hi
        invariant lo0 <= lo && lo <= k && k < hi && hi <= hi0 && hi0 <= v.len()
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo0 as int, hi0 as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo0 as int,
            lo as int,
            lo as int,
            hi as int,
        )
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo as int,
            hi as int,
            hi as int,
            hi0 as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= SELECT_SMALL {
            ghost let sb = v.view();
            sort_insertion(v, lo, hi, less);
            select_keep_cf::<T, L>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                lo as int,
                hi as int,
                false,
                0,
            );
            select_finish_sorted_cf::<T, L>(less, v.view(), lo0 as int, lo as int, k as int, hi as int, hi0 as int);
            return;
        }
        let groups = n / 5;
        let mut g: usize = 0;
        while g < groups
            invariant g <= groups && groups == n / 5 && n > SELECT_SMALL
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo0 as int, hi0 as int)
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
                v.view(),
                lo0 as int,
                lo as int,
                lo as int,
                hi as int,
            )
            invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
                v.view(),
                lo as int,
                hi as int,
                hi as int,
                hi0 as int,
            )
            decreases groups as int - g as int
        {
            let glo = lo + g * 5;
            ghost let sb1 = v.view();
            sort_insertion(v, glo, glo + 5, less);
            select_keep_cf::<T, L>(
                v.view(),
                sb1,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                glo as int,
                glo as int + 5,
                false,
                0,
            );
            ghost let sb2 = v.view();
            slice_swap(v, lo + g, glo + 2);
            swap_eq_outside_cf(sb2, v.view(), lo as int, hi as int, (lo + g) as int, (glo + 2) as int);
            select_keep_cf::<T, L>(
                v.view(),
                sb2,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                lo as int,
                hi as int,
                false,
                0,
            );
            g += 1;
        }
        ghost let sb_mom = v.view();
        select_mom(v, lo, lo + groups, lo + groups / 2, less);
        select_keep_cf::<T, L>(
            v.view(),
            sb_mom,
            s0,
            lo0 as int,
            lo as int,
            hi as int,
            hi0 as int,
            lo as int,
            (lo + groups) as int,
            false,
            0,
        );
        ghost let sb_part = v.view();
        let (mid, _) = sort_partition_by(v, lo, hi, lo + groups / 2, less, false);
        select_keep_cf::<T, L>(
            v.view(),
            sb_part,
            s0,
            lo0 as int,
            lo as int,
            hi as int,
            hi0 as int,
            lo as int,
            hi as int,
            false,
            0,
        );
        if k == mid {
            select_finish_piv_cf::<T, L>(less, v.view(), lo0 as int, lo as int, mid as int, hi as int, hi0 as int);
            return;
        }
        if k < mid {
            select_narrow_left_cf::<T, L>(
                less,
                v.view(),
                lo0 as int,
                lo as int,
                mid as int,
                hi as int,
                hi0 as int,
                false,
                0,
            );
            hi = mid;
        } else {
            select_narrow_right_cf::<T, L>(less, v.view(), lo0 as int, lo as int, mid as int, hi as int, hi0 as int);
            lo = mid + 1;
        }
    }
}

// Introselect (`select_nth_unstable`): partitions `v` so `v[k]` holds its final sorted value with
// `v[0..k] <= v[k] <= v[k+1..]`; switches to `select_mom` after `log2(n)` unbalanced partitions.
pub(package) fn sort_select<T, L: SortLess<T>>(v: []mut T, k: usize, less: L)
    requires k < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(v.view(), 0, k as int, v.view().len())
    panics if true
{
    ghost let s0 = v.view();
    let n0 = v.len();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, 0, n0 as int);
    range_le_empty::<T, L>(s0, 0, 0, 0, n0 as int);
    range_le_empty::<T, L>(s0, 0, n0 as int, n0 as int, n0 as int);
    let mut lo: usize = 0;
    let mut hi = n0;
    let mut has_pred = false;
    let mut pred: usize = 0;
    let mut limit = 64 - (n0 as u64).leading_zeros() as u32;
    while lo < hi
        invariant lo <= k && k < hi && hi <= n0 && n0 == v.len()
        invariant !has_pred || pred < lo
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, 0, n0 as int)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(v.view(), 0, lo as int, lo as int, hi as int)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo as int,
            hi as int,
            hi as int,
            n0 as int,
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
        if n <= SELECT_SMALL {
            ghost let sb = v.view();
            sort_insertion(v, lo, hi, less);
            select_keep_cf::<T, L>(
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
            select_finish_sorted_cf::<T, L>(less, v.view(), 0, lo as int, k as int, hi as int, n0 as int);
            return;
        }
        if limit == 0 {
            ghost let sb = v.view();
            select_mom(v, lo, hi, k, less);
            select_keep_cf::<T, L>(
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
            select_widen_cf::<T, L>(v.view(), 0, lo as int, k as int, hi as int, n0 as int);
            return;
        }
        let (pi, swaps) = sort_choose_pivot(v, lo, hi, less);
        if has_pred && !less.lt(&unsafe v.ptr[pred], &unsafe v.ptr[pi]) {
            ghost let sb = v.view();
            let eq = sort_partition_equal(v, lo, hi, pi, less);
            select_eq_step_cf::<T, L>(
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
                select_widen_cf::<T, L>(v.view(), 0, lo as int, k as int, hi as int, n0 as int);
                return;
            }
            lo += eq;
            continue;
        }
        ghost let sb_part = v.view();
        let (mid, _) = sort_partition_by(v, lo, hi, pi, less, swaps == 0 || swaps >= SORT_PIVOT_SWAPS_MAX);
        select_keep_cf::<T, L>(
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
            select_finish_piv_cf::<T, L>(less, v.view(), 0, lo as int, mid as int, hi as int, n0 as int);
            return;
        }
        if k < mid {
            select_narrow_left_cf::<T, L>(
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
            select_narrow_right_cf::<T, L>(less, v.view(), 0, lo as int, mid as int, hi as int, n0 as int);
            has_pred = true;
            pred = mid;
            lo = mid + 1;
        }
    }
}

pub(package) fn seq_dedup<T, S: SortSame<T>>(v: []mut T, same: S) usize
    ensures |r| r <= v.len() && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    let n = v.len();
    if n < 2 {
        return n;
    }
    let mut w: usize = 1;
    for r in 1..n
        invariant 1 <= w && w <= r && r <= n
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
    {
        if !same.same(&unsafe v.ptr[w - 1], &v[r]) {
            if r != w {
                ghost let sb = v.view();
                slice_swap(v, r, w);
                perm_trans_cf(v.view(), sb, s0);
            }
            w += 1;
        }
    }
    return w;
}

pub(package) const fn seq_rotate_left<T>(v: []mut T, mid: usize)
    requires mid <= v.len()
    ensures v.view() == old(v.view()).skip(mid as int).concat(old(v.view()).take(mid as int))
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    let n = v.len();
    if sizeof(T) == 0 || n * sizeof(T) <= ROTATE_DIRECT_BYTES || alignof(T) > 8 {
        stable_rotate_slice(v, 0, n, mid, unsafe SliceMut::<T> { ptr: null, len: 0 });
        assert v.view().subrange(0, n as int) == v.view() && old(v.view()).subrange(0, n as int) == old(v.view()) by {};
        return;
    }
    let mut stack: [u64; 512] = [0; 512];
    let buf = unsafe SliceMut::<T> { ptr: ((&mut stack[0]) as *mut u64) as *mut T, len: STABLE_STACK_BYTES / sizeof(T) };
    stable_rotate_slice(v, 0, n, mid, buf);
    assert v.view().subrange(0, n as int) == v.view() && old(v.view()).subrange(0, n as int) == old(v.view()) by {};
}

pub(package) fn seq_bisect<T, P: SortProbe<T>>(v: *const T, n: usize, cmp: P) Result<usize, usize>
    ensures |r| switch r {
        Ok(i) => i < n,
        Err(i) => i <= n,
    }
    panics if true
{
    if n == 0 {
        return Err(0);
    }
    let mut base: usize = 0;
    let mut size = n;
    while size > 1
        invariant size >= 1 && base as int + size as int <= n as int
        decreases size
    {
        let half = size / 2;
        let mid = base + half;
        if cmp.probe(&unsafe v[mid]) <= 0 {
            base = mid;
        }
        size -= half;
    }
    let c = cmp.probe(&unsafe v[base]);
    if c == 0 {
        return Ok(base);
    }
    return Err(base + (c < 0) as usize);
}
