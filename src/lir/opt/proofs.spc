// LIR magic-division builders and formal verification specs and lemmas.
import lir::opt::core as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::ir as *;
import lir::eval as le;
import ast::ast as ast;
import std::spec::arith as arith;

// Granlund-Montgomery signed constant-division multiplier `m` and post-shift `s`.
pub(module) struct Smagic {
    pub(module) m: u64,
    pub(module) s: u32,
}

pub(module) const fn smagic(d: u64, bits: u32) Smagic
    panics if !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64)
    ensures |r| !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) || r.s < bits && r.m as int == arith::pow2(
        (bits + r.s) as nat,
    ) / d as int + 1
    ensures |r| !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) || r.s < bits && s_anc(
        d,
        bits,
    ) * ((arith::pow2((bits + r.s) as nat) / d as int + 1) * d as int - arith::pow2((bits + r.s) as nat)) < arith::pow2(
        (bits + r.s) as nat,
    )
{
    if !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) {
        panic("smagic: a divisor or width outside its domain");
    }
    let p = smagic_p(d, bits);
    smagic_last(d, bits);
    smagic_exit(d, bits, p);
    smagic_args(d, bits);
    let one: u128 = 1;
    let t = one << p as usize;
    shl_if(p);
    divmod_value(t, d);
    let m = t / d + 1;
    return Smagic { m: m as u64, s: p - bits };
}

const fn smagic_p(d: u64, bits: u32) u32
    panics if !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64)
    ensures |p| !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) || p >= bits && p <= 2 * bits - 1 && (p == 2 * bits - 1 || s_test(
        d,
        bits,
        p,
    )) && (p == bits || !s_test(d, bits, p - 1))
{
    if !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) {
        panic("smagic: a divisor or width outside its domain");
    }
    let one: u128 = 1;
    let h = one << (bits - 1) as usize;
    let ad = d as u128;
    smagic_args(d, bits);
    let anc = h - 1 - h % ad;
    let mut p = bits;
    for k in 0..bits - 1
        invariant !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) || p == bits + k && (k == 0 || !s_test(
            d,
            bits,
            p - 1,
        ))
    {
        let t = one << p as usize;
        let e = ad - t % ad;
        shl_if(p);
        test_link(d, bits, p, h, t);
        let q = t / anc;
        if q > e || q == e && t % anc != 0 {
            break;
        }
        p += 1;
    }
    return p;
}

// Granlund-Montgomery unsigned constant-division multiplier `m`, shift `s`, and overflow-correction flag `add`.
pub(module) struct Magic {
    pub(module) m: u64,
    pub(module) s: u32,
    pub(module) add: bool,
}

pub(module) const fn magic(d: u64, bits: u32) Magic
    panics if !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64))
    ensures |r| !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || r.add || r.s < 64 && r.m as u128 < 1u128 << bits as usize
    ensures |r| !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || !r.add || r.s + 1 == 64 - (d - 1).leading_zeros() as u32 && r.m as int == arith::pow2(
        bits as nat,
    ) * (arith::pow2((r.s + 1) as nat) - d as int) / d as int + 1
    ensures |r| !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || r.add || r.m as int * d as int >= (1u128 << (bits + r.s) as usize) as int && r.m as int * d as int - (1u128 << (bits + r.s) as usize) as int <= (1u128 << r.s as usize) as int
{
    if !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) {
        panic("magic: a divisor or width outside its domain");
    }
    let one: u128 = 1;
    let l = 64 - (d - 1).leading_zeros() as u32;
    magic_args(d, bits);
    let top = one << bits as usize;
    let dd = d as u128;
    for s in 0..l {
        let p = one << (bits + s) as usize;
        assert p <= 1u128 << 127usize by {};
        let m = (p + dd - 1) / dd;
        if m < top {
            if m * dd - p <= one << s as usize {
                prod_value(m, d);
                word_of(m, bits);
                return Magic { m: m as u64, s: s, add: false };
            }
        }
    }
    return magic_add(d, bits);
}

const fn magic_add(d: u64, bits: u32) Magic
    panics if !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64))
    ensures |r| !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || r.add && r.s + 1 == 64 - (d - 1).leading_zeros() as u32 && r.m as int == arith::pow2(
        bits as nat,
    ) * (arith::pow2((r.s + 1) as nat) - d as int) / d as int + 1
{
    if !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) {
        panic("magic: a divisor or width outside its domain");
    }
    let one: u128 = 1;
    let l = 64 - (d - 1).leading_zeros() as u32;
    magic_args(d, bits);
    magic_add_facts(d, bits);
    let m = (one << bits as usize) * ((one << l as usize) - d) / d + 1;
    return Magic { m: m as u64, s: l - 1, add: true };
}

lemma l_holds(d: u64)
    requires d >= 3 && (d & d - 1) != 0
    ensures 64 - (d - 1).leading_zeros() as u64 >= 2
    ensures 1u64 << 63 - (d - 1).leading_zeros() as u64 < d
    ensures (d - 1).leading_zeros() as u64 == 0 || d < 1u64 << 64 - (d - 1).leading_zeros() as u64
{}

lemma shl_pow2(k: u32)
    requires k < 64
    ensures (1u64 << k) as int == arith::pow2(k as nat)
    decreases k
{
    if k > 0 {
        shl_pow2(k - 1);
        assert 1u64 << k == 2 * (1u64 << k - 1) by {};
    }
}

lemma mul_div(n: int, d: int, m: int, p: int, e: int)
    requires d > 0 && p > 0 && n >= 0 && e >= 0
    requires m * d == p + e && n * e < p
    ensures n * m / p == n / d
{
    let q = n / d;
    arith::div_mod(n, d);
    arith::mul_eq(n, m * d, p + e);
    assert n * (p + e) == n * p + n * e by {};
    assert n * m * d == n * (m * d) by {};
    arith::mul_le(q * d, n, p);
    assert q * p * d == q * d * p by {};
    arith::mul_le(n + 1, (q + 1) * d, p);
    assert (q + 1) * p * d == (q + 1) * d * p by {};
    let x = n * m;
    if x < q * p {
        arith::mul_lt(x, q * p, d);
    }
    if x >= (q + 1) * p {
        arith::mul_le((q + 1) * p, x, d);
    }
    arith::mod_unique(x, q, x - q * p, p);
}

lemma ceil_holds(p: int, d: int)
    requires p >= 0 && d > 0
    ensures (p + d - 1) / d * d >= p && (p + d - 1) / d * d - p < d
{
    arith::div_mod(p + d - 1, d);
}

lemma magic_holds(n: int, d: int, m: int, bits: nat, s: nat)
    requires d > 0 && n >= 0 && n < arith::pow2(bits)
    requires m * d >= arith::pow2(bits + s) && m * d - arith::pow2(bits + s) <= arith::pow2(s)
    ensures n * m / arith::pow2(bits + s) == n / d
{
    let e = m * d - arith::pow2(bits + s);
    arith::pow2_add(bits, s);
    arith::pow2_pos(s);
    arith::mul_le(e, arith::pow2(s), n);
    arith::mul_lt(n, arith::pow2(bits), arith::pow2(s));
    assert e * n == n * e by {};
    mul_div(n, d, m, arith::pow2(bits + s), e);
}

lemma div_div(x: int, a: int, b: int)
    requires x >= 0 && a > 0 && b > 0
    ensures x / a / b == x / (a * b)
{
    let q1 = x / a;
    let r1 = x % a;
    arith::div_mod(x, a);
    let q2 = q1 / b;
    let r2 = q1 % b;
    arith::div_mod(q1, b);
    arith::mul_eq(a, q1, q2 * b + r2);
    assert a * (q2 * b + r2) == q2 * (a * b) + r2 * a by {};
    assert q1 * a == a * q1 by {};
    arith::mul_le(r2, b - 1, a);
    assert (b - 1) * a == a * b - a by {};
    arith::mul_nonneg(r2, a);
    arith::mod_unique(x, q2, r2 * a + r1, a * b);
}

lemma div_add(x: int, k: int, m: int)
    requires x >= 0 && k >= 0 && m > 0
    ensures (x + k * m) / m == x / m + k
{
    arith::div_mod(x, m);
    arith::mod_unique(x + k * m, x / m + k, x % m, m);
}

lemma magic_add_mult(d: int, m: int, bits: nat, l: nat)
    requires l >= 1 && arith::pow2(l - 1) < d && d < arith::pow2(l) && d < arith::pow2(bits)
    requires m == arith::pow2(bits) * (arith::pow2(l) - d) / d + 1
    ensures m < arith::pow2(bits)
    ensures (m + arith::pow2(bits)) * d >= arith::pow2(bits + l) + 1
    ensures (m + arith::pow2(bits)) * d - arith::pow2(bits + l) <= arith::pow2(l)
{
    let t = arith::pow2(bits);
    let p = arith::pow2(bits + l);
    arith::pow2_add(bits, l);
    let a = t * (arith::pow2(l) - d);
    assert a == p - t * d by {};
    arith::div_mod(a, d);
    arith::mod_unique(p, a / d + t, a % d, d);
    assert arith::pow2(l) == 2 * arith::pow2(l - 1) by {};
    arith::mul_le(arith::pow2(l) + 2, 2 * d, t);
    if a / d >= t - 1 {
        arith::mul_le(t - 1, a / d, d);
    }
}

lemma mulhi_le(n: int, m: int, t: int)
    requires n >= 0 && m >= 0 && m < t
    ensures n * m / t <= n
{
    arith::mul_le(m, t, n);
    arith::div_mod(n * m, t);
    if n * m / t > n {
        arith::mul_le(n + 1, n * m / t, t);
    }
}

lemma half_gap(n: int, h: int)
    requires 0 <= h && h <= n
    ensures (n - h) / 2 + h == (n + h) / 2
{
    div_add(n - h, h, 2);
}

lemma add_steps(n: int, m: int, t: int, u: int)
    requires n >= 0 && m >= 0 && m < t && u > 0
    ensures n * m / t <= n
    ensures ((n - n * m / t) / 2 + n * m / t) / u == n * (m + t) / (t * 2 * u)
{
    mulhi_le(n, m, t);
    half_gap(n, n * m / t);
    arith::mul_nonneg(n, m);
    div_add(n * m, n, t);
    assert n * (m + t) == n * m + n * t by {};
    arith::mul_nonneg(n, m + t);
    div_div(n * (m + t), t, 2);
    div_div(n * (m + t), t * 2, u);
}

lemma magic_add_steps(n: int, m: int, bits: nat, l: nat)
    requires l >= 1 && n >= 0 && m >= 0 && m < arith::pow2(bits)
    ensures n * m / arith::pow2(bits) <= n
    ensures ((n - n * m / arith::pow2(bits)) / 2 + n * m / arith::pow2(bits)) / arith::pow2(l - 1) == n * (m + arith::pow2(
        bits,
    )) / arith::pow2(bits + l)
{
    arith::pow2_pos(l - 1);
    add_steps(n, m, arith::pow2(bits), arith::pow2(l - 1));
    arith::pow2_add(bits, l);
    assert arith::pow2(l) == 2 * arith::pow2(l - 1) by {};
    assert arith::pow2(bits) * 2 * arith::pow2(l - 1) == arith::pow2(bits + l) by {};
}

lemma magic_add_holds(n: int, d: int, m: int, bits: nat, l: nat)
    requires l >= 1 && arith::pow2(l - 1) < d && d < arith::pow2(l) && d < arith::pow2(bits)
    requires m == arith::pow2(bits) * (arith::pow2(l) - d) / d + 1
    requires n >= 0 && n < arith::pow2(bits)
    ensures m < arith::pow2(bits) && n * m / arith::pow2(bits) <= n
    ensures ((n - n * m / arith::pow2(bits)) / 2 + n * m / arith::pow2(bits)) / arith::pow2(l - 1) == n / d
{
    magic_add_mult(d, m, bits, l);
    magic_add_steps(n, m, bits, l);
    magic_holds(n, d, m + arith::pow2(bits), bits, l);
}

lemma shl128_pow2(k: usize)
    requires k < 128
    ensures (1u128 << k) as int == arith::pow2(k as nat)
    decreases k
{
    if k > 0 {
        shl128_pow2(k - 1);
        assert 1u128 << k == 1u128 << k - 1 << 1usize by {};
        assert 1u128 << k - 1 < 1u128 << 127usize by {};
        assert (1u128 << k - 1 << 1usize) as int == 2 * (1u128 << k - 1) as int by {};
        assert arith::pow2(k as nat) == 2 * arith::pow2((k - 1) as nat) by {};
        assert (1u128 << k) as int == (1u128 << k - 1 << 1usize) as int by {};
    } else {
        assert 1u128 << k == 1 by {};
    }
}

lemma pow2_mul(bits: u32, g: u128)
    requires bits <= 64 && g <= 1u128 << 63usize
    ensures (1u128 << bits as usize) * g <= 1u128 << 127usize
    ensures ((1u128 << bits as usize) * g) as int == (1u128 << bits as usize) as int * g as int
{
    shl128_pow2(bits as usize);
}

lemma quot_one(x: u128, d: u64)
    requires x <= 1u128 << 127usize && d >= 1
    ensures x / d <= 1u128 << 127usize && (x / d + 1) as int == x as int / d as int + 1
    ensures !(x / d + 1 < 1u128 << 64usize) || ((x / d + 1) as u64) as int == (x / d + 1) as int
{}

lemma add_m(bits: u32, g: u128, d: u64, l: usize)
    requires bits <= 64 && g <= 1u128 << 63usize && d >= 1 && g as int == arith::pow2(l as nat) - d as int
    ensures (1u128 << bits as usize) * g <= 1u128 << 127usize && (1u128 << bits as usize) * g / d <= 1u128 << 127usize
    ensures ((1u128 << bits as usize) * g / d + 1) as int == arith::pow2(bits as nat) * (arith::pow2(l as nat) - d as int) / d as int + 1
    ensures !((1u128 << bits as usize) * g / d + 1 < 1u128 << 64usize) || (((1u128 << bits as usize) * g / d + 1) as u64) as int == ((1u128 << bits as usize) * g / d + 1) as int
{
    shl128_pow2(bits as usize);
    prod_bound((1u128 << bits as usize) as int, g as int);
    pow2_mul(bits, g);
    quot_one((1u128 << bits as usize) * g, d);
}

lemma prod_bound(a: int, b: int)
    ensures !(0 <= a && a <= 18446744073709551616 && 0 <= b && b <= 9223372036854775808) || a * b <= 170141183460469231731687303715884105728
{
    if 0 <= a && a <= 18446744073709551616 && 0 <= b && b <= 9223372036854775808 {
        arith::mul_le(a, 18446744073709551616, b);
        arith::mul_le(b, 9223372036854775808, 18446744073709551616);
        assert 18446744073709551616 * b == b * 18446744073709551616 by {};
    }
}

lemma prod_below(a: int, b: int)
    ensures !(0 <= a && a < 18446744073709551616 && 0 <= b && b < 18446744073709551616) || a * b < 340282366920938463463374607431768211456
{
    if 0 <= a && a < 18446744073709551616 && 0 <= b && b < 18446744073709551616 {
        arith::mul_le(a, 18446744073709551615, b);
        arith::mul_le(b, 18446744073709551615, 18446744073709551615);
        assert 18446744073709551615 * b == b * 18446744073709551615 by {};
    }
}

lemma word_of(m: u128, bits: u32)
    ensures !(bits <= 64 && m < 1u128 << bits as usize) || (m as u64) as u128 == m
{}

lemma prod_value(m: u128, d: u64)
    ensures !(m < 1u128 << 64usize) || (m * d) as int == (m as u64) as int * d as int
{
    if m < 1u128 << 64usize {
        prod_below(m as int, d as int);
        assert (m as u64) as int == m as int by {};
        assert (m * d) as int == m as int * (d as u128) as int by {};
        arith::mul_eq(m as int, (d as u128) as int, d as int);
        arith::mul_eq(d as int, m as int, (m as u64) as int);
    }
}

lemma magic_args(d: u64, bits: u32)
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || 64 - (d - 1).leading_zeros() as u64 >= 2 && 1u64 << 63 - (d - 1).leading_zeros() as u64 < d && ((d - 1).leading_zeros() as u64 == 0 || d < 1u64 << 64 - (d - 1).leading_zeros() as u64)
{
    if d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64) {
        l_holds(d);
    }
}

lemma add_bits(d: u64, bits: u32)
    requires d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)
    ensures 1u128 << 64 - (d - 1).leading_zeros() > d && (1u128 << 64 - (d - 1).leading_zeros()) - d <= 1u128 << 63usize
    ensures 1u128 << bits as usize <= 1u128 << 64usize && d as u128 < 1u128 << bits as usize
{
    l_holds(d);
}

lemma add_value(d: u64, bits: u32)
    requires d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)
    ensures (1u128 << bits as usize) as int * ((1u128 << 64 - (d - 1).leading_zeros()) - d) as int <= 170141183460469231731687303715884105728
    ensures (1u128 << bits as usize) * ((1u128 << 64 - (d - 1).leading_zeros()) - d) / d + 1 < 1u128 << bits as usize
    ensures ((1u128 << bits as usize) * ((1u128 << 64 - (d - 1).leading_zeros()) - d) / d + 1) as int == arith::pow2(
        bits as nat,
    ) * (arith::pow2((64 - (d - 1).leading_zeros()) as nat) - d as int) / d as int + 1
    ensures (1u128 << bits as usize) * ((1u128 << 64 - (d - 1).leading_zeros()) - d) / d + 1 < 1u128 << 64usize
    ensures (((1u128 << bits as usize) * ((1u128 << 64 - (d - 1).leading_zeros()) - d) / d + 1) as u64) as int == arith::pow2(
        bits as nat,
    ) * (arith::pow2((64 - (d - 1).leading_zeros()) as nat) - d as int) / d as int + 1
{
    add_bits(d, bits);
    l_holds(d);
    let l = 64 - (d - 1).leading_zeros();
    let t = 1u128 << bits as usize;
    let g = (1u128 << l) - d;
    prod_bound(t as int, g as int);
    shl128_pow2(bits as usize);
    shl128_pow2(l);
    shl128_pow2(l - 1);
    assert (1u128 << l - 1) as int < d as int by {};
    add_m(bits, g, d, l);
    let _m = t * g / d + 1;
    magic_add_mult(
        d as int,
        arith::pow2(bits as nat) * (arith::pow2(l as nat) - d as int) / d as int + 1,
        bits as nat,
        l as nat,
    );
}

lemma magic_add_facts(d: u64, bits: u32)
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || 1u128 << 64 - (d - 1).leading_zeros() > d && (1u128 << bits as usize) as int * ((1u128 << 64 - (d - 1).leading_zeros()) - d) as int <= 170141183460469231731687303715884105728
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || (1u128 << bits as usize) * ((1u128 << 64 - (d - 1).leading_zeros()) - d) / d + 1 < 1u128 << bits as usize
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || ((1u128 << bits as usize) * ((1u128 << 64 - (d - 1).leading_zeros()) - d) / d + 1) as int == arith::pow2(
        bits as nat,
    ) * (arith::pow2((64 - (d - 1).leading_zeros()) as nat) - d as int) / d as int + 1
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || (1u128 << bits as usize) * ((1u128 << 64 - (d - 1).leading_zeros()) - d) / d + 1 < 1u128 << 64usize
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)) || (((1u128 << bits as usize) * ((1u128 << 64 - (d - 1).leading_zeros()) - d) / d + 1) as u64) as int == arith::pow2(
        bits as nat,
    ) * (arith::pow2((64 - (d - 1).leading_zeros()) as nat) - d as int) / d as int + 1
{
    if d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64) {
        add_bits(d, bits);
        add_value(d, bits);
    }
}

lemma l_bounds(d: u64)
    requires d >= 3 && (d & d - 1) != 0
    ensures (1u128 << 63 - (d - 1).leading_zeros()) as int < d as int
    ensures d as int < (1u128 << 64 - (d - 1).leading_zeros()) as int
{
    l_holds(d);
    let z = (d - 1).leading_zeros();
    assert 1u128 << 63 - z == 1u64 << (63 - z) as u64 by {};
    if z != 0 {
        assert 1u128 << 64 - z == 1u64 << (64 - z) as u64 by {};
    } else {
        assert (1u128 << 64usize) as int == 18446744073709551616 by {};
    }
}

lemma magic_divides(d: u64, bits: u32, n: int)
    requires d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)
    requires n >= 0 && n < arith::pow2(bits as nat) && !magic(d, bits).add
    ensures n * magic(d, bits).m as int / arith::pow2((bits + magic(d, bits).s) as nat) == n / d as int
{
    let r = magic(d, bits);
    shl128_pow2((bits + r.s) as usize);
    shl128_pow2(r.s as usize);
    magic_holds(n, d as int, r.m as int, bits as nat, r.s as nat);
}

lemma add_divides(d: u64, bits: u32, n: int, m: u64, s: u32)
    requires d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)
    requires n >= 0 && n < arith::pow2(bits as nat)
    requires s < 64 && s + 1 == 64 - (d - 1).leading_zeros() as u32 && m as int == arith::pow2(bits as nat) * (arith::pow2(
        (s + 1) as nat,
    ) - d as int) / d as int + 1
    ensures ((n - n * m as int / arith::pow2(bits as nat)) / 2 + n * m as int / arith::pow2(bits as nat)) / arith::pow2(
        s as nat,
    ) == n / d as int
{
    l_bounds(d);
    add_bits(d, bits);
    shl128_pow2(bits as usize);
    shl128_pow2((s + 1) as usize);
    shl128_pow2(s as usize);
    magic_add_holds(n, d as int, m as int, bits as nat, (s + 1) as nat);
}

lemma magic_add_divides(d: u64, bits: u32, n: int)
    requires d >= 3 && (d & d - 1) != 0 && bits >= 2 && bits <= 64 && (bits == 64 || d < 1u64 << bits as u64)
    requires n >= 0 && n < arith::pow2(bits as nat) && magic(d, bits).add
    ensures ((n - n * magic(d, bits).m as int / arith::pow2(bits as nat)) / 2 + n * magic(d, bits).m as int / arith::pow2(
        bits as nat,
    )) / arith::pow2(magic(d, bits).s as nat) == n / d as int
{
    add_divides(d, bits, n, magic(d, bits).m, magic(d, bits).s);
}

lemma smagic_err(p: int, d: int)
    requires p >= 0 && d > 0
    ensures (p / d + 1) * d - p >= 1 && (p / d + 1) * d - p <= d
{
    arith::div_mod(p, d);
}

lemma smagic_pos(n: int, d: int, m: int, p: int, e: int, h: int)
    requires d >= 3 && h > d && h % d != 0 && p > 0 && n >= 0 && n < h
    requires m * d == p + e && e >= 1 && e <= d
    requires (h - 1 - h % d) * e < p
    ensures n * m / p == n / d
    ensures n % d * p + n * e < d * p
{
    let nc = h - 1 - h % d;
    arith::div_mod(h, d);
    arith::div_mod(n, d);
    arith::mod_unique(nc, h / d - 1, d - 1, d);
    if n <= nc {
        arith::mul_le(n, nc, e);
        arith::mul_le(n % d + 1, d, p);
    } else {
        arith::mod_unique(n, h / d, n - nc - 1, d);
        arith::mul_le(n, 2 * nc, e);
        arith::mul_le(n % d + 2, d, p);
    }
    arith::mul_eq(n, m * d, p + e);
    assert n * (p + e) == n * p + n * e by {};
    assert n * m * d == n * (m * d) by {};
    let q = n / d;
    arith::mul_le(q * d, n, p);
    assert q * p * d == q * d * p by {};
    assert (q + 1) * p * d == (q + 1) * d * p by {};
    assert (q + 1) * d * p == q * d * p + d * p by {};
    assert n * p == q * d * p + n % d * p by {};
    arith::mul_nonneg(n, e);
    let x = n * m;
    if x < q * p {
        arith::mul_lt(x, q * p, d);
    }
    if x >= (q + 1) * p {
        arith::mul_le((q + 1) * p, x, d);
    }
    arith::mod_unique(x, q, x - q * p, p);
}

lemma ceil_div(x: int, q: int, p: int)
    requires p > 0 && q >= 0 && q * p < x && x <= (q + 1) * p
    ensures (x + p - 1) / p == q + 1
{
    arith::mod_unique(x + p - 1, q + 1, x - 1 - q * p, p);
}

lemma smagic_neg(k: int, d: int, m: int, p: int, e: int, h: int, c: int)
    requires d >= 3 && h > d && h % d != 0 && c >= 1 && p == c * h && k >= 1 && k <= h
    requires m == p / d + 1 && m * d == p + e && e >= 1 && e <= d
    requires (h - 1 - h % d) * e < p
    ensures (k * m + p - 1) / p == k / d + 1
{
    let q = k / d;
    arith::div_mod(k, d);
    arith::mul_eq(k, m * d, p + e);
    assert k * (p + e) == k * p + k * e by {};
    assert k * m * d == k * (m * d) by {};
    assert q * p * d == q * d * p by {};
    assert (q + 1) * p * d == (q + 1) * d * p by {};
    arith::mul_le(q * d, k, p);
    arith::mul_pos(k, e);
    let x = k * m;
    if x <= q * p {
        arith::mul_le(x, q * p, d);
    }
    if k < h {
        smagic_pos(k, d, m, p, e, h);
        assert k * p == q * d * p + k % d * p by {};
        if x > (q + 1) * p {
            arith::mul_lt((q + 1) * p, x, d);
        }
    } else {
        arith::div_mod(p, d);
        arith::mul_lt(h, (q + 1) * d, c);
        assert h * c == p && (q + 1) * d * c == (q + 1) * c * d by {};
        if (q + 1) * c < m {
            arith::mul_le((q + 1) * c, p / d, d);
        }
        arith::mul_le(m, (q + 1) * c, h);
        assert (q + 1) * c * h == (q + 1) * p by {};
    }
    ceil_div(x, q, p);
}

lemma smagic_test(p: int, a: int, e: int)
    requires p >= 0 && a > 0 && e >= 0
    ensures (p / a > e || p / a == e && p % a != 0) == p > a * e
{
    arith::div_mod(p, a);
    if p / a > e {
        arith::mul_le(e + 1, p / a, a);
    }
    if p / a < e {
        arith::mul_le(p / a + 1, e, a);
    }
    assert a * e == e * a by {};
}

lemma smagic_ends(p: int, d: int, e: int, h: int)
    requires d >= 3 && h > d && e >= 1 && e <= d && p >= h * h
    ensures p > (h - 1 - h % d) * e
{
    arith::div_mod(h, d);
    arith::mul_lt(h - 1 - h % d, h, e);
    arith::mul_lt(e, h, h);
    assert h * e == e * h by {};
}

lemma smagic_fits(p: int, d: int, e1: int, h: int)
    requires d >= 3 && h > d && h % d != 0 && e1 >= 1 && e1 <= d && p >= 2 * h
    requires p == 2 * h || p % 2 == 0 && p / 2 <= (h - 1 - h % d) * e1
    ensures p / d + 1 < 2 * h
{
    arith::div_mod(h, d);
    arith::div_mod(p, d);
    if p == 2 * h {
        arith::mul_le(2, d, p / d);
        assert p / d * d >= 2 * (p / d) by {};
    } else {
        arith::mul_le(e1, d, h - 1 - h % d);
        assert (h - 1 - h % d) * e1 == e1 * (h - 1 - h % d) by {};
        if p / d >= 2 * (h - 1 - h % d) + 1 {
            arith::mul_le(2 * (h - 1 - h % d) + 1, p / d, d);
        }
    }
}

spec fn fdiv(x: int, t: int) int {
    return if t <= 0 {
        0
    } else if x >= 0 {
        x / t
    } else {
        -((-x + t - 1) / t)
    };
}

lemma fdiv_unique(x: int, q: int, t: int)
    requires t > 0 && q * t <= x && x < (q + 1) * t
    ensures fdiv(x, t) == q
{
    if x >= 0 {
        if q < 0 {
            arith::mul_le(q + 1, 0, t);
        }
        arith::mod_unique(x, q, x - q * t, t);
    } else {
        if q >= 0 {
            arith::mul_nonneg(q, t);
        }
        assert -x + t - 1 == -q * t + (q * t + t - 1 - x) by {};
        arith::mod_unique(-x + t - 1, -q, q * t + t - 1 - x, t);
    }
}

lemma fdiv_bounds(x: int, t: int)
    requires t > 0
    ensures fdiv(x, t) * t <= x && x < (fdiv(x, t) + 1) * t
{
    if x >= 0 {
        arith::div_mod(x, t);
    } else {
        arith::div_mod(-x + t - 1, t);
    }
}

lemma fdiv_add(z: int, n: int, t: int)
    requires t > 0
    ensures fdiv(z + n * t, t) == fdiv(z, t) + n
{
    fdiv_bounds(z, t);
    assert (fdiv(z, t) + n) * t == fdiv(z, t) * t + n * t by {};
    assert (fdiv(z, t) + n + 1) * t == (fdiv(z, t) + 1) * t + n * t by {};
    fdiv_unique(z + n * t, fdiv(z, t) + n, t);
}

lemma fdiv_fdiv(x: int, a: int, b: int)
    requires a > 0 && b > 0
    ensures fdiv(fdiv(x, a), b) == fdiv(x, a * b)
{
    let q1 = fdiv(x, a);
    let q2 = fdiv(q1, b);
    fdiv_bounds(x, a);
    fdiv_bounds(q1, b);
    arith::mul_le(q2 * b, q1, a);
    arith::mul_le(q1 + 1, (q2 + 1) * b, a);
    assert q2 * b * a == q2 * (a * b) && (q2 + 1) * b * a == (q2 + 1) * (a * b) by {};
    fdiv_unique(x, q2, a * b);
}

lemma smagic_neg_holds(n: int, d: int, m: int, p: int, h: int, c: int)
    requires d >= 3 && h > d && h % d != 0 && c >= 1 && p == c * h && n >= -h && n < 0
    requires m == p / d + 1 && m * d - p >= 1 && m * d - p <= d && (h - 1 - h % d) * (m * d - p) < p
    ensures fdiv(n * m, p) + 1 == n / d
{
    smagic_neg(-n, d, m, p, m * d - p, h, c);
    assert n * m == -(-n * m) by {};
    arith::mul_pos(-n, m);
    assert n / d == -(-n / d) by {};
}

lemma smagic_holds(n: int, d: int, m: int, p: int, h: int, c: int)
    requires d >= 3 && h > d && h % d != 0 && c >= 2 && p == c * h && n >= -h && n < h
    requires m == p / d + 1 && (h - 1 - h % d) * (m * d - p) < p
    ensures fdiv(n * m, p) + if n < 0 {
        1
    } else {
        0
    } == n / d
{
    smagic_err(p, d);
    if n >= 0 {
        smagic_pos(n, d, m, p, m * d - p, h);
        arith::mul_nonneg(n, m);
    } else {
        smagic_neg_holds(n, d, m, p, h, c);
    }
}

lemma shl_if(p: u32)
    ensures !(p < 128) || (1u128 << p as usize) as int == arith::pow2(p as nat)
{
    if p < 128 {
        shl128_pow2(p as usize);
    }
}

lemma smagic_args(d: u64, bits: u32)
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) || arith::pow2(
        (bits - 1) as nat,
    ) > d as int && arith::pow2((bits - 1) as nat) <= 9223372036854775808 && arith::pow2(bits as nat) <= 18446744073709551616
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) || (1u128 << (bits - 1) as usize) as int == arith::pow2(
        (bits - 1) as nat,
    ) && (1u128 << bits as usize) as int == arith::pow2(bits as nat)
{
    if d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64 {
        shl128_pow2((bits - 1) as usize);
        shl128_pow2(bits as usize);
        assert 1u128 << (bits - 1) as usize <= 1u128 << 63usize && 1u128 << bits as usize <= 1u128 << 64usize by {};
        assert d as u128 < 1u128 << (bits - 1) as usize by {};
    }
}

lemma odd_divisor(o: int, k: nat, q: int)
    requires o >= 1 && o % 2 == 1 && q >= 0 && arith::pow2(k) == o * q
    ensures o == 1
    decreases k
{
    arith::pow2_pos(k);
    if k == 0 {
        arith::mul_le(1, q, o);
        assert q * o == o * q by {};
    } else {
        assert arith::pow2(k) == 2 * arith::pow2(k - 1) by {};
        arith::mod_mul(o, q, 2);
        arith::div_mod(q, 2);
        if q % 2 == 1 {
            arith::mul_eq(o % 2, q % 2, 1);
            assert o * q % 2 == 1 by {};
        }
        assert q == 2 * (q / 2) by {};
        assert o * q == 2 * (o * (q / 2)) by {};
        odd_divisor(o, k - 1, q / 2);
    }
}

lemma pow2_not_multiple(d: u64, k: nat)
    requires d >= 3 && (d & d - 1) != 0
    ensures arith::pow2(k) % d as int != 0
    decreases d
{
    arith::pow2_pos(k);
    arith::div_mod(arith::pow2(k), d as int);
    assert (d & 1) as int == d as int % 2 by {};
    if (d & 1) == 1 {
        if arith::pow2(k) % d as int == 0 {
            odd_divisor(d as int, k, arith::pow2(k) / d as int);
        }
    } else {
        let h = d >> 1;
        assert d as int == 2 * h as int && h >= 3 && (h & h - 1) != 0 by {};
        if arith::pow2(k) % d as int == 0 {
            let q = arith::pow2(k) / d as int;
            if k == 0 {
                arith::mul_le(1, q, d as int);
            } else {
                assert arith::pow2(k) == 2 * arith::pow2(k - 1) by {};
                assert arith::pow2(k - 1) == h as int * q by {};
                arith::mod_unique(arith::pow2(k - 1), q, 0, h as int);
                pow2_not_multiple(h, k - 1);
            }
        }
    }
}

lemma exit_core(d: int, h: int, a: int, x: int, e1: int)
    requires d >= 3 && h > d && h % d != 0 && x >= 2 * h && x % 2 == 0 && e1 >= 1 && e1 <= d
    requires a == h - 1 - h % d
    requires x == 2 * h || x / 2 <= a * e1
    requires x > a * (d - x % d)
    ensures x / d + 1 < 2 * h
    ensures a * ((x / d + 1) * d - x) < x
{
    arith::div_mod(x, d);
    smagic_fits(x, d, e1, h);
    arith::mul_eq(a, (x / d + 1) * d - x, d - x % d);
}

spec fn s_anc(d: u64, bits: u32) int
    requires bits >= 1 && d != 0
{
    return arith::pow2((bits - 1) as nat) as int - 1 - arith::pow2((bits - 1) as nat) as int % d as int;
}

spec fn s_test(d: u64, bits: u32, p: u32) bool
    requires bits >= 1 && d != 0
{
    return arith::pow2(p as nat) > s_anc(d, bits) * (d as int - arith::pow2(p as nat) % d as int);
}

lemma divmod_value(t: u128, a: u128)
    ensures !(a > 0) || (t / a) as int == t as int / a as int && (t % a) as int == t as int % a as int
{}

lemma test_int(d: u64, bits: u32, p: u32, x: int, a: int, e: int)
    requires bits >= 1 && d != 0 && x >= 0 && a > 0 && e >= 0
    requires x == arith::pow2(p as nat) && a == s_anc(d, bits) && e == d as int - arith::pow2(p as nat) % d as int
    ensures (x / a > e || x / a == e && x % a != 0) == s_test(d, bits, p)
{
    smagic_test(x, a, e);
    arith::mul_eq(a, e, d as int - arith::pow2(p as nat) % d as int);
}

lemma test_link(d: u64, bits: u32, p: u32, h: u128, t: u128)
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64 && p < 127 && h as int == arith::pow2(
        (bits - 1) as nat,
    ) && t as int == arith::pow2(p as nat)) || h - 1 - h % d > 0 && (t / (h - 1 - h % d) > d as u128 - t % d || t / (h - 1 - h % d) == d as u128 - t % d && t % (h - 1 - h % d) != 0) == s_test(
        d,
        bits,
        p,
    )
{
    if d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64 && p < 127 && h as int == arith::pow2(
        (bits - 1) as nat,
    ) && t as int == arith::pow2(p as nat) {
        smagic_args(d, bits);
        divmod_value(h, d);
        divmod_value(t, d);
        let anc = h - 1 - h % d;
        let e = d as u128 - t % d;
        assert anc as int == s_anc(d, bits) && e as int == d as int - arith::pow2(p as nat) % d as int && anc > 0 by {};
        divmod_value(t, anc);
        test_int(d, bits, p, t as int, anc as int, e as int);
    }
}

lemma smagic_exit(d: u64, bits: u32, p: u32)
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64 && p >= bits && p <= 2 * bits - 2 && s_test(
        d,
        bits,
        p,
    ) && (p == bits || !s_test(d, bits, p - 1))) || arith::pow2(p as nat) / d as int + 1 < arith::pow2(bits as nat)
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64 && p >= bits && p <= 2 * bits - 2 && s_test(
        d,
        bits,
        p,
    ) && (p == bits || !s_test(d, bits, p - 1))) || s_anc(d, bits) * ((arith::pow2(p as nat) / d as int + 1) * d as int - arith::pow2(
        p as nat,
    )) < arith::pow2(p as nat)
{
    if d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64 && p >= bits && p <= 2 * bits - 2 && s_test(
        d,
        bits,
        p,
    ) && (p == bits || !s_test(d, bits, p - 1)) {
        smagic_args(d, bits);
        pow2_not_multiple(d, (bits - 1) as nat);
        arith::pow2_add((bits - 1) as nat, 1);
        arith::pow2_add((p - 1) as nat, 1);
        arith::pow2_le(bits as nat, p as nat);
        let mut e1: int = 1;
        if p != bits {
            arith::div_mod(arith::pow2((p - 1) as nat), d as int);
            e1 = d as int - arith::pow2((p - 1) as nat) % d as int;
        }
        let a = s_anc(d, bits);
        let x = arith::pow2(p as nat) as int;
        assert x > a * (d as int - x % d as int) by {};
        if p != bits {
            assert arith::pow2((p - 1) as nat) <= a * e1 && x / 2 == arith::pow2((p - 1) as nat) by {};
        }
        exit_core(d as int, arith::pow2((bits - 1) as nat), a, x, e1);
    }
}

lemma smagic_last(d: u64, bits: u32)
    ensures !(d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64) || s_test(
        d,
        bits,
        2 * bits - 2,
    )
{
    if d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64 {
        smagic_args(d, bits);
        let p = 2 * bits - 2;
        arith::pow2_add((bits - 1) as nat, (bits - 1) as nat);
        arith::div_mod(arith::pow2(p as nat), d as int);
        smagic_ends(
            arith::pow2(p as nat),
            d as int,
            d as int - arith::pow2(p as nat) % d as int,
            arith::pow2((bits - 1) as nat),
        );
    }
}

lemma signed_core(n: int, d: int, m: int, p: int, h: int, c: int, a: int)
    requires d >= 3 && h > d && h % d != 0 && c >= 2 && p == c * h && n >= -h && n < h
    requires a == h - 1 - h % d && m == p / d + 1 && a * ((p / d + 1) * d - p) < p
    ensures fdiv(n * m, p) + if n < 0 {
        1
    } else {
        0
    } == n / d
{
    arith::mul_eq(a, (p / d + 1) * d - p, m * d - p);
    smagic_holds(n, d, m, p, h, c);
}

lemma signed_divides(d: u64, bits: u32, n: int, m: u64, s: u32)
    requires d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64
    requires n >= -(arith::pow2((bits - 1) as nat) as int) && n < arith::pow2((bits - 1) as nat)
    requires s < bits && m as int == arith::pow2((bits + s) as nat) / d as int + 1
    requires s_anc(d, bits) * ((arith::pow2((bits + s) as nat) / d as int + 1) * d as int - arith::pow2(
        (bits + s) as nat,
    )) < arith::pow2((bits + s) as nat)
    ensures fdiv(n * m as int, arith::pow2((bits + s) as nat)) + if n < 0 {
        1
    } else {
        0
    } == n / d as int
{
    let p = arith::pow2((bits + s) as nat);
    let h = arith::pow2((bits - 1) as nat);
    let c = arith::pow2((s + 1) as nat);
    smagic_args(d, bits);
    pow2_not_multiple(d, (bits - 1) as nat);
    arith::pow2_add((s + 1) as nat, (bits - 1) as nat);
    arith::pow2_le(1, (s + 1) as nat);
    assert arith::pow2(1) == 2 by {};
    assert p == c * h by {};
    signed_core(n, d as int, m as int, p, h, c, s_anc(d, bits));
}

lemma smagic_divides(d: u64, bits: u32, n: int)
    requires d >= 3 && (d & d - 1) != 0 && bits >= 3 && bits <= 64 && d < 1u64 << (bits - 1) as u64
    requires n >= -(arith::pow2((bits - 1) as nat) as int) && n < arith::pow2((bits - 1) as nat)
    ensures fdiv(n * smagic(d, bits).m as int, arith::pow2((bits + smagic(d, bits).s) as nat)) + if n < 0 {
        1
    } else {
        0
    } == n / d as int
{
    signed_divides(d, bits, n, smagic(d, bits).m, smagic(d, bits).s);
}
spec fn width(m: u64) bool {
    return m == 0xFF || m == 0xFFFF || m == 0xFFFF_FFFF || m == 0xFFFF_FFFF_FFFF_FFFF;
}

spec fn sv(x: u64, m: u64) int {
    return if x > m >> 1 {
        x as int - m as int - 1
    } else {
        x as int
    };
}

spec fn wrap(v: int, m: u64) int {
    return v % (m as int + 1);
}

lemma wrap_is(v: int, q: int, r: int, m: u64)
    requires 0 <= v && 0 <= r && r <= m as int && v == q * (m as int + 1) + r
    ensures wrap(v, m) == r
{
    arith::mod_unique(v, q, r, m as int + 1);
}
lemma sv_of(r: int, s: int, m: u64)
    requires width(m)
    requires 0 <= r
    requires r <= m as int
    requires -((m >> 1) as int) - 1 <= s
    requires s <= (m >> 1) as int
    requires r == s || r == s + m as int + 1
    ensures sv(r as u64, m) == s
{
    assert (r as u64) as int == r by {};
}

lemma ub_below(x: u64, c: u64)
    requires x < c
    ensures 1 <= c && x <= c - 1
{}

lemma ub_nonneg(x: u64, m: u64)
    requires width(m) && x <= m && sv(x, m) >= 0
    ensures x <= m >> 1
{}

lemma ub_up(x: u64, f: u64, u: u64)
    requires x <= f && f <= u
    ensures x <= u
    ensures !(x < f) || 1 <= u && x <= u - 1
{}

lemma ub_srange(x: u64, m: u64, lo: int, hi: int)
    requires width(m) && x <= m && lo <= sv(x, m) && sv(x, m) <= hi && lo >= 0
    ensures lo <= x as int && x as int <= hi
{}

lemma ub_and(x: u64, y: u64, ux: u64)
    requires x <= ux
    ensures (x & y) <= ux && (y & x) <= ux
{}

lemma ub_lshr(x: u64, hi: u64, s: u64)
    requires x <= hi && s < 64
    ensures x >> s <= hi >> s && x >> s <= x
{}

lemma ub_urem(x: u64, d: u64)
    requires d != 0
    ensures x % d <= d - 1
{}

lemma ub_udiv(x: u64, hi: u64, d: u64)
    requires x <= hi && d != 0
    ensures x / d <= hi / d && x / d <= x
{}

lemma ub_shl(x: u64, ux: u64, s: u64, m: u64)
    requires width(m) && x <= ux && s < 64 && ux <= m >> s
    ensures (x << s & m) <= ux << s
{}

lemma ub_mul(x: u64, y: u64, ux: u64, uy: u64, m: u64)
    requires x <= ux && y <= uy && (uy == 0 || ux <= m / uy)
    ensures (x.wrapping_mul(y) & m) <= ux * uy
{
    assert ux as int * uy as int <= m as int by {};
    assert x as int * y as int <= ux as int * uy as int by {};
    assert x.wrapping_mul(y) as int == x as int * y as int by {};
}

lemma ub_add(x: u64, y: u64, ux: u64, uy: u64, m: u64)
    requires width(m) && x <= ux && y <= uy && uy <= m && ux <= m - uy
    ensures (x.wrapping_add(y) & m) <= ux + uy
{}

lemma ub_sub_const(x: u64, lo: u64, hi: u64, k: u64, m: u64)
    requires width(m) && lo <= x && x <= hi && hi <= m && k <= lo
    ensures (x.wrapping_sub(k) & m) <= hi - k
{}

lemma ub_sext(x: u64, ux: u64, ms: u64)
    requires width(ms) && x <= ux && ux <= ms >> 1
    ensures sv(x, ms) == x as int
{}

lemma ub_trunc(x: u64, ux: u64, m: u64)
    requires width(m) && x <= ux && ux <= m
    ensures (x & m) == x
{}

lemma ub_cmp_zext(c: bool, x: u64, m: u64)
    requires x <= m
    ensures if c {
        1u64
    } else {
        0u64
    } <= 1 && x <= m
{}

lemma top_bit_order(x: u64, lo: u64, rx: usize, rl: usize)
    requires 1 <= lo && lo <= x && rx < 64 && rl < 64
    requires x >> (63 - rx) as u64 == 1 && lo >> (63 - rl) as u64 == 1
    ensures rx <= rl
{}

lemma ub_zeros(x: u64, lo: u64)
    requires 1 <= lo && lo <= x
    ensures x.leading_zeros() <= lo.leading_zeros()
    ensures x.trailing_zeros() <= 63
{
    assert x.leading_zeros() < 64 && lo.leading_zeros() < 64 by {};
    top_bit_order(x, lo, x.leading_zeros(), lo.leading_zeros());
}

lemma lb_above(x: u64, c: u64, m: u64)
    requires c < x && x <= m
    ensures c + 1 <= x
{}

lemma lb_nonzero(x: u64)
    requires x != 0
    ensures 1 <= x
{}

lemma lb_sub_const(x: u64, lx: u64, d: u64, m: u64)
    requires width(m) && x <= m && lx <= x && d <= lx
    ensures (x.wrapping_sub(d) & m) == x - d && x - d >= lx - d
{}

lemma lb_add_as_sub(x: u64, k: u64, m: u64)
    requires width(m) && x <= m && k <= m
    ensures (x.wrapping_add(k) & m) == (x.wrapping_sub((m - k).wrapping_add(1) & m) & m)
{}

lemma lb_sub_ne(x: u64, y: u64, m: u64)
    requires width(m) && x <= m && y <= m && x != y
    ensures (x.wrapping_sub(y) & m) >= 1
{}

lemma lb_sub_range(x: u64, y: u64, lx: u64, hy: u64, m: u64)
    requires width(m) && x <= m && y <= m && lx <= x && y <= hy && hy < lx
    ensures (x.wrapping_sub(y) & m) == x - y && x - y >= lx - hy
{}

lemma lb_xor_ne(x: u64, y: u64, m: u64)
    requires width(m) && x <= m && y <= m && x != y
    ensures ((x ^ y) & m) >= 1
{}

lemma lb_select(c: bool, x: u64, y: u64, lx: u64, ly: u64)
    requires lx <= x && ly <= y
    ensures if c {
        x
    } else {
        y
    } >= if lx <= ly {
        lx
    } else {
        ly
    }
    ensures if x < y {
        y
    } else {
        x
    } >= if lx >= ly {
        lx
    } else {
        ly
    }
{}

lemma ub_select(c: bool, x: u64, y: u64, hx: u64, hy: u64)
    requires x <= hx && y <= hy
    ensures if c {
        x
    } else {
        y
    } <= if hx >= hy {
        hx
    } else {
        hy
    }
    ensures if x < y {
        x
    } else {
        y
    } <= if hx <= hy {
        hx
    } else {
        hy
    }
{}

lemma lb_or(x: u64, y: u64)
    ensures (x | y) >= x && (x | y) >= y
{}

lemma sr_unsigned(x: u64, lo: u64, hi: u64, m: u64)
    requires width(m) && lo <= x && x <= hi && hi <= m >> 1
    ensures lo as int <= sv(x, m) && sv(x, m) <= hi as int
{}

lemma sr_least(x: u64, c: u64, m: u64)
    requires width(m) && x <= m && sv(x, m) >= 0 && c <= x
    ensures c as int <= sv(x, m)
{}

lemma sr_select(a: int, b: int, al: int, ah: int, bl: int, bh: int)
    requires al <= a && a <= ah && bl <= b && b <= bh
    ensures if a >= b {
        a
    } else {
        b
    } >= if al >= bl {
        al
    } else {
        bl
    }
    ensures if a >= b {
        a
    } else {
        b
    } <= if ah >= bh {
        ah
    } else {
        bh
    }
    ensures if a <= b {
        a
    } else {
        b
    } >= if al <= bl {
        al
    } else {
        bl
    }
    ensures if a <= b {
        a
    } else {
        b
    } <= if ah <= bh {
        ah
    } else {
        bh
    }
    ensures if al <= bl {
        al
    } else {
        bl
    } <= a
    ensures a <= if ah >= bh {
        ah
    } else {
        bh
    }
{}

lemma sr_add(x: u64, c: u64, m: u64)
    requires width(m) && x <= m && c <= m
    requires -((m >> 1) as int) - 1 <= sv(x, m) + sv(c, m) && sv(x, m) + sv(c, m) <= (m >> 1) as int
    ensures sv(wrap(x as int + c as int, m) as u64, m) == sv(x, m) + sv(c, m)
{
    let s = sv(x, m) + sv(c, m);
    let v = x as int + c as int;
    let r = if s >= 0 {
        s
    } else {
        s + m as int + 1
    };
    assert v == r || v == r + m as int + 1 by {};
    if v == r {
        wrap_is(v, 0, r, m);
    } else {
        wrap_is(v, 1, r, m);
    }
    sv_of(r, s, m);
}

lemma sr_sub(x: u64, c: u64, m: u64)
    requires width(m) && x <= m && c <= m
    requires -((m >> 1) as int) - 1 <= sv(x, m) - sv(c, m) && sv(x, m) - sv(c, m) <= (m >> 1) as int
    ensures sv(wrap(x as int + m as int + 1 - c as int, m) as u64, m) == sv(x, m) - sv(c, m)
{
    let mm = m as int + 1;
    let s = sv(x, m) - sv(c, m);
    let v = x as int + mm - c as int;
    let r = if s >= 0 {
        s
    } else {
        s + mm
    };
    assert v == r || v == r + mm || v == r + 2 * mm by {};
    if v == r {
        wrap_is(v, 0, r, m);
    } else if v == r + mm {
        wrap_is(v, 1, r, m);
    } else {
        wrap_is(v, 2, r, m);
    }
    sv_of(r, s, m);
}

lemma sr_mul(x: u64, c: u64, m: u64)
    requires width(m) && x <= m && c <= m >> 1
    requires -((m >> 1) as int) - 1 <= sv(x, m) * c as int && sv(x, m) * c as int <= (m >> 1) as int
    ensures sv(wrap(x as int * c as int, m) as u64, m) == sv(x, m) * c as int
{
    let mm = m as int + 1;
    let s = sv(x, m) * c as int;
    let v = x as int * c as int;
    let r = if s >= 0 {
        s
    } else {
        s + mm
    };
    if x > m >> 1 {
        arith::mul_eq(c as int, x as int, sv(x, m) + mm);
        assert v == s + c as int * mm by {};
        if s >= 0 {
            wrap_is(v, c as int, r, m);
        } else {
            wrap_is(v, c as int - 1, r, m);
        }
    } else {
        wrap_is(v, 0, r, m);
    }
    sv_of(r, s, m);
}

lemma sr_zext(x: u64, ms: u64, md: u64)
    requires width(ms) && width(md) && ms <= md && x <= ms && sv(x, ms) >= 0
    ensures sv(x, md) == sv(x, ms)
{}

lemma sr_sext(x: u64, ms: u64, md: u64)
    requires width(ms) && width(md) && ms <= md && x <= ms
    ensures sv(wrap(sv(x, ms) + md as int + 1, md) as u64, md) == sv(x, ms)
{
    let s = sv(x, ms);
    let mm = md as int + 1;
    let r = if s >= 0 {
        s
    } else {
        s + mm
    };
    if s >= 0 {
        wrap_is(s + mm, 1, r, md);
    } else {
        wrap_is(s + mm, 0, r, md);
    }
    sv_of(r, s, md);
}

lemma rf_sub_xor(k: u64, x: u64)
    requires (k & k.wrapping_add(1)) == 0 && x <= k
    ensures k - x == (x ^ k)
{}

lemma rf_sub_xor_mask(x: u64, m: u64)
    requires width(m) && x <= m
    ensures (m.wrapping_sub(x) & m) == (x ^ m)
{}

lemma rf_urem(x: u64, hi: u64, c: u64)
    requires x <= hi && hi < c
    ensures x % c == x && x / c == 0
{}

lemma rf_lshr(x: u64, hi: u64, c: u64)
    requires x <= hi && c < 64 && hi >> c == 0
    ensures x >> c == 0
{}

lemma rf_and(x: u64, hi: u64, c: u64)
    requires (c & c.wrapping_add(1)) == 0 && x <= hi && hi <= c
    ensures (x & c) == x
{}

lemma rf_signed(x: int, lo: int, hi: int, k: int)
    requires lo <= x && x <= hi
    ensures !(hi < k) || x < k
    ensures !(hi <= k) || x <= k
    ensures !(lo > k) || x > k
    ensures !(lo >= k) || x >= k
{}

lemma rf_signed_as_unsigned(x: u64, hi: u64, k: u64, m: u64)
    requires width(m) && x <= hi && hi <= m >> 1 && k <= m
    ensures !(k > m >> 1) || sv(x, m) > sv(k, m)
    ensures k > m >> 1 || sv(x, m) < sv(k, m) == x < k && sv(x, m) <= sv(k, m) == x <= k
{}

lemma rf_unsigned(x: u64, hi: u64, k: u64)
    requires x <= hi
    ensures !(hi < k) || x < k && x != k
    ensures !(hi <= k) || x <= k
{}

lemma am_sub(x: u64, y: u64)
    requires y <= x
    ensures x - y <= x && (y == 0 || x - y < x)
{}

lemma up_min(x: u64, u: u64, w: u64)
    requires x < if u < w {
        u
    } else {
        w
    }
    ensures x < u && x < w
{}

lemma up_urem(w: u64, n: u64)
    requires n >= 1
    ensures w % n < n && w % n <= w
{}

lemma of_shr_nonzero(a: u64, k: u64)
    requires k < 64 && a >> k != 0
    ensures a >= 1
{}

lemma ec_bounds(x: u64, c: u64, f: u64)
    requires x == c && x <= f
    ensures c <= f && (!(f <= x) || f == c)
{}

lemma of_ne(x: u64, k: u64)
    requires x != k
    ensures !(k <= x) || k + 1 <= x
    ensures !(x <= k) || 1 <= k && x <= k - 1
{}

lemma of_slt_as_ult(x: u64, y: u64, m: u64)
    requires width(m) && x <= m && y <= m
    ensures !(sv(x, m) >= 0 && sv(x, m) < sv(y, m)) || x < y
    ensures !(sv(y, m) >= 0 && sv(x, m) >= sv(y, m)) || x >= y
{}

lemma of_chain(lo: int, hi: int, d: int, l: int, h: int)
    requires d == 0 || d == 1
    requires lo + d <= hi
    ensures !(l <= lo) || l + d <= hi
    ensures !(hi <= h) || lo <= h - d
{}

lemma of_below(x: u64, y: u64, u: u64, w: u64)
    requires x < y
    ensures 1 <= y
    ensures !(x == if u < w {
        w
    } else {
        u
    }) || u < y && w < y
{}

lemma shv(v: u64, e: u64, m: u64)
    requires width(m) && v <= m && e <= m && sv(v, m) >= 0 && sv(v, m) <= sv(e, m)
    ensures v <= e
{}

lemma shv_pred(v: u64, n: u64, m: u64)
    requires width(m) && v <= m && n <= m && sv(v, m) >= 0
    requires sv(v, m) <= sv(wrap(n as int + m as int, m) as u64, m)
    ensures v < n
{}

lemma sc_nonneg_below(p: u64, n: u64, m: u64)
    requires width(m) && p <= m && n <= m && sv(p, m) >= 0 && sv(p, m) < sv(n, m)
    ensures p < n
{}

lemma sc_up(e: int, p: int, b: int, k: int, tmax: int)
    requires e <= p && p <= b && k > 0 && b + k <= tmax
    ensures e <= p + k && p + k <= b + k && p + k <= tmax
{}

lemma sc_down(e: int, p: int, b: int, k: int, tmin: int)
    requires b <= p && p <= e && k < 0 && b + k >= tmin
    ensures b + k <= p + k && p + k <= e && tmin <= p + k
{}

lemma pb_mid(lo: u64, p: u64, c: u64)
    requires lo < p && c >= 1 && c < 64
    ensures lo + (p - lo >> c) < p
{}

lemma pb_mid_div(lo: u64, p: u64, c: u64)
    requires lo < p && c >= 2
    ensures lo + (p - lo) / c < p
{
    let d = (p - lo) as int;
    arith::div_mod(d, c as int);
    arith::mul_le(2, c as int, d / c as int);
}

lemma pb_half_sum(lo: u64, p: u64, m: u64)
    requires width(m) && lo < p && p <= m >> 1
    ensures lo + p <= m && lo + p >> 1 < p
{}

lemma pb_down(p: u64, k: u64, lo: u64, m: u64)
    requires p <= m && lo <= p && k <= lo
    ensures wrap(p as int + m as int + 1 - k as int, m) == p as int - k as int && p - k <= p
{
    arith::mod_unique(p as int + m as int + 1 - k as int, 1, p as int - k as int, m as int + 1);
}

lemma pb_up(p: u64, k: u64, m: u64)
    requires k <= m && p <= m - k
    ensures wrap(p as int + k as int, m) == p as int + k as int && p <= p + k
{}

lemma eu_below(p: u64, c: u64, k: u64, m: u64)
    requires c <= m && k <= m && p < c && c - 1 <= m - k
    ensures wrap(p as int + k as int, m) <= c as int - 1 + k as int
{}

lemma eu_at_most(p: u64, c: u64, k: u64, m: u64)
    requires c <= m && k <= m && p <= c && c <= m - k
    ensures wrap(p as int + k as int, m) <= c as int + k as int
{}

lemma od_succ(a: u64, x: u64, m: u64)
    requires a < x && x <= m
    ensures wrap(a as int + 1, m) == a as int + 1 && !(x < a + 1)
{}

lemma od_diff_nonzero(a: u64, q: u64)
    requires q < a
    ensures a - q != 0
{}

lemma od_succ_nonzero(a: u64, f: u64, m: u64)
    requires f <= m && a < f
    ensures wrap(a as int + 1, m) != 0
{}

lemma od_chunk(k: u64, n: u64, s: u64, c: u64)
    requires s < 64 && k < n >> s && 1 <= c && c <= 1 << s
    ensures (k << s) as int + c as int <= n as int
{
    let p = 1u64 << s;
    let q = n >> s;
    assert q as int * p as int <= n as int by {};
    arith::mul_le(k as int + 1, q as int, p as int);
    assert k <= 0xFFFF_FFFF_FFFF_FFFF >> s by {};
    assert (k << s) as int == k as int * p as int by {};
}

lemma od_less_k(x: u64, y: u64, k: u64)
    requires 1 <= k && k <= y && x <= y - k
    ensures x < y
{}

lemma od_row(q: u64, w: u64, z: u64, h: u64, y: u64)
    requires z < w && q < h && w as int * h as int <= y as int
    ensures q as int * w as int + z as int < y as int
{
    arith::mul_le(q as int + 1, h as int, w as int);
}

lemma od_offset(p: u64, k: u64, w: u64, y: u64)
    requires k <= w && p < w - k && w <= y
    ensures p + k < y
{}

lemma od_bounds(x: u64, y: u64, hx: u64, ly: u64, lx: u64, hy: u64)
    requires x <= hx && ly <= y && lx <= x && y <= hy
    ensures !(hx < ly) || x < y
    ensures !(lx >= hy) || !(x < y)
{}

lemma oo_below(x: int, u: int, s: int, ya: int, dy: int)
    requires x <= u + s && (u <= ya && s + 1 <= dy || u < ya && s <= dy)
    ensures x < ya + dy
{}

lemma oo_not_below(y: int, u: int, s: int, xa: int, dx: int)
    requires y <= u + s && (u <= xa && s <= dx || u < xa && s <= dx + 1)
    ensures y <= xa + dx
{}

lemma room_sub(a: u64, k: u64, ra: u64, m: u64)
    requires width(m) && a <= m && k <= a && ra <= m && a <= m - ra
    ensures a - k <= m - ra - k
{}

lemma lz_wrap(v: int, i: int, p: int, n: int, m: u64)
    requires v >= 0 && p >= 1 && v == i * p && m as int + 1 == n * p
    ensures wrap(v, m) % p == 0
{
    let mm = m as int + 1;
    arith::div_mod(v, mm);
    let q = v / mm;
    arith::mul_eq(q, mm, n * p);
    assert v % mm == (i - q * n) * p by {};
    arith::mod_unique(v % mm, i - q * n, 0, p);
}

lemma lz_add(x: u64, y: u64, i: int, j: int, p: int, n: int, m: u64)
    requires p >= 1 && x as int == i * p && y as int == j * p && m as int + 1 == n * p
    ensures wrap(x as int + y as int, m) % p == 0
{
    lz_wrap(x as int + y as int, i + j, p, n, m);
}

lemma lz_sub(x: u64, y: u64, i: int, j: int, p: int, n: int, m: u64)
    requires p >= 1 && x as int == i * p && y as int == j * p && m as int + 1 == n * p && y <= m
    ensures wrap(x as int + m as int + 1 - y as int, m) % p == 0
{
    lz_wrap(x as int + m as int + 1 - y as int, i + n - j, p, n, m);
}

lemma lz_fewer(x: int, i: int, p: int, r: int)
    requires x == i * (p * r)
    ensures x == i * r * p
{}

lemma lz_mul(x: u64, y: u64, i: int, j: int, p: int, q: int)
    requires x as int == i * p && y as int == j * q
    ensures x as int * y as int == i * j * (p * q)
{
    arith::mul_eq(x as int, y as int, j * q);
    arith::mul_eq(j * q, x as int, i * p);
}

lemma lz_and(x: u64, y: u64, lo: u64)
    requires (lo & lo.wrapping_add(1)) == 0 && (x & lo) == 0
    ensures (x & y & lo) == 0 && (y & x & lo) == 0
{}

lemma jn_sle_sub(p: u64, k: u64, w: u64, m: u64)
    requires width(m) && p <= m && k <= m >> 1 && w <= m
    requires sv(p, m) <= sv(w, m) && -((m >> 1) as int) - 1 + k as int <= sv(p, m)
    ensures sv(wrap(p as int + m as int + 1 - k as int, m) as u64, m) <= sv(w, m)
{
    sr_sub(p, k, m);
}

lemma is_nan_holds(v: f64, u: f32)
    ensures is_nan(T_F64, v.to_bits()) == (v != v)
    ensures is_nan(T_F32, u.to_bits()) == (u != u)
{}

lemma regular_holds(v: f64, u: f32)
    ensures regular(T_F64, v.to_bits()) == v.is_normal()
    ensures regular(T_F32, u.to_bits()) == u.is_normal()
{}

lemma neg0_add_holds(v: f64, u: f32)
    ensures v != v || (f64::from_bits(0x8000000000000000) + v).to_bits() == v.to_bits()
    ensures u != u || (f32::from_bits(0x80000000) + u).to_bits() == u.to_bits()
    ensures f64::from_bits(0x8000000000000000) + v != f64::from_bits(0x8000000000000000) + v == (v != v)
    ensures f32::from_bits(0x80000000) + u != f32::from_bits(0x80000000) + u == (u != u)
{}

lemma one_mul_holds(v: f64, u: f32)
    ensures v != v || (f64::from_bits(0x3FF0000000000000) * v).to_bits() == v.to_bits()
    ensures u != u || (f32::from_bits(0x3F800000) * u).to_bits() == u.to_bits()
    ensures v != v || (v / f64::from_bits(0x3FF0000000000000)).to_bits() == v.to_bits()
    ensures u != u || (u / f32::from_bits(0x3F800000)).to_bits() == u.to_bits()
{}

lemma fast_math_holds(v: f64, u: f32)
    ensures v != v || v + 0.0 == v
    ensures u != u || u + 0.0f32 == u
    ensures !v.is_finite() || v * 0.0 == 0.0 && (v - v).to_bits() == 0
    ensures !u.is_finite() || u * 0.0f32 == 0.0f32 && (u - u).to_bits() == 0
{}

lemma reciprocal_holds(v: f64, u: f32)
    ensures v != v || (v / 2.0).to_bits() == (v * 0.5).to_bits() && (v / 4.0).to_bits() == (v * 0.25).to_bits()
    ensures u != u || (u / 2.0f32).to_bits() == (u * 0.5f32).to_bits() && (u / 4.0f32).to_bits() == (u * 0.25f32).to_bits()
    ensures v != v || (v / 0.5).to_bits() == (v * 2.0).to_bits()
{}

spec fn folded(op: u8, ty: u8, x: u64, y: u64) u64 {
    let mut r: u64 = 0;
    let _ = le::int_fold(op, ty, 8, x, y, &mut r);
    return r;
}

spec fn fits_type(ty: u8, x: u64) bool {
    return ty >= T_I8 && ty <= T_I64 && x == trunc_bits(x, type_bits(ty, 8));
}

lemma identities(ty: u8, x: u64)
    requires fits_type(ty, x)
    ensures folded(O_ADD, ty, x, 0) == x && folded(O_SUB, ty, x, 0) == x
    ensures folded(O_OR, ty, x, 0) == x && folded(O_XOR, ty, x, 0) == x
    ensures folded(O_SHL, ty, x, 0) == x && folded(O_LSHR, ty, x, 0) == x && folded(O_ASHR, ty, x, 0) == x
    ensures folded(O_MUL, ty, x, 1) == x && folded(O_UDIV, ty, x, 1) == x
    ensures folded(O_AND, ty, x, trunc_bits(0xFFFFFFFFFFFFFFFF, type_bits(ty, 8))) == x
    ensures folded(O_MUL, ty, x, 0) == 0 && folded(O_AND, ty, x, 0) == 0
    ensures folded(O_OR, ty, x, trunc_bits(0xFFFFFFFFFFFFFFFF, type_bits(ty, 8))) == trunc_bits(
        0xFFFFFFFFFFFFFFFF,
        type_bits(ty, 8),
    )
{}

lemma sdiv_one_8(x: u64)
    requires fits_type(T_I8, x)
    ensures folded(O_SDIV, T_I8, x, 1) == x
{}

lemma sdiv_one_16(x: u64)
    requires fits_type(T_I16, x)
    ensures folded(O_SDIV, T_I16, x, 1) == x
{}

lemma sdiv_one_32(x: u64)
    requires fits_type(T_I32, x)
    ensures folded(O_SDIV, T_I32, x, 1) == x
{}

lemma sdiv_one_64(x: u64)
    requires fits_type(T_I64, x)
    ensures folded(O_SDIV, T_I64, x, 1) == x
{}

lemma mul_ones_8(x: u64)
    requires fits_type(T_I8, x)
    ensures folded(O_MUL, T_I8, x, 0xFF) == folded(O_NEG, T_I8, x, 0)
{
    assert x.wrapping_mul(0xFF) == (x << 8).wrapping_sub(x) by {};
}

lemma mul_ones_16(x: u64)
    requires fits_type(T_I16, x)
    ensures folded(O_MUL, T_I16, x, 0xFFFF) == folded(O_NEG, T_I16, x, 0)
{
    assert x.wrapping_mul(0xFFFF) == (x << 16).wrapping_sub(x) by {};
}

lemma mul_ones_32(x: u64)
    requires fits_type(T_I32, x)
    ensures folded(O_MUL, T_I32, x, 0xFFFFFFFF) == folded(O_NEG, T_I32, x, 0)
{
    assert x.wrapping_mul(0xFFFFFFFF) == (x << 32).wrapping_sub(x) by {};
}

lemma mul_ones_64(x: u64)
    requires fits_type(T_I64, x)
    ensures folded(O_MUL, T_I64, x, 0xFFFFFFFFFFFFFFFF) == folded(O_NEG, T_I64, x, 0)
{
    assert x.wrapping_mul(0xFFFFFFFFFFFFFFFF) == 0u64.wrapping_sub(x) by {};
}

lemma negations(ty: u8, x: u64, y: u64)
    requires fits_type(ty, x) && fits_type(ty, y)
    ensures folded(O_ADD, ty, x, folded(O_NEG, ty, y, 0)) == folded(O_SUB, ty, x, y)
    ensures folded(O_SUB, ty, x, folded(O_NEG, ty, y, 0)) == folded(O_ADD, ty, x, y)
    ensures folded(O_ADD, ty, folded(O_NEG, ty, x, 0), y) == folded(O_SUB, ty, y, x)
    ensures folded(O_AND, ty, x, x) == x && folded(O_OR, ty, x, x) == x
    ensures folded(O_SUB, ty, x, x) == 0 && folded(O_XOR, ty, x, x) == 0
{}

lemma cancels(ty: u8, x: u64, y: u64)
    requires fits_type(ty, x) && fits_type(ty, y)
    ensures folded(O_SUB, ty, folded(O_SUB, ty, x, y), x) == folded(O_NEG, ty, y, 0)
    ensures folded(O_SUB, ty, x, folded(O_ADD, ty, x, y)) == folded(O_NEG, ty, y, 0)
    ensures folded(O_SUB, ty, x, folded(O_ADD, ty, y, x)) == folded(O_NEG, ty, y, 0)
    ensures folded(O_SUB, ty, x, folded(O_SUB, ty, x, y)) == y
    ensures folded(O_SUB, ty, folded(O_ADD, ty, x, y), x) == y
    ensures folded(O_SUB, ty, folded(O_ADD, ty, x, y), y) == x
    ensures folded(O_ADD, ty, folded(O_SUB, ty, x, y), y) == x
    ensures folded(O_ADD, ty, y, folded(O_SUB, ty, x, y)) == x
{}

lemma commutes(ty: u8, x: u64, y: u64)
    requires fits_type(ty, x) && fits_type(ty, y)
    ensures folded(O_ADD, ty, x, y) == folded(O_ADD, ty, y, x) && folded(O_MUL, ty, x, y) == folded(O_MUL, ty, y, x)
    ensures folded(O_AND, ty, x, y) == folded(O_AND, ty, y, x) && folded(O_OR, ty, x, y) == folded(O_OR, ty, y, x)
    ensures folded(O_XOR, ty, x, y) == folded(O_XOR, ty, y, x)
{}

lemma opposite_eq(c: u16, ty: u8, x: u64, y: u64)
    requires c <= C_NE && fits_type(ty, x) && fits_type(ty, y)
    ensures le::icmp(opposite(c), ty, 8, x, y) == !le::icmp(c, ty, 8, x, y)
{
    if c == C_EQ {
        assert le::icmp(opposite(C_EQ), ty, 8, x, y) == !le::icmp(C_EQ, ty, 8, x, y) by {};
    } else {
        assert le::icmp(opposite(C_NE), ty, 8, x, y) == !le::icmp(C_NE, ty, 8, x, y) by {};
    }
}

lemma opposite_signed(c: u16, ty: u8, x: u64, y: u64)
    requires c >= C_SLT && c <= C_SGE && fits_type(ty, x) && fits_type(ty, y)
    ensures le::icmp(opposite(c), ty, 8, x, y) == !le::icmp(c, ty, 8, x, y)
{
    if c == C_SLT {
        assert le::icmp(opposite(C_SLT), ty, 8, x, y) == !le::icmp(C_SLT, ty, 8, x, y) by {};
    } else if c == C_SLE {
        assert le::icmp(opposite(C_SLE), ty, 8, x, y) == !le::icmp(C_SLE, ty, 8, x, y) by {};
    } else if c == C_SGT {
        assert le::icmp(opposite(C_SGT), ty, 8, x, y) == !le::icmp(C_SGT, ty, 8, x, y) by {};
    } else {
        assert le::icmp(opposite(C_SGE), ty, 8, x, y) == !le::icmp(C_SGE, ty, 8, x, y) by {};
    }
}

lemma opposite_unsigned(c: u16, ty: u8, x: u64, y: u64)
    requires c >= C_ULT && c <= C_UGE && fits_type(ty, x) && fits_type(ty, y)
    ensures le::icmp(opposite(c), ty, 8, x, y) == !le::icmp(c, ty, 8, x, y)
{
    if c == C_ULT {
        assert le::icmp(opposite(C_ULT), ty, 8, x, y) == !le::icmp(C_ULT, ty, 8, x, y) by {};
    } else if c == C_ULE {
        assert le::icmp(opposite(C_ULE), ty, 8, x, y) == !le::icmp(C_ULE, ty, 8, x, y) by {};
    } else if c == C_UGT {
        assert le::icmp(opposite(C_UGT), ty, 8, x, y) == !le::icmp(C_UGT, ty, 8, x, y) by {};
    } else {
        assert le::icmp(opposite(C_UGE), ty, 8, x, y) == !le::icmp(C_UGE, ty, 8, x, y) by {};
    }
}

lemma opposites(c: u16, ty: u8, x: u64, y: u64)
    requires c <= C_UGE && fits_type(ty, x) && fits_type(ty, y)
    ensures le::icmp(opposite(c), ty, 8, x, y) == !le::icmp(c, ty, 8, x, y)
{
    if c <= C_NE {
        opposite_eq(c, ty, x, y);
    } else if c <= C_SGE {
        opposite_signed(c, ty, x, y);
    } else {
        opposite_unsigned(c, ty, x, y);
    }
}

spec fn converted(op: u8, from: u8, to: u8, x: u64) u64 {
    return le::int_convert(op, from, to, 8, x);
}

lemma trunc_of_zext_same(f: u8, t: u8, x: u64)
    requires fits_type(f, x) && f < t && t <= T_I64
    ensures converted(O_TRUNC, t, f, converted(O_ZEXT, f, t, x)) == x
{}

lemma trunc_of_sext_same(f: u8, t: u8, x: u64)
    requires fits_type(f, x) && f < t && t <= T_I64
    ensures converted(O_TRUNC, t, f, converted(O_SEXT, f, t, x)) == x
{}

lemma trunc_of_ext_same(op: u8, f: u8, t: u8, x: u64)
    requires (op == O_ZEXT || op == O_SEXT) && fits_type(f, x) && f < t && t <= T_I64
    ensures converted(O_TRUNC, t, f, converted(op, f, t, x)) == x
{
    if op == O_ZEXT {
        trunc_of_zext_same(f, t, x);
    } else {
        trunc_of_sext_same(f, t, x);
    }
}

lemma trunc_of_zext_narrow(f: u8, t: u8, g: u8, x: u64)
    requires fits_type(f, x) && f < t && t <= T_I64 && g >= T_I8 && g < f
    ensures converted(O_TRUNC, t, g, converted(O_ZEXT, f, t, x)) == converted(O_TRUNC, f, g, x)
{}

lemma trunc_of_sext_narrow(f: u8, t: u8, g: u8, x: u64)
    requires fits_type(f, x) && f < t && t <= T_I64 && g >= T_I8 && g < f
    ensures converted(O_TRUNC, t, g, converted(O_SEXT, f, t, x)) == converted(O_TRUNC, f, g, x)
{}

lemma trunc_of_ext_narrow(op: u8, f: u8, t: u8, g: u8, x: u64)
    requires (op == O_ZEXT || op == O_SEXT) && fits_type(f, x) && f < t && t <= T_I64 && g >= T_I8 && g < f
    ensures converted(O_TRUNC, t, g, converted(op, f, t, x)) == converted(O_TRUNC, f, g, x)
{
    if op == O_ZEXT {
        trunc_of_zext_narrow(f, t, g, x);
    } else {
        trunc_of_sext_narrow(f, t, g, x);
    }
}

lemma trunc_of_zext_wide(f: u8, t: u8, g: u8, x: u64)
    requires fits_type(f, x) && f < t && t <= T_I64 && g > f && g < t
    ensures converted(O_TRUNC, t, g, converted(O_ZEXT, f, t, x)) == converted(O_ZEXT, f, g, x)
{}

@prove_exhaustive
lemma widths_order(g: u8, t: u8)
    requires g >= T_I8 && g < t && t <= T_I64
    ensures type_bits(g, 8) < type_bits(t, 8) && type_bits(t, 8) <= 64
{}

lemma masks_nest(v: u64, a: u32, b: u32)
    requires a <= b && b <= 64
    ensures trunc_bits(trunc_bits(v, b), a) == trunc_bits(v, a)
{}

lemma trunc_of_sext_wide(f: u8, t: u8, g: u8, x: u64)
    requires fits_type(f, x) && f < t && t <= T_I64 && g > f && g < t
    ensures converted(O_TRUNC, t, g, converted(O_SEXT, f, t, x)) == converted(O_SEXT, f, g, x)
{
    widths_order(g, t);
    masks_nest(sign_extend(x, type_bits(f, 8)) as u64, type_bits(g, 8), type_bits(t, 8));
}

lemma trunc_of_ext_wide(op: u8, f: u8, t: u8, g: u8, x: u64)
    requires (op == O_ZEXT || op == O_SEXT) && fits_type(f, x) && f < t && t <= T_I64 && g > f && g < t
    ensures converted(O_TRUNC, t, g, converted(op, f, t, x)) == converted(op, f, g, x)
{
    if op == O_ZEXT {
        trunc_of_zext_wide(f, t, g, x);
    } else {
        trunc_of_sext_wide(f, t, g, x);
    }
}

lemma conversions(s: u8, f: u8, g: u8, x: u64)
    requires fits_type(s, x) && g >= T_I8 && g < f && f < s && s <= T_I64
    ensures converted(O_TRUNC, f, g, converted(O_TRUNC, s, f, x)) == converted(O_TRUNC, s, g, x)
    ensures converted(O_ZEXT, f, s, converted(O_ZEXT, g, f, trunc_bits(x, type_bits(g, 8)))) == converted(
        O_ZEXT,
        g,
        s,
        trunc_bits(x, type_bits(g, 8)),
    )
    ensures x > 64 || converted(O_ZEXT, g, s, converted(O_TRUNC, s, g, x)) == x
{}

lemma zero_product(ty: u8, x: u64, f: u64)
    requires fits_type(ty, x) && fits_type(ty, f) && (x == 0 || f == 0)
    ensures folded(O_MUL, ty, x, f) == 0
    ensures folded(O_NEG, ty, 0, 0) == 0 && folded(O_SUB, ty, 0, 0) == 0
{}

spec fn ones(ty: u8) u64 {
    return trunc_bits(0xFFFFFFFFFFFFFFFF, type_bits(ty, 8));
}

lemma reassoc_8(x: u64, a: u64, b: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, a) && fits_type(T_I8, b)
    ensures folded(O_ADD, T_I8, folded(O_ADD, T_I8, x, a), b) == folded(O_ADD, T_I8, x, folded(O_ADD, T_I8, a, b))
    ensures folded(O_ADD, T_I8, folded(O_SUB, T_I8, x, a), b) == folded(O_ADD, T_I8, x, folded(O_SUB, T_I8, b, a))
    ensures folded(O_SUB, T_I8, folded(O_ADD, T_I8, x, a), b) == folded(O_ADD, T_I8, x, folded(O_SUB, T_I8, a, b))
{}

lemma reassoc_16(x: u64, a: u64, b: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, a) && fits_type(T_I16, b)
    ensures folded(O_ADD, T_I16, folded(O_ADD, T_I16, x, a), b) == folded(O_ADD, T_I16, x, folded(O_ADD, T_I16, a, b))
    ensures folded(O_ADD, T_I16, folded(O_SUB, T_I16, x, a), b) == folded(O_ADD, T_I16, x, folded(O_SUB, T_I16, b, a))
    ensures folded(O_SUB, T_I16, folded(O_ADD, T_I16, x, a), b) == folded(O_ADD, T_I16, x, folded(O_SUB, T_I16, a, b))
{}

lemma low32(u: u64, v: u64)
    ensures ((u & 0xFFFFFFFF).wrapping_sub(v) & 0xFFFFFFFF) == (u.wrapping_sub(v) & 0xFFFFFFFF)
    ensures (u.wrapping_add(v & 0xFFFFFFFF) & 0xFFFFFFFF) == (u.wrapping_add(v) & 0xFFFFFFFF)
{}

lemma sums32(x: u64, a: u64, b: u64)
    ensures ((x.wrapping_add(a) & 0xFFFFFFFF).wrapping_add(b) & 0xFFFFFFFF) == (x.wrapping_add(
        a.wrapping_add(b) & 0xFFFFFFFF,
    ) & 0xFFFFFFFF)
    ensures ((x.wrapping_sub(a) & 0xFFFFFFFF).wrapping_add(b) & 0xFFFFFFFF) == (x.wrapping_add(
        b.wrapping_sub(a) & 0xFFFFFFFF,
    ) & 0xFFFFFFFF)
{}

lemma reassoc_32(x: u64, a: u64, b: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, a) && fits_type(T_I32, b)
    ensures folded(O_ADD, T_I32, folded(O_ADD, T_I32, x, a), b) == folded(O_ADD, T_I32, x, folded(O_ADD, T_I32, a, b))
    ensures folded(O_ADD, T_I32, folded(O_SUB, T_I32, x, a), b) == folded(O_ADD, T_I32, x, folded(O_SUB, T_I32, b, a))
    ensures folded(O_SUB, T_I32, folded(O_ADD, T_I32, x, a), b) == folded(O_ADD, T_I32, x, folded(O_SUB, T_I32, a, b))
{
    let p = x.wrapping_add(a) & 0xFFFFFFFF;
    let q = x.wrapping_sub(a) & 0xFFFFFFFF;
    assert folded(O_ADD, T_I32, x, a) == p && folded(O_SUB, T_I32, x, a) == q by {};
    let ab = a.wrapping_add(b) & 0xFFFFFFFF;
    let ba = b.wrapping_sub(a) & 0xFFFFFFFF;
    assert folded(O_ADD, T_I32, a, b) == ab && folded(O_SUB, T_I32, b, a) == ba by {};
    sums32(x, a, b);

    assert folded(O_ADD, T_I32, p, b) == (p.wrapping_add(b) & 0xFFFFFFFF) && folded(O_ADD, T_I32, q, b) == (q.wrapping_add(
        b,
    ) & 0xFFFFFFFF) by {};

    assert folded(O_ADD, T_I32, x, ab) == (x.wrapping_add(ab) & 0xFFFFFFFF) && folded(O_ADD, T_I32, x, ba) == (x.wrapping_add(
        ba,
    ) & 0xFFFFFFFF) by {};
    assert folded(O_SUB, T_I32, folded(O_ADD, T_I32, x, a), b) == (p.wrapping_sub(b) & 0xFFFFFFFF) by {};
    assert folded(O_SUB, T_I32, a, b) == (a.wrapping_sub(b) & 0xFFFFFFFF) by {};
    assert folded(O_ADD, T_I32, x, folded(O_SUB, T_I32, a, b)) == (x.wrapping_add(a.wrapping_sub(b) & 0xFFFFFFFF) & 0xFFFFFFFF) by {};
    low32(x.wrapping_add(a), b);
    low32(x, a.wrapping_sub(b));
    assert x.wrapping_add(a).wrapping_sub(b) == x.wrapping_add(a.wrapping_sub(b)) by {};
}

lemma reassoc_64(x: u64, a: u64, b: u64)
    requires fits_type(T_I64, x) && fits_type(T_I64, a) && fits_type(T_I64, b)
    ensures folded(O_ADD, T_I64, folded(O_ADD, T_I64, x, a), b) == folded(O_ADD, T_I64, x, folded(O_ADD, T_I64, a, b))
    ensures folded(O_ADD, T_I64, folded(O_SUB, T_I64, x, a), b) == folded(O_ADD, T_I64, x, folded(O_SUB, T_I64, b, a))
    ensures folded(O_SUB, T_I64, folded(O_ADD, T_I64, x, a), b) == folded(O_ADD, T_I64, x, folded(O_SUB, T_I64, a, b))
{}

lemma shift_pair_8(x: u64, k: u64)
    requires fits_type(T_I8, x) && k < type_bits(T_I8, 8) as u64
    ensures folded(O_LSHR, T_I8, folded(O_SHL, T_I8, x, k), k) == folded(O_AND, T_I8, x, ones(T_I8) >> k)
    ensures folded(O_SHL, T_I8, folded(O_LSHR, T_I8, x, k), k) == folded(
        O_AND,
        T_I8,
        x,
        folded(O_SHL, T_I8, ones(T_I8), k),
    )
{}

lemma shift_pair_16(x: u64, k: u64)
    requires fits_type(T_I16, x) && k < type_bits(T_I16, 8) as u64
    ensures folded(O_LSHR, T_I16, folded(O_SHL, T_I16, x, k), k) == folded(O_AND, T_I16, x, ones(T_I16) >> k)
    ensures folded(O_SHL, T_I16, folded(O_LSHR, T_I16, x, k), k) == folded(
        O_AND,
        T_I16,
        x,
        folded(O_SHL, T_I16, ones(T_I16), k),
    )
{}

lemma shift_pair_32(x: u64, k: u64)
    requires fits_type(T_I32, x) && k < type_bits(T_I32, 8) as u64
    ensures folded(O_LSHR, T_I32, folded(O_SHL, T_I32, x, k), k) == folded(O_AND, T_I32, x, ones(T_I32) >> k)
    ensures folded(O_SHL, T_I32, folded(O_LSHR, T_I32, x, k), k) == folded(
        O_AND,
        T_I32,
        x,
        folded(O_SHL, T_I32, ones(T_I32), k),
    )
{}

lemma shift_pair_64(x: u64, k: u64)
    requires fits_type(T_I64, x) && k < type_bits(T_I64, 8) as u64
    ensures folded(O_LSHR, T_I64, folded(O_SHL, T_I64, x, k), k) == folded(O_AND, T_I64, x, ones(T_I64) >> k)
    ensures folded(O_SHL, T_I64, folded(O_LSHR, T_I64, x, k), k) == folded(
        O_AND,
        T_I64,
        x,
        folded(O_SHL, T_I64, ones(T_I64), k),
    )
{}

lemma shift_shift_8(x: u64, a: u64, b: u64)
    requires fits_type(T_I8, x) && a < type_bits(T_I8, 8) as u64 && b < type_bits(T_I8, 8) as u64
    ensures a + b >= type_bits(T_I8, 8) as u64 || folded(O_SHL, T_I8, folded(O_SHL, T_I8, x, a), b) == folded(
        O_SHL,
        T_I8,
        x,
        a + b,
    )
    ensures a + b >= type_bits(T_I8, 8) as u64 || folded(O_LSHR, T_I8, folded(O_LSHR, T_I8, x, a), b) == folded(
        O_LSHR,
        T_I8,
        x,
        a + b,
    )
    ensures a + b >= type_bits(T_I8, 8) as u64 || folded(O_ASHR, T_I8, folded(O_ASHR, T_I8, x, a), b) == folded(
        O_ASHR,
        T_I8,
        x,
        a + b,
    )
    ensures a + b < type_bits(T_I8, 8) as u64 || folded(O_SHL, T_I8, folded(O_SHL, T_I8, x, a), b) == 0 && folded(
        O_LSHR,
        T_I8,
        folded(O_LSHR, T_I8, x, a),
        b,
    ) == 0
    ensures a + b < type_bits(T_I8, 8) as u64 || folded(O_ASHR, T_I8, folded(O_ASHR, T_I8, x, a), b) == folded(
        O_ASHR,
        T_I8,
        x,
        type_bits(T_I8, 8) as u64 - 1,
    )
{}

lemma shift_shift_16(x: u64, a: u64, b: u64)
    requires fits_type(T_I16, x) && a < type_bits(T_I16, 8) as u64 && b < type_bits(T_I16, 8) as u64
    ensures a + b >= type_bits(T_I16, 8) as u64 || folded(O_SHL, T_I16, folded(O_SHL, T_I16, x, a), b) == folded(
        O_SHL,
        T_I16,
        x,
        a + b,
    )
    ensures a + b >= type_bits(T_I16, 8) as u64 || folded(O_LSHR, T_I16, folded(O_LSHR, T_I16, x, a), b) == folded(
        O_LSHR,
        T_I16,
        x,
        a + b,
    )
    ensures a + b >= type_bits(T_I16, 8) as u64 || folded(O_ASHR, T_I16, folded(O_ASHR, T_I16, x, a), b) == folded(
        O_ASHR,
        T_I16,
        x,
        a + b,
    )
    ensures a + b < type_bits(T_I16, 8) as u64 || folded(O_SHL, T_I16, folded(O_SHL, T_I16, x, a), b) == 0 && folded(
        O_LSHR,
        T_I16,
        folded(O_LSHR, T_I16, x, a),
        b,
    ) == 0
    ensures a + b < type_bits(T_I16, 8) as u64 || folded(O_ASHR, T_I16, folded(O_ASHR, T_I16, x, a), b) == folded(
        O_ASHR,
        T_I16,
        x,
        type_bits(T_I16, 8) as u64 - 1,
    )
{}

lemma sar_sar(s: i64, a: u64, b: u64)
    requires a < 64 && b < 64 && a + b < 64
    ensures s >> a as i64 >> b as i64 == s >> (a + b) as i64
{}

lemma shl_shl_32(x: u64, a: u64, b: u64)
    requires fits_type(T_I32, x) && a < 32 && b < 32
    ensures a + b >= 32 || folded(O_SHL, T_I32, folded(O_SHL, T_I32, x, a), b) == folded(O_SHL, T_I32, x, a + b)
    ensures a + b < 32 || folded(O_SHL, T_I32, folded(O_SHL, T_I32, x, a), b) == 0
{
    assert folded(O_SHL, T_I32, x, a) == (x << a & 0xFFFFFFFF) && folded(O_SHL, T_I32, x << a & 0xFFFFFFFF, b) == ((x << a & 0xFFFFFFFF) << b & 0xFFFFFFFF) by {};
    assert ((x << a & 0xFFFFFFFF) << b & 0xFFFFFFFF) == (x << a << b & 0xFFFFFFFF) by {};
}

lemma lshr_lshr_32(x: u64, a: u64, b: u64)
    requires fits_type(T_I32, x) && a < 32 && b < 32
    ensures a + b >= 32 || folded(O_LSHR, T_I32, folded(O_LSHR, T_I32, x, a), b) == folded(O_LSHR, T_I32, x, a + b)
    ensures a + b < 32 || folded(O_LSHR, T_I32, folded(O_LSHR, T_I32, x, a), b) == 0
{
    assert folded(O_LSHR, T_I32, x, a) == x >> a && folded(O_LSHR, T_I32, x >> a, b) == x >> a >> b by {};
}

lemma ashr_ashr_32(x: u64, a: u64, b: u64)
    requires fits_type(T_I32, x) && a < 32 && b < 32
    ensures a + b >= 32 || folded(O_ASHR, T_I32, folded(O_ASHR, T_I32, x, a), b) == folded(O_ASHR, T_I32, x, a + b)
    ensures a + b < 32 || folded(O_ASHR, T_I32, folded(O_ASHR, T_I32, x, a), b) == folded(O_ASHR, T_I32, x, 32 - 1)
{
    let s = sign_extend(x, 32);
    assert folded(O_ASHR, T_I32, x, a) == trunc_bits((s >> a as i64) as u64, 32) by {};
    assert sign_extend(trunc_bits((s >> a as i64) as u64, 32), 32) == s >> a as i64 by {};

    assert folded(O_ASHR, T_I32, trunc_bits((s >> a as i64) as u64, 32), b) == trunc_bits(
        (s >> a as i64 >> b as i64) as u64,
        32,
    ) by {};
    if a + b < 32 {
        sar_sar(s, a, b);
        assert folded(O_ASHR, T_I32, x, a + b) == trunc_bits((s >> (a + b) as i64) as u64, 32) by {};
    }
}

lemma shl_shl_64(x: u64, a: u64, b: u64)
    requires fits_type(T_I64, x) && a < 64 && b < 64
    ensures a + b >= 64 || folded(O_SHL, T_I64, folded(O_SHL, T_I64, x, a), b) == folded(O_SHL, T_I64, x, a + b)
    ensures a + b < 64 || folded(O_SHL, T_I64, folded(O_SHL, T_I64, x, a), b) == 0
{
    assert folded(O_SHL, T_I64, x, a) == (x << a & 0xFFFFFFFFFFFFFFFF) && folded(
        O_SHL,
        T_I64,
        x << a & 0xFFFFFFFFFFFFFFFF,
        b,
    ) == ((x << a & 0xFFFFFFFFFFFFFFFF) << b & 0xFFFFFFFFFFFFFFFF) by {};
    assert ((x << a & 0xFFFFFFFFFFFFFFFF) << b & 0xFFFFFFFFFFFFFFFF) == (x << a << b & 0xFFFFFFFFFFFFFFFF) by {};
}

lemma lshr_lshr_64(x: u64, a: u64, b: u64)
    requires fits_type(T_I64, x) && a < 64 && b < 64
    ensures a + b >= 64 || folded(O_LSHR, T_I64, folded(O_LSHR, T_I64, x, a), b) == folded(O_LSHR, T_I64, x, a + b)
    ensures a + b < 64 || folded(O_LSHR, T_I64, folded(O_LSHR, T_I64, x, a), b) == 0
{
    assert folded(O_LSHR, T_I64, x, a) == x >> a && folded(O_LSHR, T_I64, x >> a, b) == x >> a >> b by {};
}

lemma ashr_ashr_64(x: u64, a: u64, b: u64)
    requires fits_type(T_I64, x) && a < 64 && b < 64
    ensures a + b >= 64 || folded(O_ASHR, T_I64, folded(O_ASHR, T_I64, x, a), b) == folded(O_ASHR, T_I64, x, a + b)
    ensures a + b < 64 || folded(O_ASHR, T_I64, folded(O_ASHR, T_I64, x, a), b) == folded(O_ASHR, T_I64, x, 64 - 1)
{
    let s = sign_extend(x, 64);
    assert folded(O_ASHR, T_I64, x, a) == trunc_bits((s >> a as i64) as u64, 64) by {};
    assert sign_extend(trunc_bits((s >> a as i64) as u64, 64), 64) == s >> a as i64 by {};

    assert folded(O_ASHR, T_I64, trunc_bits((s >> a as i64) as u64, 64), b) == trunc_bits(
        (s >> a as i64 >> b as i64) as u64,
        64,
    ) by {};
}

spec fn umin(ty: u8, a: u64, b: u64) u64 {
    return ast::pick(le::icmp(C_ULT, ty, 8, a, b), a, b);
}

spec fn umax(ty: u8, a: u64, b: u64) u64 {
    return ast::pick(le::icmp(C_ULT, ty, 8, a, b), b, a);
}

spec fn smin(ty: u8, a: u64, b: u64) u64 {
    return ast::pick(le::icmp(C_SLT, ty, 8, a, b), a, b);
}

spec fn smax(ty: u8, a: u64, b: u64) u64 {
    return ast::pick(le::icmp(C_SLT, ty, 8, a, b), b, a);
}

lemma merge_bounds_8(x: u64, a: u64, b: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, a) && fits_type(T_I8, b)
    ensures (le::icmp(C_ULT, T_I8, 8, x, a) && le::icmp(C_ULT, T_I8, 8, x, b)) == le::icmp(
        C_ULT,
        T_I8,
        8,
        x,
        umin(T_I8, a, b),
    )
    ensures (le::icmp(C_UGE, T_I8, 8, x, a) || le::icmp(C_UGE, T_I8, 8, x, b)) == le::icmp(
        C_UGE,
        T_I8,
        8,
        x,
        umin(T_I8, a, b),
    )
    ensures (le::icmp(C_UGT, T_I8, 8, x, a) && le::icmp(C_UGT, T_I8, 8, x, b)) == le::icmp(
        C_UGT,
        T_I8,
        8,
        x,
        umax(T_I8, a, b),
    )
    ensures (le::icmp(C_ULE, T_I8, 8, x, a) || le::icmp(C_ULE, T_I8, 8, x, b)) == le::icmp(
        C_ULE,
        T_I8,
        8,
        x,
        umax(T_I8, a, b),
    )
    ensures (le::icmp(C_SLT, T_I8, 8, x, a) && le::icmp(C_SLT, T_I8, 8, x, b)) == le::icmp(
        C_SLT,
        T_I8,
        8,
        x,
        smin(T_I8, a, b),
    )
    ensures (le::icmp(C_SGE, T_I8, 8, x, a) || le::icmp(C_SGE, T_I8, 8, x, b)) == le::icmp(
        C_SGE,
        T_I8,
        8,
        x,
        smin(T_I8, a, b),
    )
    ensures (le::icmp(C_SGT, T_I8, 8, x, a) && le::icmp(C_SGT, T_I8, 8, x, b)) == le::icmp(
        C_SGT,
        T_I8,
        8,
        x,
        smax(T_I8, a, b),
    )
    ensures (le::icmp(C_SLE, T_I8, 8, x, a) || le::icmp(C_SLE, T_I8, 8, x, b)) == le::icmp(
        C_SLE,
        T_I8,
        8,
        x,
        smax(T_I8, a, b),
    )
{}

lemma merge_bounds_16(x: u64, a: u64, b: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, a) && fits_type(T_I16, b)
    ensures (le::icmp(C_ULT, T_I16, 8, x, a) && le::icmp(C_ULT, T_I16, 8, x, b)) == le::icmp(
        C_ULT,
        T_I16,
        8,
        x,
        umin(T_I16, a, b),
    )
    ensures (le::icmp(C_UGE, T_I16, 8, x, a) || le::icmp(C_UGE, T_I16, 8, x, b)) == le::icmp(
        C_UGE,
        T_I16,
        8,
        x,
        umin(T_I16, a, b),
    )
    ensures (le::icmp(C_UGT, T_I16, 8, x, a) && le::icmp(C_UGT, T_I16, 8, x, b)) == le::icmp(
        C_UGT,
        T_I16,
        8,
        x,
        umax(T_I16, a, b),
    )
    ensures (le::icmp(C_ULE, T_I16, 8, x, a) || le::icmp(C_ULE, T_I16, 8, x, b)) == le::icmp(
        C_ULE,
        T_I16,
        8,
        x,
        umax(T_I16, a, b),
    )
    ensures (le::icmp(C_SLT, T_I16, 8, x, a) && le::icmp(C_SLT, T_I16, 8, x, b)) == le::icmp(
        C_SLT,
        T_I16,
        8,
        x,
        smin(T_I16, a, b),
    )
    ensures (le::icmp(C_SGE, T_I16, 8, x, a) || le::icmp(C_SGE, T_I16, 8, x, b)) == le::icmp(
        C_SGE,
        T_I16,
        8,
        x,
        smin(T_I16, a, b),
    )
    ensures (le::icmp(C_SGT, T_I16, 8, x, a) && le::icmp(C_SGT, T_I16, 8, x, b)) == le::icmp(
        C_SGT,
        T_I16,
        8,
        x,
        smax(T_I16, a, b),
    )
    ensures (le::icmp(C_SLE, T_I16, 8, x, a) || le::icmp(C_SLE, T_I16, 8, x, b)) == le::icmp(
        C_SLE,
        T_I16,
        8,
        x,
        smax(T_I16, a, b),
    )
{}

lemma merge_bounds_32(x: u64, a: u64, b: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, a) && fits_type(T_I32, b)
    ensures (le::icmp(C_ULT, T_I32, 8, x, a) && le::icmp(C_ULT, T_I32, 8, x, b)) == le::icmp(
        C_ULT,
        T_I32,
        8,
        x,
        umin(T_I32, a, b),
    )
    ensures (le::icmp(C_UGE, T_I32, 8, x, a) || le::icmp(C_UGE, T_I32, 8, x, b)) == le::icmp(
        C_UGE,
        T_I32,
        8,
        x,
        umin(T_I32, a, b),
    )
    ensures (le::icmp(C_UGT, T_I32, 8, x, a) && le::icmp(C_UGT, T_I32, 8, x, b)) == le::icmp(
        C_UGT,
        T_I32,
        8,
        x,
        umax(T_I32, a, b),
    )
    ensures (le::icmp(C_ULE, T_I32, 8, x, a) || le::icmp(C_ULE, T_I32, 8, x, b)) == le::icmp(
        C_ULE,
        T_I32,
        8,
        x,
        umax(T_I32, a, b),
    )
    ensures (le::icmp(C_SLT, T_I32, 8, x, a) && le::icmp(C_SLT, T_I32, 8, x, b)) == le::icmp(
        C_SLT,
        T_I32,
        8,
        x,
        smin(T_I32, a, b),
    )
    ensures (le::icmp(C_SGE, T_I32, 8, x, a) || le::icmp(C_SGE, T_I32, 8, x, b)) == le::icmp(
        C_SGE,
        T_I32,
        8,
        x,
        smin(T_I32, a, b),
    )
    ensures (le::icmp(C_SGT, T_I32, 8, x, a) && le::icmp(C_SGT, T_I32, 8, x, b)) == le::icmp(
        C_SGT,
        T_I32,
        8,
        x,
        smax(T_I32, a, b),
    )
    ensures (le::icmp(C_SLE, T_I32, 8, x, a) || le::icmp(C_SLE, T_I32, 8, x, b)) == le::icmp(
        C_SLE,
        T_I32,
        8,
        x,
        smax(T_I32, a, b),
    )
{}

lemma merge_bounds_64(x: u64, a: u64, b: u64)
    requires fits_type(T_I64, x) && fits_type(T_I64, a) && fits_type(T_I64, b)
    ensures (le::icmp(C_ULT, T_I64, 8, x, a) && le::icmp(C_ULT, T_I64, 8, x, b)) == le::icmp(
        C_ULT,
        T_I64,
        8,
        x,
        umin(T_I64, a, b),
    )
    ensures (le::icmp(C_UGE, T_I64, 8, x, a) || le::icmp(C_UGE, T_I64, 8, x, b)) == le::icmp(
        C_UGE,
        T_I64,
        8,
        x,
        umin(T_I64, a, b),
    )
    ensures (le::icmp(C_UGT, T_I64, 8, x, a) && le::icmp(C_UGT, T_I64, 8, x, b)) == le::icmp(
        C_UGT,
        T_I64,
        8,
        x,
        umax(T_I64, a, b),
    )
    ensures (le::icmp(C_ULE, T_I64, 8, x, a) || le::icmp(C_ULE, T_I64, 8, x, b)) == le::icmp(
        C_ULE,
        T_I64,
        8,
        x,
        umax(T_I64, a, b),
    )
    ensures (le::icmp(C_SLT, T_I64, 8, x, a) && le::icmp(C_SLT, T_I64, 8, x, b)) == le::icmp(
        C_SLT,
        T_I64,
        8,
        x,
        smin(T_I64, a, b),
    )
    ensures (le::icmp(C_SGE, T_I64, 8, x, a) || le::icmp(C_SGE, T_I64, 8, x, b)) == le::icmp(
        C_SGE,
        T_I64,
        8,
        x,
        smin(T_I64, a, b),
    )
    ensures (le::icmp(C_SGT, T_I64, 8, x, a) && le::icmp(C_SGT, T_I64, 8, x, b)) == le::icmp(
        C_SGT,
        T_I64,
        8,
        x,
        smax(T_I64, a, b),
    )
    ensures (le::icmp(C_SLE, T_I64, 8, x, a) || le::icmp(C_SLE, T_I64, 8, x, b)) == le::icmp(
        C_SLE,
        T_I64,
        8,
        x,
        smax(T_I64, a, b),
    )
{}

lemma range_holds_8(x: u64, lo: u64, hi: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, lo) && fits_type(T_I8, hi)
    ensures !le::icmp(C_ULE, T_I8, 8, lo, hi) || (le::icmp(C_ULE, T_I8, 8, lo, x) && le::icmp(C_ULE, T_I8, 8, x, hi)) == le::icmp(
        C_ULE,
        T_I8,
        8,
        folded(O_SUB, T_I8, x, lo),
        folded(O_SUB, T_I8, hi, lo),
    )
    ensures !le::icmp(C_SLE, T_I8, 8, lo, hi) || (le::icmp(C_SLE, T_I8, 8, lo, x) && le::icmp(C_SLE, T_I8, 8, x, hi)) == le::icmp(
        C_ULE,
        T_I8,
        8,
        folded(O_SUB, T_I8, x, lo),
        folded(O_SUB, T_I8, hi, lo),
    )
{}

lemma range_holds_16(x: u64, lo: u64, hi: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, lo) && fits_type(T_I16, hi)
    ensures !le::icmp(C_ULE, T_I16, 8, lo, hi) || (le::icmp(C_ULE, T_I16, 8, lo, x) && le::icmp(C_ULE, T_I16, 8, x, hi)) == le::icmp(
        C_ULE,
        T_I16,
        8,
        folded(O_SUB, T_I16, x, lo),
        folded(O_SUB, T_I16, hi, lo),
    )
    ensures !le::icmp(C_SLE, T_I16, 8, lo, hi) || (le::icmp(C_SLE, T_I16, 8, lo, x) && le::icmp(C_SLE, T_I16, 8, x, hi)) == le::icmp(
        C_ULE,
        T_I16,
        8,
        folded(O_SUB, T_I16, x, lo),
        folded(O_SUB, T_I16, hi, lo),
    )
{}

lemma range_holds_32(x: u64, lo: u64, hi: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, lo) && fits_type(T_I32, hi)
    ensures !le::icmp(C_ULE, T_I32, 8, lo, hi) || (le::icmp(C_ULE, T_I32, 8, lo, x) && le::icmp(C_ULE, T_I32, 8, x, hi)) == le::icmp(
        C_ULE,
        T_I32,
        8,
        folded(O_SUB, T_I32, x, lo),
        folded(O_SUB, T_I32, hi, lo),
    )
    ensures !le::icmp(C_SLE, T_I32, 8, lo, hi) || (le::icmp(C_SLE, T_I32, 8, lo, x) && le::icmp(C_SLE, T_I32, 8, x, hi)) == le::icmp(
        C_ULE,
        T_I32,
        8,
        folded(O_SUB, T_I32, x, lo),
        folded(O_SUB, T_I32, hi, lo),
    )
{}

lemma range_holds_64(x: u64, lo: u64, hi: u64)
    requires fits_type(T_I64, x) && fits_type(T_I64, lo) && fits_type(T_I64, hi)
    ensures !le::icmp(C_ULE, T_I64, 8, lo, hi) || (le::icmp(C_ULE, T_I64, 8, lo, x) && le::icmp(C_ULE, T_I64, 8, x, hi)) == le::icmp(
        C_ULE,
        T_I64,
        8,
        folded(O_SUB, T_I64, x, lo),
        folded(O_SUB, T_I64, hi, lo),
    )
    ensures !le::icmp(C_SLE, T_I64, 8, lo, hi) || (le::icmp(C_SLE, T_I64, 8, lo, x) && le::icmp(C_SLE, T_I64, 8, x, hi)) == le::icmp(
        C_ULE,
        T_I64,
        8,
        folded(O_SUB, T_I64, x, lo),
        folded(O_SUB, T_I64, hi, lo),
    )
{}

lemma bit_or(m: u64, j: u64, i: u64)
    requires i < 64 && j < 64
    ensures ((m | 1u64 << j) >> i & 1) == if i == j {
        1u64
    } else {
        m >> i & 1
    }
    decreases i
{
    if i == 0 {
        assert (1u64 << j & 1) == if j == 0 {
            1u64
        } else {
            0
        } by {};
    } else {
        assert (m | 1u64 << j) >> i == (m | 1u64 << j) >> 1 >> i - 1 by {};
        assert m >> i == m >> 1 >> i - 1 by {};
        if j == 0 {
            assert (m | 1) >> 1 == m >> 1 by {};
        } else {
            assert (m | 1u64 << j) >> 1 == (m >> 1 | 1u64 << j - 1) by {};
            bit_or(m >> 1, j - 1, i - 1);
        }
    }
}

lemma bit_set_step_8(x: u64, lo: u64, span: u64, mask: u64, c: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, lo) && fits_type(T_I8, c) && span < 64 && folded(O_SUB, T_I8, c, lo) <= span
    ensures (x == c || folded(O_SUB, T_I8, x, lo) <= span && (mask >> folded(O_SUB, T_I8, x, lo) & 1) == 1) == (folded(
        O_SUB,
        T_I8,
        x,
        lo,
    ) <= span && ((mask | 1u64 << folded(O_SUB, T_I8, c, lo)) >> folded(O_SUB, T_I8, x, lo) & 1) == 1)
{}

lemma bit_set_step_16(x: u64, lo: u64, span: u64, mask: u64, c: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, lo) && fits_type(T_I16, c) && span < 64 && folded(
        O_SUB,
        T_I16,
        c,
        lo,
    ) <= span
    ensures (x == c || folded(O_SUB, T_I16, x, lo) <= span && (mask >> folded(O_SUB, T_I16, x, lo) & 1) == 1) == (folded(
        O_SUB,
        T_I16,
        x,
        lo,
    ) <= span && ((mask | 1u64 << folded(O_SUB, T_I16, c, lo)) >> folded(O_SUB, T_I16, x, lo) & 1) == 1)
{}

lemma bit_set_step_32(x: u64, lo: u64, span: u64, mask: u64, c: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, lo) && fits_type(T_I32, c) && span < 64 && folded(
        O_SUB,
        T_I32,
        c,
        lo,
    ) <= span
    ensures (x == c || folded(O_SUB, T_I32, x, lo) <= span && (mask >> folded(O_SUB, T_I32, x, lo) & 1) == 1) == (folded(
        O_SUB,
        T_I32,
        x,
        lo,
    ) <= span && ((mask | 1u64 << folded(O_SUB, T_I32, c, lo)) >> folded(O_SUB, T_I32, x, lo) & 1) == 1)
{}

lemma bit_set_step_64(x: u64, lo: u64, span: u64, mask: u64, c: u64)
    requires fits_type(T_I64, x) && fits_type(T_I64, lo) && fits_type(T_I64, c) && span < 64 && folded(
        O_SUB,
        T_I64,
        c,
        lo,
    ) <= span
    ensures (x == c || folded(O_SUB, T_I64, x, lo) <= span && (mask >> folded(O_SUB, T_I64, x, lo) & 1) == 1) == (folded(
        O_SUB,
        T_I64,
        x,
        lo,
    ) <= span && ((mask | 1u64 << folded(O_SUB, T_I64, c, lo)) >> folded(O_SUB, T_I64, x, lo) & 1) == 1)
{
    let i = folded(O_SUB, T_I64, x, lo);
    let j = folded(O_SUB, T_I64, c, lo);
    assert x == c == (i == j) by {};
    if i <= span {
        bit_or(mask, j, i);
    }
}

lemma one_bit(x: u64)
    ensures (x != 0 && (x & x - 1) == 0) == (x.count_ones() == 1)
{}

lemma pow2_holds_8(x: u64)
    requires fits_type(T_I8, x)
    ensures (x != 0 && folded(O_AND, T_I8, x, folded(O_SUB, T_I8, x, 1)) == 0) == (x.count_ones() == 1)
    ensures (x != 0 && folded(O_AND, T_I8, x, folded(O_SUB, T_I8, x, 1)) == 0) == le::icmp(
        C_UGT,
        T_I8,
        8,
        folded(O_XOR, T_I8, x, folded(O_SUB, T_I8, x, 1)),
        folded(O_SUB, T_I8, x, 1),
    )
{
    one_bit(x);
}

lemma pow2_holds_16(x: u64)
    requires fits_type(T_I16, x)
    ensures (x != 0 && folded(O_AND, T_I16, x, folded(O_SUB, T_I16, x, 1)) == 0) == (x.count_ones() == 1)
    ensures (x != 0 && folded(O_AND, T_I16, x, folded(O_SUB, T_I16, x, 1)) == 0) == le::icmp(
        C_UGT,
        T_I16,
        8,
        folded(O_XOR, T_I16, x, folded(O_SUB, T_I16, x, 1)),
        folded(O_SUB, T_I16, x, 1),
    )
{
    one_bit(x);
}

lemma pow2_holds_32(x: u64)
    requires fits_type(T_I32, x)
    ensures (x != 0 && folded(O_AND, T_I32, x, folded(O_SUB, T_I32, x, 1)) == 0) == (x.count_ones() == 1)
    ensures (x != 0 && folded(O_AND, T_I32, x, folded(O_SUB, T_I32, x, 1)) == 0) == le::icmp(
        C_UGT,
        T_I32,
        8,
        folded(O_XOR, T_I32, x, folded(O_SUB, T_I32, x, 1)),
        folded(O_SUB, T_I32, x, 1),
    )
{
    one_bit(x);
}

lemma pow2_holds_64(x: u64)
    requires fits_type(T_I64, x)
    ensures (x != 0 && folded(O_AND, T_I64, x, folded(O_SUB, T_I64, x, 1)) == 0) == (x.count_ones() == 1)
    ensures (x != 0 && folded(O_AND, T_I64, x, folded(O_SUB, T_I64, x, 1)) == 0) == le::icmp(
        C_UGT,
        T_I64,
        8,
        folded(O_XOR, T_I64, x, folded(O_SUB, T_I64, x, 1)),
        folded(O_SUB, T_I64, x, 1),
    )
{
    one_bit(x);
}

lemma at_most_holds_8(x: u64, d: u64, m: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, d) && fits_type(T_I8, m) && d != 0
    ensures le::icmp(C_ULE, T_I8, 8, folded(O_LSHR, T_I8, x, 1), x) && le::icmp(
        C_ULE,
        T_I8,
        8,
        folded(O_UDIV, T_I8, x, d),
        x,
    )
    ensures le::icmp(C_ULE, T_I8, 8, folded(O_AND, T_I8, x, m), x) && le::icmp(
        C_ULE,
        T_I8,
        8,
        folded(O_UREM, T_I8, x, d),
        x,
    )
{}

lemma at_most_holds_16(x: u64, d: u64, m: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, d) && fits_type(T_I16, m) && d != 0
    ensures le::icmp(C_ULE, T_I16, 8, folded(O_LSHR, T_I16, x, 1), x) && le::icmp(
        C_ULE,
        T_I16,
        8,
        folded(O_UDIV, T_I16, x, d),
        x,
    )
    ensures le::icmp(C_ULE, T_I16, 8, folded(O_AND, T_I16, x, m), x) && le::icmp(
        C_ULE,
        T_I16,
        8,
        folded(O_UREM, T_I16, x, d),
        x,
    )
{}

lemma at_most_holds_32(x: u64, d: u64, m: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, d) && fits_type(T_I32, m) && d != 0
    ensures le::icmp(C_ULE, T_I32, 8, folded(O_LSHR, T_I32, x, 1), x) && le::icmp(
        C_ULE,
        T_I32,
        8,
        folded(O_UDIV, T_I32, x, d),
        x,
    )
    ensures le::icmp(C_ULE, T_I32, 8, folded(O_AND, T_I32, x, m), x) && le::icmp(
        C_ULE,
        T_I32,
        8,
        folded(O_UREM, T_I32, x, d),
        x,
    )
{}

lemma at_most_holds_64(x: u64, d: u64, m: u64)
    requires fits_type(T_I64, x) && fits_type(T_I64, d) && fits_type(T_I64, m) && d != 0
    ensures le::icmp(C_ULE, T_I64, 8, folded(O_LSHR, T_I64, x, 1), x) && le::icmp(
        C_ULE,
        T_I64,
        8,
        folded(O_UDIV, T_I64, x, d),
        x,
    )
    ensures le::icmp(C_ULE, T_I64, 8, folded(O_AND, T_I64, x, m), x) && le::icmp(
        C_ULE,
        T_I64,
        8,
        folded(O_UREM, T_I64, x, d),
        x,
    )
{}

lemma signed_as_unsigned_8(x: u64, y: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, y)
    ensures !(le::icmp(C_SGE, T_I8, 8, x, 0) && le::icmp(C_SLT, T_I8, 8, x, y)) || le::icmp(C_ULT, T_I8, 8, x, y)
    ensures !(le::icmp(C_SGE, T_I8, 8, y, 0) && le::icmp(C_SGE, T_I8, 8, x, y)) || le::icmp(C_UGE, T_I8, 8, x, y)
{}

lemma signed_as_unsigned_16(x: u64, y: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, y)
    ensures !(le::icmp(C_SGE, T_I16, 8, x, 0) && le::icmp(C_SLT, T_I16, 8, x, y)) || le::icmp(C_ULT, T_I16, 8, x, y)
    ensures !(le::icmp(C_SGE, T_I16, 8, y, 0) && le::icmp(C_SGE, T_I16, 8, x, y)) || le::icmp(C_UGE, T_I16, 8, x, y)
{}

lemma signed_as_unsigned_32(x: u64, y: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, y)
    ensures !(le::icmp(C_SGE, T_I32, 8, x, 0) && le::icmp(C_SLT, T_I32, 8, x, y)) || le::icmp(C_ULT, T_I32, 8, x, y)
    ensures !(le::icmp(C_SGE, T_I32, 8, y, 0) && le::icmp(C_SGE, T_I32, 8, x, y)) || le::icmp(C_UGE, T_I32, 8, x, y)
{}

lemma signed_as_unsigned_64(x: u64, y: u64)
    requires fits_type(T_I64, x) && fits_type(T_I64, y)
    ensures !(le::icmp(C_SGE, T_I64, 8, x, 0) && le::icmp(C_SLT, T_I64, 8, x, y)) || le::icmp(C_ULT, T_I64, 8, x, y)
    ensures !(le::icmp(C_SGE, T_I64, 8, y, 0) && le::icmp(C_SGE, T_I64, 8, x, y)) || le::icmp(C_UGE, T_I64, 8, x, y)
{}

lemma select_minmax_8(x: u64, y: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, y)
    ensures if le::icmp(C_SGT, T_I8, 8, x, y) {
        x
    } else {
        y
    } == smax(T_I8, x, y) && if le::icmp(C_SLT, T_I8, 8, x, y) {
        x
    } else {
        y
    } == smin(T_I8, x, y)
    ensures if le::icmp(C_UGT, T_I8, 8, x, y) {
        x
    } else {
        y
    } == umax(T_I8, x, y) && if le::icmp(C_ULT, T_I8, 8, x, y) {
        x
    } else {
        y
    } == umin(T_I8, x, y)
    ensures if le::icmp(C_UGT, T_I8, 8, x, y) {
        folded(O_SUB, T_I8, x, y)
    } else {
        folded(O_SUB, T_I8, y, x)
    } == folded(O_SUB, T_I8, umax(T_I8, x, y), umin(T_I8, x, y))
    ensures if x != y {
        x
    } else {
        y
    } == x
{}

lemma select_minmax_16(x: u64, y: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, y)
    ensures if le::icmp(C_SGT, T_I16, 8, x, y) {
        x
    } else {
        y
    } == smax(T_I16, x, y) && if le::icmp(C_SLT, T_I16, 8, x, y) {
        x
    } else {
        y
    } == smin(T_I16, x, y)
    ensures if le::icmp(C_UGT, T_I16, 8, x, y) {
        x
    } else {
        y
    } == umax(T_I16, x, y) && if le::icmp(C_ULT, T_I16, 8, x, y) {
        x
    } else {
        y
    } == umin(T_I16, x, y)
    ensures if le::icmp(C_UGT, T_I16, 8, x, y) {
        folded(O_SUB, T_I16, x, y)
    } else {
        folded(O_SUB, T_I16, y, x)
    } == folded(O_SUB, T_I16, umax(T_I16, x, y), umin(T_I16, x, y))
    ensures if x != y {
        x
    } else {
        y
    } == x
{}

lemma select_minmax_32(x: u64, y: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, y)
    ensures if le::icmp(C_SGT, T_I32, 8, x, y) {
        x
    } else {
        y
    } == smax(T_I32, x, y) && if le::icmp(C_SLT, T_I32, 8, x, y) {
        x
    } else {
        y
    } == smin(T_I32, x, y)
    ensures if le::icmp(C_UGT, T_I32, 8, x, y) {
        x
    } else {
        y
    } == umax(T_I32, x, y) && if le::icmp(C_ULT, T_I32, 8, x, y) {
        x
    } else {
        y
    } == umin(T_I32, x, y)
    ensures if le::icmp(C_UGT, T_I32, 8, x, y) {
        folded(O_SUB, T_I32, x, y)
    } else {
        folded(O_SUB, T_I32, y, x)
    } == folded(O_SUB, T_I32, umax(T_I32, x, y), umin(T_I32, x, y))
    ensures if x != y {
        x
    } else {
        y
    } == x
{}

lemma select_minmax_64(x: u64, y: u64)
    requires fits_type(T_I64, x) && fits_type(T_I64, y)
    ensures if le::icmp(C_SGT, T_I64, 8, x, y) {
        x
    } else {
        y
    } == smax(T_I64, x, y) && if le::icmp(C_SLT, T_I64, 8, x, y) {
        x
    } else {
        y
    } == smin(T_I64, x, y)
    ensures if le::icmp(C_UGT, T_I64, 8, x, y) {
        x
    } else {
        y
    } == umax(T_I64, x, y) && if le::icmp(C_ULT, T_I64, 8, x, y) {
        x
    } else {
        y
    } == umin(T_I64, x, y)
    ensures if le::icmp(C_UGT, T_I64, 8, x, y) {
        folded(O_SUB, T_I64, x, y)
    } else {
        folded(O_SUB, T_I64, y, x)
    } == folded(O_SUB, T_I64, umax(T_I64, x, y), umin(T_I64, x, y))
    ensures if x != y {
        x
    } else {
        y
    } == x
{}

lemma order_facts_8(x: u64, w: u64, a: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, w) && fits_type(T_I8, a)
    ensures le::icmp(C_ULT, T_I8, 8, x, 1) == (x == 0)
    ensures x == ones(T_I8) || !le::icmp(C_ULT, T_I8, 8, x, folded(O_LSHR, T_I8, folded(O_ADD, T_I8, x, 1), 1))
    ensures !le::icmp(C_ULE, T_I8, 8, w, x) || !le::icmp(C_ULT, T_I8, 8, x, folded(O_SUB, T_I8, x, w))
    ensures !le::icmp(C_ULT, T_I8, 8, a, x) || !le::icmp(C_ULT, T_I8, 8, x, folded(O_ADD, T_I8, a, 1))
{}

lemma order_facts_16(x: u64, w: u64, a: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, w) && fits_type(T_I16, a)
    ensures le::icmp(C_ULT, T_I16, 8, x, 1) == (x == 0)
    ensures x == ones(T_I16) || !le::icmp(C_ULT, T_I16, 8, x, folded(O_LSHR, T_I16, folded(O_ADD, T_I16, x, 1), 1))
    ensures !le::icmp(C_ULE, T_I16, 8, w, x) || !le::icmp(C_ULT, T_I16, 8, x, folded(O_SUB, T_I16, x, w))
    ensures !le::icmp(C_ULT, T_I16, 8, a, x) || !le::icmp(C_ULT, T_I16, 8, x, folded(O_ADD, T_I16, a, 1))
{}

lemma order_facts_32(x: u64, w: u64, a: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, w) && fits_type(T_I32, a)
    ensures le::icmp(C_ULT, T_I32, 8, x, 1) == (x == 0)
    ensures x == ones(T_I32) || !le::icmp(C_ULT, T_I32, 8, x, folded(O_LSHR, T_I32, folded(O_ADD, T_I32, x, 1), 1))
    ensures !le::icmp(C_ULE, T_I32, 8, w, x) || !le::icmp(C_ULT, T_I32, 8, x, folded(O_SUB, T_I32, x, w))
    ensures !le::icmp(C_ULT, T_I32, 8, a, x) || !le::icmp(C_ULT, T_I32, 8, x, folded(O_ADD, T_I32, a, 1))
{}

lemma order_facts_64(x: u64, w: u64, a: u64)
    requires fits_type(T_I64, x) && fits_type(T_I64, w) && fits_type(T_I64, a)
    ensures le::icmp(C_ULT, T_I64, 8, x, 1) == (x == 0)
    ensures x == ones(T_I64) || !le::icmp(C_ULT, T_I64, 8, x, folded(O_LSHR, T_I64, folded(O_ADD, T_I64, x, 1), 1))
    ensures !le::icmp(C_ULE, T_I64, 8, w, x) || !le::icmp(C_ULT, T_I64, 8, x, folded(O_SUB, T_I64, x, w))
    ensures !le::icmp(C_ULT, T_I64, 8, a, x) || !le::icmp(C_ULT, T_I64, 8, x, folded(O_ADD, T_I64, a, 1))
{}

lemma checked_sub_self_safe(ty: u8, x: u64)
    requires fits_type(ty, x)
    ensures folded(O_SUB, ty, x, x) == 0
    ensures !le::overflows(O_SUBO, ty, 8, false, x, x)
    ensures !le::overflows(O_SUBO, ty, 8, true, x, x)
{
    if ty == T_I8 || ty == T_I16 || ty == T_I32 {} else {}
}

lemma checked_subu_safe(ty: u8, x: u64, y: u64, lx: u64, hy: u64)
    requires fits_type(ty, x) && fits_type(ty, y) && x >= lx && y <= hy && lx >= hy
    ensures !le::overflows(O_SUBO, ty, 8, false, x, y)
{
    if ty == T_I8 || ty == T_I16 || ty == T_I32 {} else {}
}

lemma mul_interval_bounds(a: int, b: int, al: int, ah: int, bl: int, bh: int)
    requires al <= a && a <= ah && bl <= b && b <= bh
    ensures a * b >= al * bl || a * b >= al * bh || a * b >= ah * bl || a * b >= ah * bh
    ensures a * b <= al * bl || a * b <= al * bh || a * b <= ah * bl || a * b <= ah * bh
{
    if a >= 0 {
        assert a * bl <= a * b && a * b <= a * bh by {};
        if bl >= 0 {
            assert al * bl <= a * bl by {};
        } else {
            assert ah * bl <= a * bl by {};
        }
        if bh >= 0 {
            assert a * bh <= ah * bh by {};
        } else {
            assert a * bh <= al * bh by {};
        }
    } else {
        assert a * bh <= a * b && a * b <= a * bl by {};
        if bh >= 0 {
            assert al * bh <= a * bh by {};
        } else {
            assert ah * bh <= a * bh by {};
        }
        if bl >= 0 {
            assert a * bl <= ah * bl by {};
        } else {
            assert a * bl <= al * bl by {};
        }
    }
}

lemma checked_signed_interval_safe(a: int, b: int, al: int, ah: int, bl: int, bh: int, tmin: int, tmax: int)
    requires al <= a && a <= ah && bl <= b && b <= bh
    ensures !(al + bl >= tmin && ah + bh <= tmax) || tmin <= a + b && a + b <= tmax
    ensures !(al - bh >= tmin && ah - bl <= tmax) || tmin <= a - b && a - b <= tmax
    ensures !(al * bl >= tmin && al * bh >= tmin && ah * bl >= tmin && ah * bh >= tmin && al * bl <= tmax && al * bh <= tmax && ah * bl <= tmax && ah * bh <= tmax) || tmin <= a * b && a * b <= tmax
{
    mul_interval_bounds(a, b, al, ah, bl, bh);
}

lemma srange_extra_holds(x: i64, al: i64, ah: i64, c: i64, s: u64)
    requires al <= x && x <= ah
    ensures !(al > i64::MIN) || -ah <= -x && -x <= -al
    ensures c < 0 || (x & c) >= 0 && (x & c) <= c
    ensures s < 1 || s >= 64 || (x as u64 >> s) as i64 >= 0 && (x as u64 >> s) as i64 <= (u64::MAX >> s) as i64
    ensures s >= 64 || al >> s as i64 <= x >> s as i64 && x >> s as i64 <= ah >> s as i64
    ensures c <= 0 || al / c <= x / c && x / c <= ah / c
    ensures c <= 0 || -(c - 1) <= x % c && x % c <= c - 1
    ensures c <= 0 || al < 0 || 0 <= x % c && x % c <= c - 1
{}

lemma sdiv_nonneg_as_udiv_8(x: u64, y: u64)
    requires fits_type(T_I8, x) && fits_type(T_I8, y) && y != 0 && x <= 0x7F && y <= 0x7F
    ensures folded(O_SDIV, T_I8, x, y) == folded(O_UDIV, T_I8, x, y)
    ensures folded(O_SREM, T_I8, x, y) == folded(O_UREM, T_I8, x, y)
{
    assert sign_extend(x, 8) == x as i64 && sign_extend(y, 8) == y as i64 by {};
    assert (x as i64 / y as i64) as u64 == x / y && (x as i64 % y as i64) as u64 == x % y by {};
}

lemma sdiv_nonneg_as_udiv_16(x: u64, y: u64)
    requires fits_type(T_I16, x) && fits_type(T_I16, y) && y != 0 && x <= 0x7FFF && y <= 0x7FFF
    ensures folded(O_SDIV, T_I16, x, y) == folded(O_UDIV, T_I16, x, y)
    ensures folded(O_SREM, T_I16, x, y) == folded(O_UREM, T_I16, x, y)
{
    assert sign_extend(x, 16) == x as i64 && sign_extend(y, 16) == y as i64 by {};
    assert (x as i64 / y as i64) as u64 == x / y && (x as i64 % y as i64) as u64 == x % y by {};
}

lemma sdiv_nonneg_as_udiv_32(x: u64, y: u64)
    requires fits_type(T_I32, x) && fits_type(T_I32, y) && y != 0 && x <= 0x7FFFFFFF && y <= 0x7FFFFFFF
    ensures folded(O_SDIV, T_I32, x, y) == folded(O_UDIV, T_I32, x, y)
    ensures folded(O_SREM, T_I32, x, y) == folded(O_UREM, T_I32, x, y)
{
    assert sign_extend(x, 32) == x as i64 && sign_extend(y, 32) == y as i64 by {};
    assert (x as i64 / y as i64) as u64 == x / y && (x as i64 % y as i64) as u64 == x % y by {};
}

lemma sdiv_nonneg_as_udiv_64(x: u64, y: u64)
    requires y != 0 && x <= 0x7FFFFFFFFFFFFFFF && y <= 0x7FFFFFFFFFFFFFFF
    ensures folded(O_SDIV, T_I64, x, y) == folded(O_UDIV, T_I64, x, y)
    ensures folded(O_SREM, T_I64, x, y) == folded(O_UREM, T_I64, x, y)
{}

lemma sdiv_neg1_safe_8(x: u64)
    requires fits_type(T_I8, x) && x != 0x80
    ensures folded(O_SDIV, T_I8, x, 0xFF) == folded(O_NEG, T_I8, x, 0)
    ensures folded(O_SREM, T_I8, x, 0xFF) == 0
{}

lemma sdiv_neg1_safe_16(x: u64)
    requires fits_type(T_I16, x) && x != 0x8000
    ensures folded(O_SDIV, T_I16, x, 0xFFFF) == folded(O_NEG, T_I16, x, 0)
    ensures folded(O_SREM, T_I16, x, 0xFFFF) == 0
{}

lemma sdiv_neg1_safe_32(x: u64)
    requires fits_type(T_I32, x) && x != 0x80000000
    ensures folded(O_SDIV, T_I32, x, 0xFFFFFFFF) == folded(O_NEG, T_I32, x, 0)
    ensures folded(O_SREM, T_I32, x, 0xFFFFFFFF) == 0
{}

lemma sdiv_neg1_safe_64(x: u64)
    requires fits_type(T_I64, x) && x != 0x8000000000000000
    ensures folded(O_SDIV, T_I64, x, 0xFFFFFFFFFFFFFFFF) == folded(O_NEG, T_I64, x, 0)
    ensures folded(O_SREM, T_I64, x, 0xFFFFFFFFFFFFFFFF) == 0
{}

lemma ashr_sext_nonneg(f: u8, t: u8, x: u64, s: u64)
    requires fits_type(f, x) && f < t && t <= T_I64 && x <= ones(f) >> 1
    ensures s >= type_bits(f, 8) as u64 || folded(O_ASHR, f, x, s) == folded(O_LSHR, f, x, s)
    ensures converted(O_SEXT, f, t, x) == converted(O_ZEXT, f, t, x)
{
    if f == T_I8 || f == T_I16 || f == T_I32 {} else {}
}

lemma rf_cmp_ranges_u(x: u64, y: u64, lx: u64, hx: u64, ly: u64, hy: u64)
    requires lx <= x && x <= hx && ly <= y && y <= hy
    ensures !(hx < ly) || x < y && x <= y && x != y && !(x == y) && !(x > y) && !(x >= y)
    ensures !(lx > hy) || x > y && x >= y && x != y && !(x == y) && !(x < y) && !(x <= y)
    ensures !(hx <= ly) || x <= y && !(x > y)
    ensures !(lx >= hy) || x >= y && !(x < y)
{}

lemma rf_cmp_ranges_s(x: int, y: int, lx: int, hx: int, ly: int, hy: int)
    requires lx <= x && x <= hx && ly <= y && y <= hy
    ensures !(hx < ly) || x < y && x <= y && x != y && !(x == y) && !(x > y) && !(x >= y)
    ensures !(lx > hy) || x > y && x >= y && x != y && !(x == y) && !(x < y) && !(x <= y)
    ensures !(hx <= ly) || x <= y && !(x > y)
    ensures !(lx >= hy) || x >= y && !(x < y)
{}

lemma unary_and_bitwise_laws(ty: u8, x: u64, y: u64)
    requires fits_type(ty, x) && fits_type(ty, y)
    ensures folded(O_NEG, ty, folded(O_NEG, ty, x, 0), 0) == x
    ensures folded(O_NOT, ty, folded(O_NOT, ty, x, 0), 0) == x
    ensures folded(O_NEG, ty, folded(O_SUB, ty, x, y), 0) == folded(O_SUB, ty, y, x)
    ensures folded(O_AND, ty, x, folded(O_NOT, ty, x, 0)) == 0
    ensures folded(O_OR, ty, x, folded(O_NOT, ty, x, 0)) == ones(ty)
    ensures folded(O_XOR, ty, x, folded(O_NOT, ty, x, 0)) == ones(ty)
    ensures folded(O_XOR, ty, folded(O_XOR, ty, x, y), y) == x
    ensures folded(O_OR, ty, folded(O_AND, ty, x, y), x) == x
    ensures folded(O_AND, ty, folded(O_OR, ty, x, y), x) == x
    ensures folded(O_AND, ty, folded(O_AND, ty, x, y), x) == folded(O_AND, ty, x, y)
    ensures folded(O_OR, ty, folded(O_OR, ty, x, y), x) == folded(O_OR, ty, x, y)
{}

lemma reassoc_bit(ty: u8, x: u64, a: u64, b: u64)
    requires fits_type(ty, x) && fits_type(ty, a) && fits_type(ty, b)
    ensures folded(O_AND, ty, folded(O_AND, ty, x, a), b) == folded(O_AND, ty, x, folded(O_AND, ty, a, b))
    ensures folded(O_OR, ty, folded(O_OR, ty, x, a), b) == folded(O_OR, ty, x, folded(O_OR, ty, a, b))
    ensures folded(O_XOR, ty, folded(O_XOR, ty, x, a), b) == folded(O_XOR, ty, x, folded(O_XOR, ty, a, b))
{}

lemma reassoc_mul_mod(x: int, a: int, b: int, m: int)
    requires x >= 0 && a >= 0 && b >= 0 && m >= 1
    ensures x * a % m * b % m == x * (a * b % m) % m
{
    arith::mul_nonneg(x, a);
    arith::mul_nonneg(a, b);
    arith::mod_mul(x * a, b, m);
    arith::mod_mod(x * a, m);
    arith::mod_mul(x * a % m, b, m);
    arith::mod_mul(x, a * b, m);
    arith::mod_mod(a * b, m);
    arith::mod_mul(x, a * b % m, m);
    assert x * a * b == x * (a * b) by {};
}

lemma ext_chain_sext_sext_8_16(s: u8, x: u64)
    requires fits_type(T_I8, x) && (s == T_I32 || s == T_I64)
    ensures converted(O_SEXT, T_I16, s, converted(O_SEXT, T_I8, T_I16, x)) == converted(O_SEXT, T_I8, s, x)
{
    if s == T_I32 {} else {}
}

lemma ext_chain_sext_sext_hi(g: u8, x: u64)
    requires fits_type(g, x) && (g == T_I8 || g == T_I16)
    ensures converted(O_SEXT, T_I32, T_I64, converted(O_SEXT, g, T_I32, x)) == converted(O_SEXT, g, T_I64, x)
{
    if g == T_I8 {} else {}
}

lemma ext_chain_sext_zext(g: u8, f: u8, s: u8, x: u64)
    requires fits_type(g, x) && g < f && f < s && s <= T_I64
    ensures converted(O_SEXT, f, s, converted(O_ZEXT, g, f, x)) == converted(O_ZEXT, g, s, x)
{
    if g == T_I8 && f == T_I16 && s == T_I32 {} else if g == T_I8 && f == T_I16 && s == T_I64 {} else if g == T_I8 && f == T_I32 && s == T_I64 {} else {}
}

lemma ashr_shl_mask_8(x: u64, k: u64)
    requires fits_type(T_I8, x) && k >= 1 && k < 8
    ensures folded(O_SHL, T_I8, folded(O_ASHR, T_I8, x, k), k) == folded(O_AND, T_I8, x, 0xFFu64 << k & 0xFF)
{}

lemma ashr_shl_mask_16(x: u64, k: u64)
    requires fits_type(T_I16, x) && k >= 1 && k < 16
    ensures folded(O_SHL, T_I16, folded(O_ASHR, T_I16, x, k), k) == folded(O_AND, T_I16, x, 0xFFFFu64 << k & 0xFFFF)
{}

lemma ashr_shl_mask_32(x: u64, k: u64)
    requires fits_type(T_I32, x) && k >= 1 && k < 32
    ensures folded(O_SHL, T_I32, folded(O_ASHR, T_I32, x, k), k) == folded(
        O_AND,
        T_I32,
        x,
        0xFFFFFFFFu64 << k & 0xFFFFFFFF,
    )
{}

lemma ashr_shl_word64(s: i64, k: u64)
    requires k >= 1 && k < 64
    ensures (s >> k as i64) as u64 << k == (s as u64 & ~0u64 << k)
{}

lemma ashr_shl_mask_64(x: u64, k: u64)
    requires fits_type(T_I64, x) && k >= 1 && k < 64
    ensures folded(O_SHL, T_I64, folded(O_ASHR, T_I64, x, k), k) == folded(O_AND, T_I64, x, ~0u64 << k)
{
    let sh = (x as i64 >> k as i64) as u64;
    assert folded(O_ASHR, T_I64, x, k) == sh by {};
    assert folded(O_SHL, T_I64, sh, k) == sh << k by {};
    assert folded(O_AND, T_I64, x, ~0u64 << k) == (x & ~0u64 << k) by {};
    assert (x as i64) as u64 == x by {};
    ashr_shl_word64(x as i64, k);
}

lemma icmp_mask_and_unary(ty: u8, x: u64, y: u64, m: u64, k: u64)
    requires fits_type(ty, x) && fits_type(ty, y) && fits_type(ty, m) && fits_type(ty, k)
    ensures (k & ~m & ones(ty)) == 0 || folded(O_AND, ty, x, m) != k
    ensures (k & m) == m || folded(O_OR, ty, x, m) != k
    ensures folded(O_NOT, ty, x, 0) == folded(O_NOT, ty, y, 0) == (x == y)
    ensures folded(O_NEG, ty, x, 0) == folded(O_NEG, ty, y, 0) == (x == y)
{}

spec fn w128_lo(op: u8, xl: u64, xh: u64, yl: u64, yh: u64) u64 {
    let (_, l, _) = le::int128_fold(op, xl, xh, yl, yh);
    return l;
}

spec fn w128_hi(op: u8, xl: u64, xh: u64, yl: u64, yh: u64) u64 {
    let (_, _, h) = le::int128_fold(op, xl, xh, yl, yh);
    return h;
}

lemma wide_identities_holds(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures w128_lo(O_MUL, xl, xh, 0, 0) == 0 && w128_hi(O_MUL, xl, xh, 0, 0) == 0
    ensures w128_lo(O_AND, xl, xh, 0, 0) == 0 && w128_hi(O_AND, xl, xh, 0, 0) == 0
    ensures w128_lo(O_AND, xl, xh, ~0u64, ~0u64) == xl && w128_hi(O_AND, xl, xh, ~0u64, ~0u64) == xh
    ensures w128_lo(O_OR, xl, xh, ~0u64, ~0u64) == ~0u64 && w128_hi(O_OR, xl, xh, ~0u64, ~0u64) == ~0u64
    ensures w128_lo(O_SUB, xl, xh, xl, xh) == 0 && w128_hi(O_SUB, xl, xh, xl, xh) == 0
    ensures w128_lo(O_XOR, xl, xh, xl, xh) == 0 && w128_hi(O_XOR, xl, xh, xl, xh) == 0
    ensures w128_lo(O_AND, xl, xh, xl, xh) == xl && w128_hi(O_AND, xl, xh, xl, xh) == xh
    ensures w128_lo(O_OR, xl, xh, xl, xh) == xl && w128_hi(O_OR, xl, xh, xl, xh) == xh
    ensures w128_lo(O_NEG, w128_lo(O_NEG, xl, xh, 0, 0), w128_hi(O_NEG, xl, xh, 0, 0), 0, 0) == xl
    ensures w128_hi(O_NEG, w128_lo(O_NEG, xl, xh, 0, 0), w128_hi(O_NEG, xl, xh, 0, 0), 0, 0) == xh
    ensures w128_lo(O_NOT, w128_lo(O_NOT, xl, xh, 0, 0), w128_hi(O_NOT, xl, xh, 0, 0), 0, 0) == xl
    ensures w128_hi(O_NOT, w128_lo(O_NOT, xl, xh, 0, 0), w128_hi(O_NOT, xl, xh, 0, 0), 0, 0) == xh
    ensures w128_lo(O_ADD, xl, xh, w128_lo(O_NEG, yl, yh, 0, 0), w128_hi(O_NEG, yl, yh, 0, 0)) == w128_lo(
        O_SUB,
        xl,
        xh,
        yl,
        yh,
    )
    ensures w128_hi(O_ADD, xl, xh, w128_lo(O_NEG, yl, yh, 0, 0), w128_hi(O_NEG, yl, yh, 0, 0)) == w128_hi(
        O_SUB,
        xl,
        xh,
        yl,
        yh,
    )
    ensures w128_lo(O_SUB, xl, xh, w128_lo(O_NEG, yl, yh, 0, 0), w128_hi(O_NEG, yl, yh, 0, 0)) == w128_lo(
        O_ADD,
        xl,
        xh,
        yl,
        yh,
    )
    ensures w128_hi(O_SUB, xl, xh, w128_lo(O_NEG, yl, yh, 0, 0), w128_hi(O_NEG, yl, yh, 0, 0)) == w128_hi(
        O_ADD,
        xl,
        xh,
        yl,
        yh,
    )
{}

lemma wide_mul_neg1_holds(xl: u64, xh: u64)
    ensures w128_lo(O_MUL, xl, xh, ~0u64, ~0u64) == w128_lo(O_NEG, xl, xh, 0, 0)
    ensures w128_hi(O_MUL, xl, xh, ~0u64, ~0u64) == w128_hi(O_NEG, xl, xh, 0, 0)
{
    le::mul64_holds(xl, ~0u64);
    let ph = le::mul_high(false, xl, ~0u64, 64);
    assert xl.wrapping_mul(~0u64) == 0u64.wrapping_sub(xl) by {};
    assert xh.wrapping_mul(~0u64) == 0u64.wrapping_sub(xh) by {};
    if xl == 0 {
        assert ph == 0u64 by {};
        assert ph.wrapping_add(0u64.wrapping_sub(xl)).wrapping_add(0u64.wrapping_sub(xh)) == (~xh).wrapping_add(1) by {};
    } else {
        assert ph == xl - 1 by {};
        assert ph.wrapping_add(0u64.wrapping_sub(xl)) == ~0u64 by {};
        assert (~0u64).wrapping_add(0u64.wrapping_sub(xh)) == ~xh by {};
    }
}

lemma u128_shl1_mod(y: u128)
    ensures (y << 1usize) as int == y as int * 2 % 340282366920938463463374607431768211456
{
    let m128: int = 340282366920938463463374607431768211456;
    if y < 170141183460469231731687303715884105728u128 {
        assert (y << 1usize) as int == y as int * 2 by {};
        arith::mod_unique(y as int * 2, 0, y as int * 2, m128);
    } else {
        assert (y << 1usize) as int == y as int * 2 - m128 by {};
        arith::mod_unique(y as int * 2, 1, y as int * 2 - m128, m128);
    }
}

lemma wide_mul_pow2_holds(x: u128, k: usize)
    requires k < 128
    decreases k
    ensures x as int * arith::pow2(k as nat) % 340282366920938463463374607431768211456 == (x << k) as int
{
    let m128: int = 340282366920938463463374607431768211456;
    if k == 0 {
        assert arith::pow2(0) == 1 by {};
    } else {
        wide_mul_pow2_holds(x, k - 1);
        let y = x << k - 1;
        assert y << 1usize == x << k by {};
        u128_shl1_mod(y);
        let p = arith::pow2((k - 1) as nat);
        assert arith::pow2(k as nat) == 2 * p by {};
        arith::mod_mul(x as int * p, 2, m128);
        assert x as int * p * 2 == x as int * (2 * p) by {};
    }
}

lemma wide_mask_step(x: u128, k: usize)
    requires k >= 1 && k < 128
    ensures (x & (1u128 << k) - 1) as int == (x & (1u128 << k - 1) - 1) as int + if (x >> k - 1 & 1u128) == 0 {
        0u128
    } else {
        1u128 << k - 1
    } as int
{
    let lo = x & (1u128 << k - 1) - 1;
    let hi = x >> k - 1 & 1u128;
    if hi == 0 {
        assert (x & (1u128 << k) - 1) == lo by {};
    } else {
        assert (x & (1u128 << k) - 1) == (lo | 1u128 << k - 1) && (lo & 1u128 << k - 1) == 0 by {};
        assert (lo | 1u128 << k - 1) as int == lo as int + (1u128 << k - 1) as int by {};
    }
}

lemma wide_divrem_pow2_holds(x: u128, k: usize)
    requires k < 128
    decreases k
    ensures x as int / arith::pow2(k as nat) == (x >> k) as int
    ensures x as int % arith::pow2(k as nat) == (x & (1u128 << k) - 1) as int
{
    if k == 0 {
        assert arith::pow2(0) == 1 by {};
    } else {
        wide_divrem_pow2_holds(x, k - 1);
        let p = arith::pow2((k - 1) as nat);
        assert arith::pow2(k as nat) == 2 * p by {};
        arith::div_mod(x as int, p);
        let qd = (x >> k - 1) as int;
        let rd = (x & (1u128 << k - 1) - 1) as int;
        arith::div_mod(qd, 2);
        let q2 = qd / 2;
        let bit = qd % 2;
        arith::mul_eq(p, qd, 2 * q2 + bit);
        assert x as int == q2 * (2 * p) + bit * p + rd by {};
        assert 0 <= bit * p + rd && bit * p + rd < 2 * p by {};
        arith::mod_unique(x as int, q2, bit * p + rd, 2 * p);
        assert x >> k - 1 >> 1usize == x >> k by {};
        assert q2 == (x >> k) as int by {};
        shl128_pow2(k - 1);
        wide_mask_step(x, k);
        assert (x >> k - 1 & 1u128) as int == bit by {};
    }
}

lemma wide_div_one_holds(x: u128, s: i128)
    ensures x / 1u128 == x && x % 1u128 == 0
    ensures s / 1i128 == s && s % 1i128 == 0
{}

lemma float_extra_holds(v: f64, u: f32, w: f64)
    ensures (--v).to_bits() == v.to_bits() && (--u).to_bits() == u.to_bits()
    ensures v != v || (v - 0.0).to_bits() == v.to_bits()
    ensures u != u || (u - 0.0f32).to_bits() == u.to_bits()
    ensures v != v || v - 0.0 == v && v - f64::from_bits(0x8000000000000000) == v
    ensures u != u || u - 0.0f32 == u && u - f32::from_bits(0x80000000) == u
    ensures !(v > f64::from_bits(0x7FF0000000000000)) && !(v < f64::from_bits(0xFFF0000000000000))
    ensures !(u > f32::from_bits(0x7F800000)) && !(u < f32::from_bits(0xFF800000))
    ensures -v < -w == w < v && -v <= -w == w <= v && -v == -w == (w == v)
{}

lemma nuw_nsw_arith_holds(xu: u64, yu: u64, xs: i64, k: i64, lo: i64, hi: i64)
    requires xu as int + yu as int <= u64::MAX as int
    requires lo <= xs && xs <= hi
    requires lo as int + k as int >= i64::MIN as int && hi as int + k as int <= i64::MAX as int
    ensures xu.wrapping_add(yu) >= xu && xu.wrapping_add(yu) >= yu
    ensures k < 0 || xs.wrapping_add(k) >= xs
    ensures k <= 0 || xs.wrapping_add(k) > xs
    ensures lo + k <= xs + k && xs + k <= hi + k
{}

lemma exact_div_identities(x: int, q: int, c: int)
    requires c > 0 && x >= 0 && x % c == 0
    requires q >= 0
    ensures x / c * c == x
    ensures q * c / c == q && q * c % c == 0
{
    arith::div_mod(x, c);
    arith::mod_unique(q * c, q, 0, c);
}

lemma exact_sdiv_pow2_ashr(q: i64, k: i64)
    requires 1 <= k && k < 63
    requires q >= i64::MIN >> k && q <= i64::MAX >> k
    decreases k
    ensures q << k >> k == q
    ensures ((q << k) as u64 & (1u64 << k as u64) - 1) == 0
{
    if k > 1 {
        assert q >= i64::MIN >> 1 && q <= i64::MAX >> 1 by {};
        let p = q << 1;
        assert p >> 1 == q by {};
        assert p >= i64::MIN >> k - 1 && p <= i64::MAX >> k - 1 by {};
        exact_sdiv_pow2_ashr(p, k - 1);
        assert p << k - 1 == q << k by {};
        assert q << k >> k == p << k - 1 >> k - 1 >> 1 by {};
    }
}

lemma float_no_neg0_identities(x: f64, y: f64, u: f32, v: f32)
    requires x == x && x.to_bits() != 0x8000000000000000
    requires y == y && y.to_bits() != 0x8000000000000000
    requires u == u && u.to_bits() != 0x80000000
    requires v == v && v.to_bits() != 0x80000000
    ensures (x + 0.0).to_bits() == x.to_bits() && (0.0 + x).to_bits() == x.to_bits()
    ensures (u + 0.0f32).to_bits() == u.to_bits() && (0.0f32 + u).to_bits() == u.to_bits()
    ensures if x < y {
        x
    } else {
        y
    }.to_bits() == if y < x {
        y
    } else {
        x
    }.to_bits()
    ensures if x > y {
        x
    } else {
        y
    }.to_bits() == if y > x {
        y
    } else {
        x
    }.to_bits()
    ensures if u < v {
        u
    } else {
        v
    }.to_bits() == if v < u {
        v
    } else {
        u
    }.to_bits()
    ensures if u > v {
        u
    } else {
        v
    }.to_bits() == if v > u {
        v
    } else {
        u
    }.to_bits()
{}

lemma known_zero_and_fold(x: u64, kz: u64, m: u64, align: u64, off: u64)
    requires (x & kz) == 0 && (kz & m) == m
    requires align >= 2 && (align & align - 1) == 0 && (x & align - 1) == 0 && (off & align - 1) == 0
    ensures (x & m) == 0
    ensures (x.wrapping_add(off) & align - 1) == 0
{}

lemma tnum_kone_and_or_fold(x: u64, ko: u64, m: u64)
    requires (x & ko) == ko && (ko & m) == m
    ensures (x & m) == m
    ensures (x | m) == x
{}

lemma tnum_add_sound(a: u64, b: u64, kz_a: u64, ko_a: u64, kz_b: u64, ko_b: u64)
    requires (kz_a & ko_a) == 0 && (a & kz_a) == 0 && (a & ko_a) == ko_a
    requires (kz_b & ko_b) == 0 && (b & kz_b) == 0 && (b & ko_b) == ko_b
    ensures (a.wrapping_add(b) & Opt::tnum_add(kz_a, ko_a, kz_b, ko_b, ~0u64).0) == 0
    ensures (a.wrapping_add(b) & Opt::tnum_add(kz_a, ko_a, kz_b, ko_b, ~0u64).1) == Opt::tnum_add(
        kz_a,
        ko_a,
        kz_b,
        ko_b,
        ~0u64,
    ).1
{}
