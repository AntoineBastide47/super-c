// Core prelude primitives: scalar methods and interface conformances, panic traps, memory
// utilities (`replace`, `forget`, `UnsafeCell`, `Uninit`), and compile-time reflection types.
// Floats implement `Eq`/`Ord`/`Hash` via IEEE 754 `total_cmp` (`-0.0 < +0.0`, `NaN == NaN`)
// so they work as `Map`/`Set` keys; plain scalar arithmetic traps on overflow per build profile.

import std::spec::seq as *;

/// Branch prediction hint indicating `c` is expected to be `true`; returns `c`.
@intrinsic("hint.likely")
pub const fn likely(c: bool) bool;

/// Branch prediction hint indicating `c` is expected to be `false`; returns `c`.
@intrinsic("hint.unlikely")
pub const fn unlikely(c: bool) bool;

extern "C" {
    pub(package) fn sqrt(x: f64) f64;
    fn cbrt(x: f64) f64;
    pub(package) fn pow(base: f64, exponent: f64) f64;
    pub(package) fn exp(x: f64) f64;
    fn exp2(x: f64) f64;
    fn expm1(x: f64) f64;
    fn log(x: f64) f64;
    pub(package) fn log2(x: f64) f64;
    pub(package) fn log10(x: f64) f64;
    fn log1p(x: f64) f64;
    fn hypot(x: f64, y: f64) f64;
    fn sin(x: f64) f64;
    fn cos(x: f64) f64;
    fn tan(x: f64) f64;
    fn asin(x: f64) f64;
    fn acos(x: f64) f64;
    fn atan(x: f64) f64;
    fn atan2(y: f64, x: f64) f64;
    fn sinh(x: f64) f64;
    fn cosh(x: f64) f64;
    fn tanh(x: f64) f64;
    fn asinh(x: f64) f64;
    fn acosh(x: f64) f64;
    fn atanh(x: f64) f64;
    pub(package) fn floor(x: f64) f64;
    pub(package) fn ceil(x: f64) f64;
    fn round(x: f64) f64;
    fn trunc(x: f64) f64;
    fn nearbyint(x: f64) f64;
    fn fabs(x: f64) f64;
    fn fmod(x: f64, y: f64) f64;
    fn copysign(x: f64, y: f64) f64;
    fn fmin(x: f64, y: f64) f64;
    fn fmax(x: f64, y: f64) f64;
    fn fma(x: f64, y: f64, z: f64) f64;

    fn sqrtf(x: f32) f32;
    fn cbrtf(x: f32) f32;
    fn powf(base: f32, exponent: f32) f32;
    fn expf(x: f32) f32;
    fn exp2f(x: f32) f32;
    fn expm1f(x: f32) f32;
    fn logf(x: f32) f32;
    fn log2f(x: f32) f32;
    fn log10f(x: f32) f32;
    fn log1pf(x: f32) f32;
    fn hypotf(x: f32, y: f32) f32;
    fn sinf(x: f32) f32;
    fn cosf(x: f32) f32;
    fn tanf(x: f32) f32;
    fn asinf(x: f32) f32;
    fn acosf(x: f32) f32;
    fn atanf(x: f32) f32;
    fn atan2f(y: f32, x: f32) f32;
    fn sinhf(x: f32) f32;
    fn coshf(x: f32) f32;
    fn tanhf(x: f32) f32;
    fn asinhf(x: f32) f32;
    fn acoshf(x: f32) f32;
    fn atanhf(x: f32) f32;
    fn floorf(x: f32) f32;
    fn ceilf(x: f32) f32;
    fn roundf(x: f32) f32;
    fn truncf(x: f32) f32;
    fn nearbyintf(x: f32) f32;
    fn fabsf(x: f32) f32;
    fn fmodf(x: f32, y: f32) f32;
    fn copysignf(x: f32, y: f32) f32;
    fn fminf(x: f32, y: f32) f32;
    fn fmaxf(x: f32, y: f32) f32;
    fn fmaf(x: f32, y: f32, z: f32) f32;

    @noreturn
    fn __sc_panic_str(msg: *const u8, len: usize) void;
    @noreturn
    fn __sc_panic_str2(head: *const u8, hlen: usize, tail: *const u8, tlen: usize) void;
}

// CTFE-modeled C runtime helpers; scalar `const fn` methods must call only helpers modeled by both the IR interpreter and bootstrap runtime header.
extern "C" {
    @trusted
    fn sc_ctz64(x: u64) u32
        ensures |r| r <= 64 && x == 0 == (r == 64)
        ensures |r| x != 0 ==> (x >> r as u64 & 1u64) == 1u64 && x >> r as u64 << r as u64 == x;
    @trusted
    fn sc_clz64(x: u64) u32
        ensures |r| r <= 64 && x == 0 == (r == 64)
        ensures |r| x != 0 ==> x << r as u64 >= 0x8000000000000000u64 && x << r as u64 >> r as u64 == x;
    @trusted
    fn sc_popcount64(x: u64) u32
        ensures |r| r <= 64 && x == 0 == (r == 0) && x == 0xFFFFFFFFFFFFFFFFu64 == (r == 64)
        ensures |r| 1 <= r && r <= 63 ==> x >= (1u64 << r as u64) - 1;
    @trusted
    fn sc_wadd64(a: u64, b: u64) u64
        ensures |r| r == a.wrapping_add(b);
    @trusted
    fn sc_wsub64(a: u64, b: u64) u64
        ensures |r| r == a.wrapping_sub(b);
    @trusted
    pub(package) fn sc_wmul64(a: u64, b: u64) u64
        ensures |r| r == a.wrapping_mul(b);
    @trusted
    fn sc_wshl64(a: u64, n: u32) u64
        requires n < 64
        ensures |r| r == a << n as u64;
    @trusted
    fn sc_wshr64(a: u64, n: u32) u64
        requires n < 64
        ensures |r| r == a >> n as u64;
    @trusted
    fn sc_wsar64(a: i64, n: u32) i64
        requires n < 64
        ensures |r| r == a.wrapping_shr(n);
    @trusted
    pub(package) fn sc_mulo_u64(a: u64, b: u64) bool
        ensures |r| r == a as int * b as int > u64::MAX as int;
    @trusted
    pub(package) fn sc_mulo_i64(a: i64, b: i64) bool
        ensures |r| r == (a as int * b as int < i64::MIN as int || a as int * b as int > i64::MAX as int);
}

/// Prints `panic: <msg>` to stderr and aborts the process without unwinding.
@noreturn
@cold
@no_const
@always_inline
pub fn panic(msg: str) {
    unsafe __sc_panic_str(msg.ptr(), msg.len());
}

/// Prints `panic: <head><tail>` to stderr without allocating and aborts the process.
@noreturn
@cold
@no_const
@always_inline
pub fn panic_parts(head: str, tail: str) {
    unsafe __sc_panic_str2(head.ptr(), head.len(), tail.ptr(), tail.len());
}

const fn pow10_u64(t: u32) u64
    requires t < 20
    ensures |r| r as int == pow_int(10, t as int)
{
    let mut r: u64 = 1;
    switch t {
        0 => {
            r = 1;
        },
        1 => {
            r = 10;
        },
        2 => {
            r = 100;
        },
        3 => {
            r = 1000;
        },
        4 => {
            r = 10000;
        },
        5 => {
            r = 100000;
        },
        6 => {
            r = 1000000;
        },
        7 => {
            r = 10000000;
        },
        8 => {
            r = 100000000;
        },
        9 => {
            r = 1000000000;
        },
        10 => {
            r = 10000000000;
        },
        11 => {
            r = 100000000000;
        },
        12 => {
            r = 1000000000000;
        },
        13 => {
            r = 10000000000000;
        },
        14 => {
            r = 100000000000000;
        },
        15 => {
            r = 1000000000000000;
        },
        16 => {
            r = 10000000000000000;
        },
        17 => {
            r = 100000000000000000;
        },
        18 => {
            r = 1000000000000000000;
        },
        _ => {
            r = 10000000000000000000;
        },
    }
    pow_int_10_vals();
    pow_int_10_hi();
    return r;
}

/// Mathematical integer exponentiation `b^e` (`e >= 0`) for specifications.
pub spec fn pow_int(b: int, e: int) int
    requires e >= 0
    decreases e
{
    if e == 0 {
        return 1;
    }
    return b * pow_int(b, e - 1);
}

lemma mul_le_nonneg(a: int, b: int, c: int, d: int)
    requires 0 <= a && a <= b && 0 <= c && c <= d
    ensures a * c <= b * d
{
    assert a * c <= b * c by {};
    assert b * c <= b * d by {};
}

lemma pow_int_nonneg(b: int, e: int)
    requires b >= 0 && e >= 0
    ensures pow_int(b, e) >= 0
    decreases e
{
    if e > 0 {
        pow_int_nonneg(b, e - 1);
    }
}

lemma pow_int_pos(b: int, e: int)
    requires b >= 1 && e >= 0
    ensures pow_int(b, e) >= 1
    decreases e
{
    if e > 0 {
        pow_int_pos(b, e - 1);
    }
}

lemma pow_int_add(b: int, a: int, c: int)
    requires a >= 0 && c >= 0
    ensures pow_int(b, a + c) == pow_int(b, a) * pow_int(b, c)
    decreases a
{
    if a == 0 {
        assert pow_int(b, 0) == 1 by {};
        assert pow_int(b, 0 + c) == pow_int(b, c) by {};
    } else {
        let a1 = a - 1;
        pow_int_add(b, a1, c);
        let x = pow_int(b, a1);
        let y = pow_int(b, c);
        let z = pow_int(b, a1 + c);
        assert z == x * y by {};
        assert pow_int(b, a + c) == b * z by {};
        assert pow_int(b, a) == b * x by {};
        assert b * z == b * (x * y) by {};
        assert b * (x * y) == b * x * y by {};
        assert b * x * y == pow_int(b, a) * y by {};
    }
}

lemma pow_int_mono_exp(b: int, a: int, c: int)
    requires b >= 1 && 0 <= a && a <= c
    ensures pow_int(b, a) <= pow_int(b, c)
    decreases c - a
{
    if a < c {
        pow_int_mono_exp(b, a, c - 1);
        pow_int_pos(b, c - 1);
        assert pow_int(b, c) == b * pow_int(b, c - 1) by {};
    }
}

lemma pow_int_mono_base(a: int, b: int, e: int)
    requires 0 <= a && a <= b && e >= 0
    ensures pow_int(a, e) <= pow_int(b, e)
    decreases e
{
    if e == 0 {
        assert pow_int(a, 0) == 1 by {};
        assert pow_int(b, 0) == 1 by {};
    } else {
        pow_int_mono_base(a, b, e - 1);
        pow_int_nonneg(a, e - 1);
        pow_int_nonneg(b, e - 1);
        mul_le_nonneg(a, b, pow_int(a, e - 1), pow_int(b, e - 1));
    }
}

pub(package) lemma pow_int_2_gt(e: int, k: int)
    requires 0 <= e && 0 <= k && pow_int(2, e) < pow_int(2, k)
    ensures e < k
{
    if e >= k {
        pow_int_mono_exp(2, k, e);
    }
}

lemma pow_int_2_vals()
    ensures pow_int(2, 3) == 8
    ensures pow_int(2, 5) == 32
    ensures pow_int(2, 6) == 64
    ensures pow_int(2, 7) == 128
    ensures pow_int(2, 8) == 256
    ensures pow_int(2, 9) == 512
    ensures pow_int(2, 10) == 1024
{
    assert pow_int(2, 1) == 2 by {};
    assert pow_int(2, 2) == 4 by {};
    assert pow_int(2, 3) == 8 by {};
    assert pow_int(2, 4) == 16 by {};
    assert pow_int(2, 5) == 32 by {};
    assert pow_int(2, 6) == 64 by {};
    assert pow_int(2, 7) == 128 by {};
    assert pow_int(2, 8) == 256 by {};
    assert pow_int(2, 9) == 512 by {};
    assert pow_int(2, 10) == 1024 by {};
}

pub(package) lemma mul_nz(a: int, b: int)
    requires a != 0 && b != 0
    ensures a * b != 0
{
    if a > 0 {
        if b > 0 {
            mul_le_nonneg(1, a, 1, b);
        } else {
            mul_le_nonneg(1, a, 1, -b);
            assert a * -b == -(a * b) by {};
        }
    } else if b > 0 {
        mul_le_nonneg(1, -a, 1, b);
        assert -a * b == -(a * b) by {};
    } else {
        mul_le_nonneg(1, -a, 1, -b);
        assert -a * -b == a * b by {};
    }
}

pub(package) lemma div_ceil_eq(x: int, d: int)
    requires x >= 0 && d >= 1
    ensures (x + d - 1) / d == if x % d > 0 {
        x / d + 1
    } else {
        x / d
    }
{
    let q = x / d;
    let r = x % d;
    assert x == q * d + r && 0 <= r && r < d by {};
    if r == 0 {
        assert x + d - 1 == q * d + (d - 1) by {};
    } else {
        assert x + d - 1 == (q + 1) * d + (r - 1) && 0 <= r - 1 && r - 1 < d by {};
    }
}

lemma mul_eq_pair(a: int, va: int, b: int, vb: int)
    requires a == va && b == vb
    ensures a * b == va * vb
{
    assert a * b == va * b by {};
    assert va * b == va * vb by {};
}

pub(package) lemma pow_int_2_widths()
    ensures pow_int(2, 7) == 128
    ensures pow_int(2, 8) == 256
    ensures pow_int(2, 15) == 32768
    ensures pow_int(2, 16) == 65536
    ensures pow_int(2, 31) == 2147483648
    ensures pow_int(2, 32) == 4294967296
    ensures pow_int(2, 63) == 9223372036854775808
    ensures pow_int(2, 64) == 18446744073709551616
{
    pow_int_2_vals();
    pow_int_add(2, 7, 8);
    mul_eq_pair(pow_int(2, 7), 128, pow_int(2, 8), 256);
    pow_int_add(2, 8, 8);
    mul_eq_pair(pow_int(2, 8), 256, pow_int(2, 8), 256);
    pow_int_add(2, 15, 16);
    mul_eq_pair(pow_int(2, 15), 32768, pow_int(2, 16), 65536);
    pow_int_add(2, 16, 16);
    mul_eq_pair(pow_int(2, 16), 65536, pow_int(2, 16), 65536);
    pow_int_add(2, 31, 32);
    mul_eq_pair(pow_int(2, 31), 2147483648, pow_int(2, 32), 4294967296);
    pow_int_add(2, 32, 32);
    mul_eq_pair(pow_int(2, 32), 4294967296, pow_int(2, 32), 4294967296);
}

lemma pow_int_2_64()
    ensures pow_int(2, 64) == 18446744073709551616
{
    pow_int_2_widths();
}

lemma pow_int_2_10q_ge(q: int)
    requires q >= 0
    ensures pow_int(10, 3 * q) <= pow_int(2, 10 * q)
    decreases q
{
    if q == 0 {
        assert pow_int(10, 0) == 1 by {};
        assert pow_int(2, 0) == 1 by {};
    } else {
        pow_int_2_10q_ge(q - 1);
        pow_int_add(10, 3, 3 * (q - 1));
        pow_int_add(2, 10, 10 * (q - 1));
        pow_int_2_vals();
        assert pow_int(10, 1) == 10 by {};
        assert pow_int(10, 2) == 100 by {};
        assert pow_int(10, 3) == 1000 by {};
        pow_int_pos(10, 3 * (q - 1));
        pow_int_pos(2, 10 * (q - 1));
        mul_le_nonneg(pow_int(10, 3), pow_int(2, 10), pow_int(10, 3 * (q - 1)), pow_int(2, 10 * (q - 1)));
    }
}

lemma pow_int_10_vals()
    ensures pow_int(10, 0) == 1
    ensures pow_int(10, 1) == 10
    ensures pow_int(10, 2) == 100
    ensures pow_int(10, 3) == 1000
    ensures pow_int(10, 4) == 10000
    ensures pow_int(10, 5) == 100000
    ensures pow_int(10, 6) == 1000000
    ensures pow_int(10, 7) == 10000000
    ensures pow_int(10, 8) == 100000000
    ensures pow_int(10, 9) == 1000000000
    ensures pow_int(10, 10) == 10000000000
{
    assert pow_int(10, 0) == 1 by {};
    assert pow_int(10, 1) == 10 by {};
    assert pow_int(10, 2) == 100 by {};
    assert pow_int(10, 3) == 1000 by {};
    assert pow_int(10, 4) == 10000 by {};
    assert pow_int(10, 5) == 100000 by {};
    assert pow_int(10, 6) == 1000000 by {};
    assert pow_int(10, 7) == 10000000 by {};
    assert pow_int(10, 8) == 100000000 by {};
    assert pow_int(10, 9) == 1000000000 by {};
    assert pow_int(10, 10) == 10000000000 by {};
}

lemma pow_int_10_hi()
    ensures pow_int(10, 11) == 100000000000
    ensures pow_int(10, 12) == 1000000000000
    ensures pow_int(10, 13) == 10000000000000
    ensures pow_int(10, 14) == 100000000000000
    ensures pow_int(10, 15) == 1000000000000000
    ensures pow_int(10, 16) == 10000000000000000
    ensures pow_int(10, 17) == 100000000000000000
    ensures pow_int(10, 18) == 1000000000000000000
    ensures pow_int(10, 19) == 10000000000000000000
{
    pow_int_10_vals();
    assert pow_int(10, 11) == 100000000000 by {};
    assert pow_int(10, 12) == 1000000000000 by {};
    assert pow_int(10, 13) == 10000000000000 by {};
    assert pow_int(10, 14) == 100000000000000 by {};
    assert pow_int(10, 15) == 1000000000000000 by {};
    assert pow_int(10, 16) == 10000000000000000 by {};
    assert pow_int(10, 17) == 100000000000000000 by {};
    assert pow_int(10, 18) == 1000000000000000000 by {};
    assert pow_int(10, 19) == 10000000000000000000 by {};
}

lemma pow_int_2_10q_slack(q: int)
    requires 0 <= q && q <= 6
    ensures pow_int(2, 10 * q) * (1000 - 30 * q) <= pow_int(10, 3 * q) * 1000
    decreases q
{
    if q == 0 {
        assert pow_int(10, 0) == 1 by {};
        assert pow_int(2, 0) == 1 by {};
    } else {
        let q1 = q - 1;
        pow_int_2_vals();
        pow_int_10_vals();
        pow_int_2_10q_slack(q1);
        pow_int_add(10, 3, 3 * q1);
        pow_int_add(2, 10, 10 * q1);
        let p2 = pow_int(2, 10 * q1);
        let p10 = pow_int(10, 3 * q1);
        let c0 = 1000 - 30 * q1;
        let c1 = 1000 - 30 * q;
        pow_int_pos(2, 10 * q1);
        assert 10 + 10 * q1 == 10 * q by {};
        assert 3 + 3 * q1 == 3 * q by {};
        assert pow_int(2, 10) * p2 == 1024 * p2 by {};
        assert pow_int(10, 3) * p10 == 1000 * p10 by {};
        assert pow_int(2, 10 * q) == 1024 * p2 by {};
        assert pow_int(10, 3 * q) == 1000 * p10 by {};
        assert 1024 * c1 <= 1000 * c0 by {};
        mul_le_nonneg(p2, p2, 1024 * c1, 1000 * c0);
        assert 1024 * p2 * c1 == p2 * (1024 * c1) by {};
        assert p2 * (1000 * c0) == 1000 * (p2 * c0) by {};
        assert 1000 * (p2 * c0) <= 1000 * (p10 * 1000) by {};
        assert 1000 * p10 * 1000 == 1000 * (p10 * 1000) by {};
        assert pow_int(2, 10 * q) * c1 == 1024 * p2 * c1 by {};
        assert pow_int(10, 3 * q) * 1000 == 1000 * p10 * 1000 by {};
    }
}

lemma ilog10_est_lo(k: int, t: int)
    requires 1 <= k && k <= 64 && t == k * 1233 / 4096 && t > 0
    ensures pow_int(10, t - 1) <= pow_int(2, k - 1)
{
    pow_int_2_vals();
    pow_int_10_vals();
    let m = t - 1;
    let q = m / 3;
    let r = m % 3;
    pow_int_2_10q_ge(q);
    pow_int_pos(10, 3 * q);
    pow_int_pos(2, 10 * q);
    let a10 = pow_int(10, 3 * q);
    let a2 = pow_int(2, 10 * q);
    if r == 0 {
        assert m == 3 * q by {};
        pow_int_mono_exp(2, 10 * q, k - 1);
    } else if r == 1 {
        pow_int_add(10, 3 * q, 1);
        pow_int_add(2, 10 * q, 5);
        assert 3 * q + 1 == m by {};
        assert a10 * pow_int(10, 1) == a10 * 10 by {};
        assert a2 * pow_int(2, 5) == a2 * 32 by {};
        mul_le_nonneg(a10, a2, 10, 32);
        pow_int_mono_exp(2, 10 * q + 5, k - 1);
    } else {
        pow_int_add(10, 3 * q, 2);
        pow_int_add(2, 10 * q, 9);
        assert 3 * q + 2 == m by {};
        assert a10 * pow_int(10, 2) == a10 * 100 by {};
        assert a2 * pow_int(2, 9) == a2 * 512 by {};
        mul_le_nonneg(a10, a2, 100, 512);
        pow_int_mono_exp(2, 10 * q + 9, k - 1);
    }
}

lemma ilog10_est_hi(k: int, t: int)
    requires 1 <= k && k <= 64 && t == k * 1233 / 4096
    ensures 0 <= t && t <= 19
    ensures pow_int(2, k) <= pow_int(10, t + 1)
{
    assert 0 <= t && t <= 19 by {};
    pow_int_2_vals();
    pow_int_10_vals();
    let m = t + 1;
    let q = (m - 1) / 3;
    let r = m - 3 * q;
    pow_int_2_10q_slack(q);
    let p2 = pow_int(2, 10 * q);
    let p10 = pow_int(10, 3 * q);
    pow_int_pos(2, 10 * q);
    mul_le_nonneg(p2, p2, 800, 1000 - 30 * q);
    assert p2 * 8 <= p10 * 10 by {};
    if r == 1 {
        pow_int_add(2, 10 * q, 3);
        pow_int_add(10, 3 * q, 1);
        assert 3 * q + 1 == t + 1 by {};
        assert p2 * pow_int(2, 3) == p2 * 8 by {};
        assert p10 * pow_int(10, 1) == p10 * 10 by {};
        assert k <= 10 * q + 3 by {};
        pow_int_mono_exp(2, k, 10 * q + 3);
    } else if r == 2 {
        pow_int_add(2, 10 * q, 6);
        pow_int_add(10, 3 * q, 2);
        assert 3 * q + 2 == t + 1 by {};
        assert p2 * pow_int(2, 6) == p2 * 64 by {};
        assert p10 * pow_int(10, 2) == p10 * 100 by {};
        assert p2 * 64 <= p10 * 100 by {};
        assert k <= 10 * q + 6 by {};
        pow_int_mono_exp(2, k, 10 * q + 6);
    } else {
        pow_int_add(2, 10 * q, 9);
        pow_int_add(10, 3 * q, 3);
        assert 3 * q + 3 == t + 1 by {};
        assert p2 * pow_int(2, 9) == p2 * 512 by {};
        assert p10 * pow_int(10, 3) == p10 * 1000 by {};
        assert p2 * 512 <= p10 * 1000 by {};
        assert k <= 10 * q + 9 by {};
        pow_int_mono_exp(2, k, 10 * q + 9);
    }
}

pub(package) lemma shr_eq_one_pow2(x: u64, e: u32)
    requires e < 64 && x >> e == 1
    ensures pow_int(2, e as int) <= x as int && x as int < pow_int(2, e as int + 1)
    decreases e
{
    if e == 0 {
        assert pow_int(2, 0) == 1 by {};
        assert pow_int(2, 1) == 2 by {};
    } else {
        assert x >> 1 >> e - 1 == x >> e by {};
        shr_eq_one_pow2(x >> 1, e - 1);
        assert (x >> 1) as int == x as int / 2 by {};
        assert pow_int(2, e as int) == 2 * pow_int(2, e as int - 1) by {};
        assert pow_int(2, e as int + 1) == 2 * pow_int(2, e as int) by {};
    }
}

lemma all_ones_shr_pow2(s: u32)
    requires 1 <= s && s <= 63
    ensures (~0u64 >> s) as int == pow_int(2, 64 - s as int) - 1
    ensures ((~0u64 >> s) + 1 & ~0u64 >> s) == 0
    decreases 63 - s
{
    if s == 63 {
        assert ~0u64 >> 63u32 == 1u64 by {};
        assert pow_int(2, 1) == 2 by {};
    } else {
        all_ones_shr_pow2(s + 1);
        let m = ~0u64 >> s;
        let m1 = ~0u64 >> s + 1;
        assert m >> 1 == m1 by {};
        assert (m & 1) == 1 by {};
        assert m == (m1 << 1 | 1) by {};
        assert m as int == 2 * m1 as int + 1 by {};
        assert pow_int(2, 64 - s as int) == 2 * pow_int(2, 64 - (s + 1) as int) by {};
        assert m + 1 == m1 + 1 << 1 by {};
        assert (m1 + 1 << 1 & (m1 << 1 | 1)) == (m1 + 1 & m1) << 1 by {};
    }
}

pub(package) lemma all_ones_shr_u8_ok(lz: u32)
    requires 1 <= lz && lz <= 7
    ensures (255u8 >> lz as u8) as int == pow_int(2, 8 - lz as int) - 1
    ensures ((255u8 >> lz as u8) + 1).is_power_of_two()
{
    all_ones_shr_pow2(56 + lz);
    let m = 255u8 >> lz as u8;
    assert m as u64 == ~0u64 >> 56 + lz && (m + 1 & m) == 0 by {};
}

pub(package) lemma all_ones_shr_u16_ok(lz: u32)
    requires 1 <= lz && lz <= 15
    ensures (65535u16 >> lz as u16) as int == pow_int(2, 16 - lz as int) - 1
    ensures ((65535u16 >> lz as u16) + 1).is_power_of_two()
{
    all_ones_shr_pow2(48 + lz);
    let m = 65535u16 >> lz as u16;
    assert m as u64 == ~0u64 >> 48 + lz && (m + 1 & m) == 0 by {};
}

pub(package) lemma all_ones_shr_u32_ok(lz: u32)
    requires 1 <= lz && lz <= 31
    ensures (~0u32 >> lz) as int == pow_int(2, 32 - lz as int) - 1
    ensures ((~0u32 >> lz) + 1).is_power_of_two()
{
    all_ones_shr_pow2(32 + lz);
    let m = ~0u32 >> lz;
    assert m as u64 == ~0u64 >> 32 + lz && (m + 1 & m) == 0 by {};
}

pub(package) lemma all_ones_shr_u64_ok(lz: u32)
    requires 1 <= lz && lz <= 63
    ensures (~0u64 >> lz as u64) as int == pow_int(2, 64 - lz as int) - 1
    ensures ((~0u64 >> lz as u64) + 1).is_power_of_two()
{
    all_ones_shr_pow2(lz);
    let m = ~0u64 >> lz as u64;
    assert m == ~0u64 >> lz && (m + 1 & m) == 0 by {};
}

pub(package) lemma all_ones_shr_usize_ok(lz: u32)
    requires 1 <= lz && lz < usize::BITS
    ensures (~0usize >> lz as usize) as int == pow_int(2, (usize::BITS - lz) as int) - 1
    ensures ((~0usize >> lz as usize) + 1).is_power_of_two()
{
    all_ones_shr_pow2(64 - usize::BITS + lz);
    let m = ~0usize >> lz as usize;
    assert m as u64 == ~0u64 >> 64 - usize::BITS + lz && (m + 1 & m) == 0 by {};
}

lemma pow_int_even_pos(b: int, e: int)
    requires e >= 0 && b != 0
    ensures pow_int(b * b, e) >= 1
    ensures pow_int(b, 2 * e) == pow_int(b * b, e)
    decreases e
{
    if e == 0 {
        assert pow_int(b * b, 0) == 1 by {};
        assert pow_int(b, 0) == 1 by {};
    } else {
        pow_int_even_pos(b, e - 1);
        let p = pow_int(b, 2 * (e - 1));
        let q = pow_int(b, 2 * e - 1);
        assert b * b >= 1 by {};
        assert p == pow_int(b * b, e - 1) by {};
        assert pow_int(b * b, e) == b * b * pow_int(b * b, e - 1) by {};
        assert pow_int(b, 2 * e) == b * q by {};
        assert q == b * p by {};
        assert b * q == b * (b * p) by {};
        assert b * (b * p) == b * b * p by {};
        assert b * b * p == b * b * pow_int(b * b, e - 1) by {};
        mul_le_nonneg(1, b * b, 1, p);
    }
}

pub(package) lemma mul_mod_zero(q: int, d: int)
    requires q >= 0 && d > 0
    ensures q * d % d == 0
{
    let k = q * d / d;
    let m = q * d % d;
    assert k * d + m == q * d && 0 <= m && m < d by {};
    if k < q {
        assert (k + 1) * d <= q * d by {};
    }
    if k > q {
        assert k * d >= (q + 1) * d by {};
    }
}

pub(package) lemma not_square_min(x: int, k: int, m: int)
    requires k >= 0 && k * k < m && m < (k + 1) * (k + 1)
    ensures x * x != m
{
    let a = if x < 0 {
        -x
    } else {
        x
    };
    assert a * a == x * x by {};
    if a <= k {
        mul_le_nonneg(a, k, a, k);
    } else {
        mul_le_nonneg(k + 1, a, k + 1, a);
    }
}

pub(package) lemma pow_int_sq_step(acc: int, base: int, e: int)
    requires e >= 1
    ensures e % 2 == 0 ==> acc * pow_int(base, e) == acc * pow_int(base * base, e / 2)
    ensures e % 2 == 1 ==> acc * pow_int(base, e) == acc * base * pow_int(base * base, e / 2)
{
    let h = e / 2;
    if base == 0 {
        if e % 2 == 0 {
            assert e >= 2 && h >= 1 by {};
            assert pow_int(0, e) == 0 * pow_int(0, e - 1) by {};
            assert pow_int(0, h) == 0 * pow_int(0, h - 1) by {};
        } else {
            assert pow_int(0, e) == 0 * pow_int(0, e - 1) by {};
        }
    } else {
        pow_int_even_pos(base, h);
        if e % 2 == 0 {
            assert 2 * h == e by {};
            assert pow_int(base, e) == pow_int(base * base, h) by {};
            assert acc * pow_int(base, e) == acc * pow_int(base * base, h) by {};
        } else {
            assert e == 2 * h + 1 by {};
            let p = pow_int(base, 2 * h);
            assert pow_int(base, e) == base * p by {};
            assert p == pow_int(base * base, h) by {};
            assert acc * (base * p) == acc * base * p by {};
            assert acc * base * p == acc * base * pow_int(base * base, h) by {};
        }
    }
}

pub(package) lemma pow_int_sign(b: int, e: int)
    requires e >= 0
    ensures b >= 0 ==> pow_int(b, e) >= 0
    ensures b < 0 && e % 2 == 0 ==> pow_int(b, e) >= 1
    ensures b < 0 && e % 2 == 1 ==> pow_int(b, e) <= -1
    decreases e
{
    if e == 0 {
        assert pow_int(b, 0) == 1 by {};
    } else {
        pow_int_sign(b, e - 1);
        let p = pow_int(b, e - 1);
        assert pow_int(b, e) == b * p by {};
        if b >= 0 {
            mul_le_nonneg(0, b, 0, p);
        } else if e % 2 == 0 {
            assert (e - 1) % 2 == 1 && p <= -1 by {};
            mul_le_nonneg(1, -b, 1, -p);
            assert -b * -p == b * p by {};
        } else {
            assert (e - 1) % 2 == 0 && p >= 1 by {};
            mul_le_nonneg(1, -b, 1, p);
            assert -b * p == -(b * p) by {};
        }
    }
}

pub(package) lemma pow_int_upow_ovf(acc: int, base: int, e: int, hi: int)
    requires acc >= 1 && base >= 0 && e >= 2 && hi >= 1
    requires e % 2 == 1 && acc * base > hi || base * base > hi
    ensures acc * pow_int(base, e) > hi
{
    pow_int_sq_step(acc, base, e);
    if e % 2 == 1 && acc * base > hi {
        assert base >= 1 by {};
        pow_int_pos(base * base, e / 2);
        mul_le_nonneg(acc * base, acc * base, 1, pow_int(base * base, e / 2));
    } else {
        assert base * base > hi && base >= 1 && e / 2 >= 1 by {};
        pow_int_pos(base * base, e / 2 - 1);
        assert pow_int(base * base, e / 2) == base * base * pow_int(base * base, e / 2 - 1) by {};
        mul_le_nonneg(base * base, base * base, 1, pow_int(base * base, e / 2 - 1));
        if e % 2 == 0 {
            mul_le_nonneg(1, acc, base * base, pow_int(base * base, e / 2));
        } else {
            mul_le_nonneg(1, acc * base, base * base, pow_int(base * base, e / 2));
        }
    }
}

pub(package) lemma pow_int_spow_ovf(acc: int, base: int, e: int, lo: int, hi: int)
    requires lo < 0 && hi == -lo - 1 && acc != 0 && e >= 2
    requires e % 2 == 1 && (acc * base < lo || acc * base > hi) || base * base > hi
    requires base * base != -lo
    ensures acc * pow_int(base, e) < lo || acc * pow_int(base, e) > hi
{
    pow_int_sq_step(acc, base, e);
    let aa = if acc < 0 {
        -acc
    } else {
        acc
    };
    let ab = if base < 0 {
        -base
    } else {
        base
    };
    assert aa >= 1 by {};
    if e % 2 == 1 && (acc * base < lo || acc * base > hi) {
        assert base != 0 && ab >= 1 by {};
        pow_int_even_pos(base, e / 2);
        let q = pow_int(base * base, e / 2);
        let p = acc * base;
        if p < lo {
            mul_le_nonneg(-p, -p, 1, q);
            assert -p * q == -(p * q) by {};
        } else {
            mul_le_nonneg(p, p, 1, q);
        }
    } else {
        assert base * base > hi && base * base >= -lo + 1 && ab >= 1 && e / 2 >= 1 by {};
        let sq = base * base;
        pow_int_pos(sq, e / 2 - 1);
        assert pow_int(sq, e / 2) == sq * pow_int(sq, e / 2 - 1) by {};
        mul_le_nonneg(sq, sq, 1, pow_int(sq, e / 2 - 1));
        let q = pow_int(sq, e / 2);
        assert q >= -lo + 1 by {};
        let k = if e % 2 == 0 {
            acc
        } else {
            mul_nz(acc, base);
            acc * base
        };
        let ak = if k < 0 {
            -k
        } else {
            k
        };
        assert ak >= 1 by {};
        mul_le_nonneg(1, ak, -lo + 1, q);
        if k < 0 {
            assert -k * q == -(k * q) by {};
        }
    }
}

pub(package) const fn ilog10_u64(x: u64) u32
    requires x > 0
    ensures |r| r <= 19 && pow_int(10, r as int) <= x as int && x as int < pow_int(10, r as int + 1)
{
    let lz = x.leading_zeros();
    let k = (64 - lz) as u32;
    shr_eq_one_pow2(x, k - 1);
    let t = k * 1233 >> 12;
    assert t as int == k as int * 1233 / 4096 by {};
    ilog10_est_hi(k as int, t as int);
    let p = pow10_u64(t);
    assert pow_int(10, 0) == 1 by {};
    if x < p {
        ilog10_est_lo(k as int, t as int);
        assert pow_int(10, (t - 1) as int) == pow_int(10, t as int - 1) by {};
        assert pow_int(10, (t - 1) as int + 1) == pow_int(10, t as int) by {};
        return t - 1;
    }
    return t;
}

lemma ilog_step(x: int, b: int, n: int, r: int)
    requires 1 <= x && x <= 18446744073709551615 && b >= 2 && 0 <= n && r >= b
    requires pow_int(b, n) * r <= x && x < pow_int(b, n) * (r + 1)
    ensures n + 1 < 64 && 1 <= r / b && r / b < r
    ensures pow_int(b, n + 1) * (r / b) <= x && x < pow_int(b, n + 1) * (r / b + 1)
{
    let q = r / b;
    let p = pow_int(b, n);
    let p1 = pow_int(b, n + 1);
    pow_int_pos(b, n);
    pow_int_pos(b, n + 1);
    assert p1 == b * p by {};
    assert q >= 1 && q < r && b * q <= r && r + 1 <= b * (q + 1) by {};
    mul_le_nonneg(p, p, b * q, r);
    mul_le_nonneg(p, p, r + 1, b * (q + 1));
    assert p1 * q == p * (b * q) by {};
    assert p1 * (q + 1) == p * (b * (q + 1)) by {};
    pow_int_mono_base(2, b, n + 1);
    pow_int_2_64();
    mul_le_nonneg(p1, p1, 1, q);
    pow_int_2_gt(n + 1, 64);
}

pub(package) const fn ilog_u64(x: u64, b: u64) u32
    requires x > 0 && b >= 2
    ensures |r| r < 64 && pow_int(b as int, r as int) <= x as int && x as int < pow_int(b as int, r as int + 1)
{
    let mut n: u32 = 0;
    let mut r = x;
    while r >= b
        invariant r >= 1
        invariant n < 64
        invariant pow_int(b as int, n as int) * r as int <= x as int
        invariant x as int < pow_int(b as int, n as int) * (r as int + 1)
        decreases r
    {
        ilog_step(x as int, b as int, n as int, r as int);
        r /= b;
        n += 1;
    }
    pow_int_pos(b as int, n as int);
    assert pow_int(b as int, n as int + 1) == b as int * pow_int(b as int, n as int) by {};
    return n;
}

pub(package) spec fn isqrt_search(x: int, lo: int, hi: int) int
    requires 0 <= lo && lo < hi
    requires lo * lo <= x && x < hi * hi
    ensures |r| lo <= r && r < hi && r * r <= x && x < (r + 1) * (r + 1)
    decreases hi - lo
{
    if hi - lo == 1 {
        assert lo + 1 == hi by {};
        assert (lo + 1) * (lo + 1) == hi * hi by {};
        return lo;
    }
    let mid = lo + (hi - lo) / 2;
    if mid * mid <= x {
        return isqrt_search(x, mid, hi);
    }
    return isqrt_search(x, lo, mid);
}

pub(package) lemma isqrt_lt_bound(r: int, x: int, hi: int)
    requires 0 <= r && 0 <= hi && r * r <= x && x < hi * hi
    ensures r < hi
{
    if r >= hi {
        assert r * r - hi * hi == (r - hi) * (r + hi) by {};
    }
}

lemma itof_mul_exact_u64(a: u64, b: u64)
    requires a < 4294967296 && b < 4294967296
    ensures a as f64 * b as f64 == (a * b) as f64
{}

lemma itof_add_exact_u64(a: u64, b: u64)
    requires a < 4294967296 && b < 4294967296
    ensures a as f64 + b as f64 == (a + b) as f64
{}

pub(package) lemma u64_sq_exact(r: u64)
    requires r <= 4294967295
    ensures (r * r) as int == r as int * r as int
{}

pub(package) lemma ftoi_bracket_le_u64(y: f64, s: u64)
    requires s <= 4294967295
    requires s as f64 <= y && y <= (s + 1) as f64
    ensures s <= unsafe y.to_int_unchecked::<u64>() && unsafe y.to_int_unchecked::<u64>() <= s + 1
{}

pub(package) lemma ftoi_bracket_u32(y: f64, s: u64)
    requires s <= 65535
    requires s as f64 <= y && y < (s + 1) as f64
    ensures unsafe y.to_int_unchecked::<u32>() == s as u32
{}

lemma f64_add_one_gt_next(a: f64)
    requires 1.0 <= a && a <= 4294967295.0
    ensures a.to_bits() + 1 < (a + 1.0).to_bits()
{}

lemma f64_le_bits(a: f64, b: f64)
    requires a > 0.0 && a <= b && !b.is_nan()
    ensures a.to_bits() <= b.to_bits()
{}

pub(package) lemma u64_sqrt_bounds(x: u64, su: u64)
    requires su <= 4294967295
    requires su as int * su as int <= x as int && x as int < (su as int + 1) * (su as int + 1)
    ensures su as f64 <= (x as f64).sqrt() && (x as f64).sqrt() <= (su + 1) as f64
{
    let y = (x as f64).sqrt();
    let lo: u64 = su * su;
    assert lo as int == su as int * su as int by {};
    assert lo <= x by {};
    itof_mul_exact_u64(su, su);
    assert su as f64 * su as f64 <= x as f64 by {};
    assert su >= 1 ==> (su as f64 * su as f64).is_normal() by {};
    assert su as f64 <= y by {};
    if su < 4294967295 {
        let su1: u64 = su + 1;
        let hi: u64 = su1 * su1;
        assert hi as int == (su as int + 1) * (su as int + 1) by {};
        assert x <= hi by {};
        itof_mul_exact_u64(su1, su1);
        assert (su1 as f64 * su1 as f64).is_normal() by {};
        assert y <= su1 as f64 by {};
    } else {
        assert x as f64 <= 18446744073709551616.0 by {};
        assert 4294967296.0 * 4294967296.0 == 18446744073709551616.0 by {};
        assert y <= 4294967296.0 by {};
        assert (su + 1) as f64 == 4294967296.0 by {};
    }
}

pub(package) lemma u64_isqrt_exact(x: u64, su: u64, r: u64)
    requires su <= 4294967295 && su <= r && r <= su + 1
    requires su as int * su as int <= x as int && x as int < (su as int + 1) * (su as int + 1)
    requires r <= 4294967295 && r * r <= x
    ensures r == su
{
    if r != su {
        assert r == su + 1 by {};
        u64_sq_exact(r);
        assert r as int == su as int + 1 by {};
        assert (r * r) as int == (su as int + 1) * (su as int + 1) by {};
    }
}

pub(package) lemma u32_sqrt_bounds(x: u32, su: u64)
    requires su <= 65535
    requires su as int * su as int <= x as int && x as int < (su as int + 1) * (su as int + 1)
    ensures su as f64 <= (x as f64).sqrt() && (x as f64).sqrt() < (su + 1) as f64
{
    if x == 0 {
        if su >= 1 {
            assert (su as int - 1) * (su as int + 1) == su as int * su as int - 1 by {};
            assert (su as int - 1) * (su as int + 1) >= 0 by {};
        }
        assert su == 0 && x as f64 == 0.0 && (x as f64).sqrt() == 0.0 by {};
    } else {
        u64_sqrt_bounds(x, su);
        let y = (x as f64).sqrt();
        let q = y * y;
        let su1: u64 = su + 1;
        let hi: u64 = su1 * su1;
        assert hi as int == (su as int + 1) * (su as int + 1) by {};
        assert x as u64 + 1 <= hi by {};
        assert 1.0 <= x as f64 && x as f64 <= 4294967295.0 by {};
        assert (x as f64).is_normal() && x as f64 > 0.0 by {};
        f64_add_one_gt_next(x as f64);
        itof_add_exact_u64(x, 1);
        assert (x as f64).to_bits() + 1 < ((x as u64 + 1) as f64).to_bits() by {};
        assert q.to_bits() <= (x as f64).to_bits() + 1 by {};
        itof_mul_exact_u64(su1, su1);
        if y >= su1 as f64 {
            assert q >= su1 as f64 * su1 as f64 by {};
            assert q >= hi as f64 by {};
            f64_le_bits(hi as f64, q);
            f64_le_bits((x as u64 + 1) as f64, hi as f64);
        }
    }
}

extend i8 as Eq {
    pub const fn eq(self: &i8, other: &i8) bool {
        return *self == *other;
    }
}
extend i8 as Ord {
    pub const fn cmp(self: &i8, other: &i8) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend i8 as Hash {
    spec fn hash_chunks(self: &i8) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64((*self) as u64));
    }

    lemma hash_equiv(a: &i8, b: &i8) {}

    pub const fn hash_into<H: Hasher>(self: &i8, h: &mut H) {
        after_one(&*h, le_u64((*self) as u64));
        h.write_u64((*self) as u64);
    }
}
extend i8 as Clone {
    pub const fn clone(self: &i8) i8 {
        return *self;
    }
}
extend i8 as Default {
    pub const fn default() i8 {
        return 0;
    }
}
extend i8 as Free {
    pub fn free(self: &mut i8) {}
}

extend i16 as Eq {
    pub const fn eq(self: &i16, other: &i16) bool {
        return *self == *other;
    }
}
extend i16 as Ord {
    pub const fn cmp(self: &i16, other: &i16) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend i16 as Hash {
    spec fn hash_chunks(self: &i16) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64((*self) as u64));
    }

    lemma hash_equiv(a: &i16, b: &i16) {}

    pub const fn hash_into<H: Hasher>(self: &i16, h: &mut H) {
        after_one(&*h, le_u64((*self) as u64));
        h.write_u64((*self) as u64);
    }
}
extend i16 as Clone {
    pub const fn clone(self: &i16) i16 {
        return *self;
    }
}
extend i16 as Default {
    pub const fn default() i16 {
        return 0;
    }
}
extend i16 as Free {
    pub fn free(self: &mut i16) {}
}

extend i32 as Eq {
    pub const fn eq(self: &i32, other: &i32) bool {
        return *self == *other;
    }
}
extend i32 as Ord {
    pub const fn cmp(self: &i32, other: &i32) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend i32 as Hash {
    spec fn hash_chunks(self: &i32) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64((*self) as u64));
    }

    lemma hash_equiv(a: &i32, b: &i32) {}

    pub const fn hash_into<H: Hasher>(self: &i32, h: &mut H) {
        after_one(&*h, le_u64((*self) as u64));
        h.write_u64((*self) as u64);
    }
}
extend i32 as Clone {
    pub const fn clone(self: &i32) i32 {
        return *self;
    }
}
extend i32 as Default {
    pub const fn default() i32 {
        return 0;
    }
}
extend i32 as Free {
    pub fn free(self: &mut i32) {}
}

extend i64 as Eq {
    pub const fn eq(self: &i64, other: &i64) bool {
        return *self == *other;
    }
}
extend i64 as Ord {
    pub const fn cmp(self: &i64, other: &i64) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend i64 as Hash {
    spec fn hash_chunks(self: &i64) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64((*self) as u64));
    }

    lemma hash_equiv(a: &i64, b: &i64) {}

    pub const fn hash_into<H: Hasher>(self: &i64, h: &mut H) {
        after_one(&*h, le_u64((*self) as u64));
        h.write_u64((*self) as u64);
    }
}
extend i64 as Clone {
    pub const fn clone(self: &i64) i64 {
        return *self;
    }
}
extend i64 as Default {
    pub const fn default() i64 {
        return 0;
    }
}
extend i64 as Free {
    pub fn free(self: &mut i64) {}
}

extend isize as Eq {
    pub const fn eq(self: &isize, other: &isize) bool {
        return *self == *other;
    }
}
extend isize as Ord {
    pub const fn cmp(self: &isize, other: &isize) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend isize as Hash {
    spec fn hash_chunks(self: &isize) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64((*self) as u64));
    }

    lemma hash_equiv(a: &isize, b: &isize) {}

    pub const fn hash_into<H: Hasher>(self: &isize, h: &mut H) {
        after_one(&*h, le_u64((*self) as u64));
        h.write_u64((*self) as u64);
    }
}
extend isize as Clone {
    pub const fn clone(self: &isize) isize {
        return *self;
    }
}
extend isize as Default {
    pub const fn default() isize {
        return 0;
    }
}
extend isize as Free {
    pub fn free(self: &mut isize) {}
}

extend u8 as Eq {
    pub const fn eq(self: &u8, other: &u8) bool {
        return *self == *other;
    }
}
extend u8 as Ord {
    pub const fn cmp(self: &u8, other: &u8) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend u8 as Hash {
    spec fn hash_chunks(self: &u8) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(*self));
    }

    lemma hash_equiv(a: &u8, b: &u8) {}

    pub const fn hash_into<H: Hasher>(self: &u8, h: &mut H) {
        after_one(&*h, le_u64(*self));
        h.write_u64(*self);
    }
}
extend u8 as Clone {
    pub const fn clone(self: &u8) u8 {
        return *self;
    }
}
extend u8 as Default {
    pub const fn default() u8 {
        return 0;
    }
}
extend u8 as Free {
    pub fn free(self: &mut u8) {}
}

extend u16 as Eq {
    pub const fn eq(self: &u16, other: &u16) bool {
        return *self == *other;
    }
}
extend u16 as Ord {
    pub const fn cmp(self: &u16, other: &u16) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend u16 as Hash {
    spec fn hash_chunks(self: &u16) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(*self));
    }

    lemma hash_equiv(a: &u16, b: &u16) {}

    pub const fn hash_into<H: Hasher>(self: &u16, h: &mut H) {
        after_one(&*h, le_u64(*self));
        h.write_u64(*self);
    }
}
extend u16 as Clone {
    pub const fn clone(self: &u16) u16 {
        return *self;
    }
}
extend u16 as Default {
    pub const fn default() u16 {
        return 0;
    }
}
extend u16 as Free {
    pub fn free(self: &mut u16) {}
}

extend u32 as Eq {
    pub const fn eq(self: &u32, other: &u32) bool {
        return *self == *other;
    }
}
extend u32 as Ord {
    pub const fn cmp(self: &u32, other: &u32) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend u32 as Hash {
    spec fn hash_chunks(self: &u32) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(*self));
    }

    lemma hash_equiv(a: &u32, b: &u32) {}

    pub const fn hash_into<H: Hasher>(self: &u32, h: &mut H) {
        after_one(&*h, le_u64(*self));
        h.write_u64(*self);
    }
}
extend u32 as Clone {
    pub const fn clone(self: &u32) u32 {
        return *self;
    }
}
extend u32 as Default {
    pub const fn default() u32 {
        return 0;
    }
}
extend u32 as Free {
    pub fn free(self: &mut u32) {}
}
// Explicit `Copy` conformance required by the bootstrap compiler for `T: Copy` bounds (e.g. `SplitVec<u32>`).
extend u32 as Copy {}

extend u64 as Eq {
    pub const fn eq(self: &u64, other: &u64) bool {
        return *self == *other;
    }
}
extend u64 as Ord {
    pub const fn cmp(self: &u64, other: &u64) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend u64 as Hash {
    spec fn hash_chunks(self: &u64) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(*self));
    }

    lemma hash_equiv(a: &u64, b: &u64) {}

    pub const fn hash_into<H: Hasher>(self: &u64, h: &mut H) {
        after_one(&*h, le_u64(*self));
        h.write_u64(*self);
    }
}
extend u64 as Clone {
    pub const fn clone(self: &u64) u64 {
        return *self;
    }
}
extend u64 as Default {
    pub const fn default() u64 {
        return 0;
    }
}
extend u64 as Free {
    pub fn free(self: &mut u64) {}
}

extend usize as Eq {
    pub const fn eq(self: &usize, other: &usize) bool {
        return *self == *other;
    }
}
extend usize as Ord {
    pub const fn cmp(self: &usize, other: &usize) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend usize as Hash {
    spec fn hash_chunks(self: &usize) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64((*self) as u64));
    }

    lemma hash_equiv(a: &usize, b: &usize) {}

    pub const fn hash_into<H: Hasher>(self: &usize, h: &mut H) {
        after_one(&*h, le_u64((*self) as u64));
        h.write_u64((*self) as u64);
    }
}
extend usize as Clone {
    pub const fn clone(self: &usize) usize {
        return *self;
    }
}
extend usize as Default {
    pub const fn default() usize {
        return 0;
    }
}
extend usize as Free {
    pub fn free(self: &mut usize) {}
}

extend char as Eq {
    pub const fn eq(self: &char, other: &char) bool {
        return *self == *other;
    }
}
extend char as Ord {
    pub const fn cmp(self: &char, other: &char) i32 {
        if *self < *other {
            return -1;
        }
        if *self > *other {
            return 1;
        }
        return 0;
    }
}
extend char as Hash {
    spec fn hash_chunks(self: &char) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64((*self) as u64));
    }

    lemma hash_equiv(a: &char, b: &char) {}

    pub const fn hash_into<H: Hasher>(self: &char, h: &mut H) {
        after_one(&*h, le_u64((*self) as u64));
        h.write_u64((*self) as u64);
    }
}
extend char as Clone {
    pub const fn clone(self: &char) char {
        return *self;
    }
}
extend char as Default {
    pub const fn default() char {
        return 0 as char;
    }
}
extend char as Free {
    pub fn free(self: &mut char) {}
}

extend bool as Eq {
    pub const fn eq(self: &bool, other: &bool) bool {
        return *self == *other;
    }
}
extend bool as Ord {
    pub const fn cmp(self: &bool, other: &bool) i32 {
        if !*self && *other {
            return -1;
        }
        if *self && !*other {
            return 1;
        }
        return 0;
    }
}
extend bool as Hash {
    spec fn hash_chunks(self: &bool) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64((*self) as u64));
    }

    lemma hash_equiv(a: &bool, b: &bool) {}

    pub const fn hash_into<H: Hasher>(self: &bool, h: &mut H) {
        after_one(&*h, le_u64((*self) as u64));
        h.write_u64((*self) as u64);
    }
}
extend bool as Clone {
    pub const fn clone(self: &bool) bool {
        return *self;
    }
}
extend bool as Default {
    pub const fn default() bool {
        return false;
    }
}
extend bool as Free {
    pub fn free(self: &mut bool) {}
}

// Bit-cast overlay between IEEE-754 `f32` and its raw `u32` representation for total-order keys.
union F32Bits {
    pub u: u32,
    pub f: f32,
}

// Bit-cast overlay between IEEE-754 `f64` and its raw `u64` representation for total-order keys.
union F64Bits {
    pub u: u64,
    pub f: f64,
}

const fn f32_total_key(x: f32) u32 {
    let b = x.to_bits();
    if b >> 31 != 0 {
        return b ^ 0xFFFF_FFFFu32;
    }
    return b ^ 0x8000_0000u32;
}

const fn f64_total_key(x: f64) u64 {
    let b = x.to_bits();
    if b >> 63 != 0 {
        return b ^ 0xFFFF_FFFF_FFFF_FFFFu64;
    }
    return b ^ 0x8000_0000_0000_0000u64;
}

extend f32 as Eq {
    spec fn equiv(self: &f32, other: &f32) bool {
        return f32_total_key(*self) == f32_total_key(*other);
    }

    pub const fn eq(self: &f32, other: &f32) bool {
        return f32_total_key(*self) == f32_total_key(*other);
    }

    pub const fn ne(self: &f32, other: &f32) bool {
        return f32_total_key(*self) != f32_total_key(*other);
    }

    lemma equiv_refl(a: &f32) {}

    lemma equiv_sym(a: &f32, b: &f32) {}

    lemma equiv_trans(a: &f32, b: &f32, c: &f32) {}
}
extend f32 as Ord {
    spec fn less(self: &f32, other: &f32) bool {
        return f32_total_key(*self) < f32_total_key(*other);
    }

    pub const fn cmp(self: &f32, other: &f32) i32 {
        let a = f32_total_key(*self);
        let b = f32_total_key(*other);
        if a < b {
            return -1;
        }
        if a > b {
            return 1;
        }
        return 0;
    }

    lemma less_irrefl(a: &f32) {}

    lemma less_trans(a: &f32, b: &f32, c: &f32) {}

    lemma less_total(a: &f32, b: &f32) {}

    lemma less_equiv(a: &f32, b: &f32, c: &f32) {}
}
extend f32 as Hash {
    spec fn hash_chunks(self: &f32) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(f32_total_key(*self)));
    }

    lemma hash_equiv(a: &f32, b: &f32) {}

    pub const fn hash_into<H: Hasher>(self: &f32, h: &mut H) {
        after_one(&*h, le_u64(f32_total_key(*self)));
        h.write_u64(f32_total_key(*self));
    }
}
extend f32 as Clone {
    pub const fn clone(self: &f32) f32 {
        return *self;
    }
}
extend f32 as Default {
    pub const fn default() f32 {
        return 0.0;
    }
}
extend f32 as Free {
    pub fn free(self: &mut f32) {}
}

extend f64 as Eq {
    spec fn equiv(self: &f64, other: &f64) bool {
        return f64_total_key(*self) == f64_total_key(*other);
    }

    pub const fn eq(self: &f64, other: &f64) bool {
        return f64_total_key(*self) == f64_total_key(*other);
    }

    pub const fn ne(self: &f64, other: &f64) bool {
        return f64_total_key(*self) != f64_total_key(*other);
    }

    lemma equiv_refl(a: &f64) {}

    lemma equiv_sym(a: &f64, b: &f64) {}

    lemma equiv_trans(a: &f64, b: &f64, c: &f64) {}
}
extend f64 as Ord {
    spec fn less(self: &f64, other: &f64) bool {
        return f64_total_key(*self) < f64_total_key(*other);
    }

    pub const fn cmp(self: &f64, other: &f64) i32 {
        let a = f64_total_key(*self);
        let b = f64_total_key(*other);
        if a < b {
            return -1;
        }
        if a > b {
            return 1;
        }
        return 0;
    }

    lemma less_irrefl(a: &f64) {}

    lemma less_trans(a: &f64, b: &f64, c: &f64) {}

    lemma less_total(a: &f64, b: &f64) {}

    lemma less_equiv(a: &f64, b: &f64, c: &f64) {}
}
extend f64 as Hash {
    spec fn hash_chunks(self: &f64) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(f64_total_key(*self)));
    }

    lemma hash_equiv(a: &f64, b: &f64) {}

    pub const fn hash_into<H: Hasher>(self: &f64, h: &mut H) {
        after_one(&*h, le_u64(f64_total_key(*self)));
        h.write_u64(f64_total_key(*self));
    }
}
extend f64 as Clone {
    pub const fn clone(self: &f64) f64 {
        return *self;
    }
}
extend f64 as Default {
    pub const fn default() f64 {
        return 0.0;
    }
}
extend f64 as Free {
    pub fn free(self: &mut f64) {}
}

extend c32 as Clone {
    pub const fn clone(self: &c32) c32 {
        return *self;
    }
}
extend c32 as Default {
    pub const fn default() c32 {
        return 0.0;
    }
}
extend c32 as Free {
    pub fn free(self: &mut c32) {}
}

extend c64 as Clone {
    pub const fn clone(self: &c64) c64 {
        return *self;
    }
}
extend c64 as Default {
    pub const fn default() c64 {
        return 0.0;
    }
}
extend c64 as Free {
    pub fn free(self: &mut c64) {}
}

extend i8 {
    /// Smallest representable `i8` value.
    pub const MIN: i8 = -128;
    /// Largest representable `i8` value.
    pub const MAX: i8 = 127;
    /// Bit width of `i8` (8).
    pub const BITS: u32 = 8;
    /// Counts trailing zero bits (`i8::BITS` for `0`).
    pub const fn trailing_zeros(self: i8) usize {
        return (self as u8).trailing_zeros();
    }
    /// Counts leading zero bits (`i8::BITS` for `0`).
    pub const fn leading_zeros(self: i8) usize {
        return (self as u8).leading_zeros();
    }
    /// Counts set (`1`) bits in the two's-complement representation.
    pub const fn count_ones(self: i8) usize {
        return (self as u8).count_ones();
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: i8, other: i8) i8 {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: i8, rhs: i8) i8 {
        return (unsafe sc_wadd64(self as u64, rhs as u64)) as i8;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: i8, rhs: i8) i8 {
        return (unsafe sc_wsub64(self as u64, rhs as u64)) as i8;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: i8, rhs: i8) i8 {
        return (unsafe sc_wmul64(self as u64, rhs as u64)) as i8;
    }
    /// Two's-complement negation modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_neg(self: i8) i8 {
        return (unsafe sc_wsub64(0, self as u64)) as i8;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: i8, n: u32) i8 {
        return (unsafe sc_wshl64(self as u64, n & 7)) as i8;
    }
    /// Arithmetic right shift by `n % BITS`.
    pub const fn wrapping_shr(self: i8, n: u32) i8 {
        return (unsafe sc_wsar64(self, n & 7)) as i8;
    }
    /// Addition clamped to `[MIN, MAX]`.
    pub const fn saturating_add(self: i8, rhs: i8) i8
        ensures |r| self as int + rhs as int < i8::MIN as int ==> r == i8::MIN
        ensures |r| self as int + rhs as int > i8::MAX as int ==> r == i8::MAX
        ensures |r| i8::MIN as int <= self as int + rhs as int && self as int + rhs as int <= i8::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if !o {
            return r;
        }
        if rhs < 0 {
            return i8::MIN;
        }
        return i8::MAX;
    }
    /// Subtraction clamped to `[MIN, MAX]`.
    pub const fn saturating_sub(self: i8, rhs: i8) i8
        ensures |r| self as int - rhs as int < i8::MIN as int ==> r == i8::MIN
        ensures |r| self as int - rhs as int > i8::MAX as int ==> r == i8::MAX
        ensures |r| i8::MIN as int <= self as int - rhs as int && self as int - rhs as int <= i8::MAX as int ==> r as int == self as int - rhs as int
    {
        let (r, o) = self.overflowing_sub(rhs);
        if !o {
            return r;
        }
        if rhs > 0 {
            return i8::MIN;
        }
        return i8::MAX;
    }
    /// Multiplication clamped to `[MIN, MAX]`.
    pub const fn saturating_mul(self: i8, rhs: i8) i8
        ensures |r| self as int * rhs as int < i8::MIN as int ==> r == i8::MIN
        ensures |r| self as int * rhs as int > i8::MAX as int ==> r == i8::MAX
        ensures |r| i8::MIN as int <= self as int * rhs as int && self as int * rhs as int <= i8::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if !o {
            return r;
        }
        if self < 0 != rhs < 0 {
            return i8::MIN;
        }
        return i8::MAX;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: i8, n: u32) i8 {
        return (self as u8).rotate_left(n) as i8;
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: i8, n: u32) i8 {
        return (self as u8).rotate_right(n) as i8;
    }
}

extend i16 {
    /// Smallest representable `i16` value.
    pub const MIN: i16 = -32768;
    /// Largest representable `i16` value.
    pub const MAX: i16 = 32767;
    /// Bit width of `i16` (16).
    pub const BITS: u32 = 16;
    /// Counts trailing zero bits (`i16::BITS` for `0`).
    pub const fn trailing_zeros(self: i16) usize {
        return (self as u16).trailing_zeros();
    }
    /// Counts leading zero bits (`i16::BITS` for `0`).
    pub const fn leading_zeros(self: i16) usize {
        return (self as u16).leading_zeros();
    }
    /// Counts set (`1`) bits in the two's-complement representation.
    pub const fn count_ones(self: i16) usize {
        return (self as u16).count_ones();
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: i16, other: i16) i16 {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: i16, rhs: i16) i16 {
        return (unsafe sc_wadd64(self as u64, rhs as u64)) as i16;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: i16, rhs: i16) i16 {
        return (unsafe sc_wsub64(self as u64, rhs as u64)) as i16;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: i16, rhs: i16) i16 {
        return (unsafe sc_wmul64(self as u64, rhs as u64)) as i16;
    }
    /// Two's-complement negation modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_neg(self: i16) i16 {
        return (unsafe sc_wsub64(0, self as u64)) as i16;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: i16, n: u32) i16 {
        return (unsafe sc_wshl64(self as u64, n & 15)) as i16;
    }
    /// Arithmetic right shift by `n % BITS`.
    pub const fn wrapping_shr(self: i16, n: u32) i16 {
        return (unsafe sc_wsar64(self, n & 15)) as i16;
    }
    /// Addition clamped to `[MIN, MAX]`.
    pub const fn saturating_add(self: i16, rhs: i16) i16
        ensures |r| self as int + rhs as int < i16::MIN as int ==> r == i16::MIN
        ensures |r| self as int + rhs as int > i16::MAX as int ==> r == i16::MAX
        ensures |r| i16::MIN as int <= self as int + rhs as int && self as int + rhs as int <= i16::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if !o {
            return r;
        }
        if rhs < 0 {
            return i16::MIN;
        }
        return i16::MAX;
    }
    /// Subtraction clamped to `[MIN, MAX]`.
    pub const fn saturating_sub(self: i16, rhs: i16) i16
        ensures |r| self as int - rhs as int < i16::MIN as int ==> r == i16::MIN
        ensures |r| self as int - rhs as int > i16::MAX as int ==> r == i16::MAX
        ensures |r| i16::MIN as int <= self as int - rhs as int && self as int - rhs as int <= i16::MAX as int ==> r as int == self as int - rhs as int
    {
        let (r, o) = self.overflowing_sub(rhs);
        if !o {
            return r;
        }
        if rhs > 0 {
            return i16::MIN;
        }
        return i16::MAX;
    }
    /// Multiplication clamped to `[MIN, MAX]`.
    pub const fn saturating_mul(self: i16, rhs: i16) i16
        ensures |r| self as int * rhs as int < i16::MIN as int ==> r == i16::MIN
        ensures |r| self as int * rhs as int > i16::MAX as int ==> r == i16::MAX
        ensures |r| i16::MIN as int <= self as int * rhs as int && self as int * rhs as int <= i16::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if !o {
            return r;
        }
        if self < 0 != rhs < 0 {
            return i16::MIN;
        }
        return i16::MAX;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: i16, n: u32) i16 {
        return (self as u16).rotate_left(n) as i16;
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: i16, n: u32) i16 {
        return (self as u16).rotate_right(n) as i16;
    }
}

extend i32 {
    /// Smallest representable `i32` value.
    pub const MIN: i32 = -2147483648;
    /// Largest representable `i32` value.
    pub const MAX: i32 = 2147483647;
    /// Bit width of `i32` (32).
    pub const BITS: u32 = 32;
    /// Counts trailing zero bits (`i32::BITS` for `0`).
    pub const fn trailing_zeros(self: i32) usize {
        return (self as u32).trailing_zeros();
    }
    /// Counts leading zero bits (`i32::BITS` for `0`).
    pub const fn leading_zeros(self: i32) usize {
        return (self as u32).leading_zeros();
    }
    /// Counts set (`1`) bits in the two's-complement representation.
    pub const fn count_ones(self: i32) usize {
        return (self as u32).count_ones();
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: i32, other: i32) i32 {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: i32, rhs: i32) i32 {
        return (unsafe sc_wadd64(self as u64, rhs as u64)) as i32;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: i32, rhs: i32) i32 {
        return (unsafe sc_wsub64(self as u64, rhs as u64)) as i32;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: i32, rhs: i32) i32 {
        return (unsafe sc_wmul64(self as u64, rhs as u64)) as i32;
    }
    /// Two's-complement negation modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_neg(self: i32) i32 {
        return (unsafe sc_wsub64(0, self as u64)) as i32;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: i32, n: u32) i32 {
        return (unsafe sc_wshl64(self as u64, n & 31)) as i32;
    }
    /// Arithmetic right shift by `n % BITS`.
    pub const fn wrapping_shr(self: i32, n: u32) i32 {
        return (unsafe sc_wsar64(self, n & 31)) as i32;
    }
    /// Addition clamped to `[MIN, MAX]`.
    pub const fn saturating_add(self: i32, rhs: i32) i32
        ensures |r| self as int + rhs as int < i32::MIN as int ==> r == i32::MIN
        ensures |r| self as int + rhs as int > i32::MAX as int ==> r == i32::MAX
        ensures |r| i32::MIN as int <= self as int + rhs as int && self as int + rhs as int <= i32::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if !o {
            return r;
        }
        if rhs < 0 {
            return i32::MIN;
        }
        return i32::MAX;
    }
    /// Subtraction clamped to `[MIN, MAX]`.
    pub const fn saturating_sub(self: i32, rhs: i32) i32
        ensures |r| self as int - rhs as int < i32::MIN as int ==> r == i32::MIN
        ensures |r| self as int - rhs as int > i32::MAX as int ==> r == i32::MAX
        ensures |r| i32::MIN as int <= self as int - rhs as int && self as int - rhs as int <= i32::MAX as int ==> r as int == self as int - rhs as int
    {
        let (r, o) = self.overflowing_sub(rhs);
        if !o {
            return r;
        }
        if rhs > 0 {
            return i32::MIN;
        }
        return i32::MAX;
    }
    /// Multiplication clamped to `[MIN, MAX]`.
    pub const fn saturating_mul(self: i32, rhs: i32) i32
        ensures |r| self as int * rhs as int < i32::MIN as int ==> r == i32::MIN
        ensures |r| self as int * rhs as int > i32::MAX as int ==> r == i32::MAX
        ensures |r| i32::MIN as int <= self as int * rhs as int && self as int * rhs as int <= i32::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if !o {
            return r;
        }
        if self < 0 != rhs < 0 {
            return i32::MIN;
        }
        return i32::MAX;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: i32, n: u32) i32 {
        return (self as u32).rotate_left(n) as i32;
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: i32, n: u32) i32 {
        return (self as u32).rotate_right(n) as i32;
    }
}

extend i64 {
    /// Smallest representable `i64` value.
    pub const MIN: i64 = -9223372036854775808;
    /// Largest representable `i64` value.
    pub const MAX: i64 = 9223372036854775807;
    /// Bit width of `i64` (64).
    pub const BITS: u32 = 64;
    /// Counts trailing zero bits (`i64::BITS` for `0`).
    pub const fn trailing_zeros(self: i64) usize {
        return (self as u64).trailing_zeros();
    }
    /// Counts leading zero bits (`i64::BITS` for `0`).
    pub const fn leading_zeros(self: i64) usize {
        return (self as u64).leading_zeros();
    }
    /// Counts set (`1`) bits in the two's-complement representation.
    pub const fn count_ones(self: i64) usize {
        return (self as u64).count_ones();
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: i64, other: i64) i64 {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: i64, rhs: i64) i64 {
        return (unsafe sc_wadd64(self as u64, rhs as u64)) as i64;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: i64, rhs: i64) i64 {
        return (unsafe sc_wsub64(self as u64, rhs as u64)) as i64;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: i64, rhs: i64) i64 {
        return (unsafe sc_wmul64(self as u64, rhs as u64)) as i64;
    }
    /// Two's-complement negation modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_neg(self: i64) i64 {
        return (unsafe sc_wsub64(0, self as u64)) as i64;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: i64, n: u32) i64 {
        return (unsafe sc_wshl64(self as u64, n & 63)) as i64;
    }
    /// Arithmetic right shift by `n % BITS`.
    pub const fn wrapping_shr(self: i64, n: u32) i64 {
        return unsafe sc_wsar64(self, n & 63);
    }
    /// Addition clamped to `[MIN, MAX]`.
    pub const fn saturating_add(self: i64, rhs: i64) i64
        ensures |r| self as int + rhs as int < i64::MIN as int ==> r == i64::MIN
        ensures |r| self as int + rhs as int > i64::MAX as int ==> r == i64::MAX
        ensures |r| i64::MIN as int <= self as int + rhs as int && self as int + rhs as int <= i64::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if !o {
            return r;
        }
        if rhs < 0 {
            return i64::MIN;
        }
        return i64::MAX;
    }
    /// Subtraction clamped to `[MIN, MAX]`.
    pub const fn saturating_sub(self: i64, rhs: i64) i64
        ensures |r| self as int - rhs as int < i64::MIN as int ==> r == i64::MIN
        ensures |r| self as int - rhs as int > i64::MAX as int ==> r == i64::MAX
        ensures |r| i64::MIN as int <= self as int - rhs as int && self as int - rhs as int <= i64::MAX as int ==> r as int == self as int - rhs as int
    {
        let (r, o) = self.overflowing_sub(rhs);
        if !o {
            return r;
        }
        if rhs > 0 {
            return i64::MIN;
        }
        return i64::MAX;
    }
    /// Multiplication clamped to `[MIN, MAX]`.
    pub const fn saturating_mul(self: i64, rhs: i64) i64
        ensures |r| self as int * rhs as int < i64::MIN as int ==> r == i64::MIN
        ensures |r| self as int * rhs as int > i64::MAX as int ==> r == i64::MAX
        ensures |r| i64::MIN as int <= self as int * rhs as int && self as int * rhs as int <= i64::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if !o {
            return r;
        }
        if self < 0 != rhs < 0 {
            return i64::MIN;
        }
        return i64::MAX;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: i64, n: u32) i64 {
        return (self as u64).rotate_left(n) as i64;
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: i64, n: u32) i64 {
        return (self as u64).rotate_right(n) as i64;
    }
}

extend isize {
    /// Smallest representable `isize` value.
    pub const MIN: isize = -((~0usize >> 1) as isize) - 1;
    /// Largest representable `isize` value.
    pub const MAX: isize = (~0usize >> 1) as isize;
    /// Bit width of `isize` (pointer width).
    pub const BITS: u32 = usize::BITS;
    /// Counts trailing zero bits (`isize::BITS` for `0`).
    pub const fn trailing_zeros(self: isize) usize {
        return (self as usize).trailing_zeros();
    }
    /// Counts leading zero bits (`isize::BITS` for `0`).
    pub const fn leading_zeros(self: isize) usize {
        return (self as usize).leading_zeros();
    }
    /// Counts set (`1`) bits in the two's-complement representation.
    pub const fn count_ones(self: isize) usize {
        return (self as usize).count_ones();
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: isize, other: isize) isize {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: isize, rhs: isize) isize {
        return (unsafe sc_wadd64(self as u64, rhs as u64)) as isize;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: isize, rhs: isize) isize {
        return (unsafe sc_wsub64(self as u64, rhs as u64)) as isize;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: isize, rhs: isize) isize {
        return (unsafe sc_wmul64(self as u64, rhs as u64)) as isize;
    }
    /// Two's-complement negation modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_neg(self: isize) isize {
        return (unsafe sc_wsub64(0, self as u64)) as isize;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: isize, n: u32) isize
        panics if false
    {
        return (unsafe sc_wshl64(self as u64, n & sizeof(isize) as u32 * 8 - 1)) as isize;
    }
    /// Arithmetic right shift by `n % BITS`.
    pub const fn wrapping_shr(self: isize, n: u32) isize
        panics if false
    {
        return (unsafe sc_wsar64(self as i64, n & sizeof(isize) as u32 * 8 - 1)) as isize;
    }
    /// Addition clamped to `[MIN, MAX]`.
    pub const fn saturating_add(self: isize, rhs: isize) isize
        ensures |r| self as int + rhs as int < isize::MIN as int ==> r == isize::MIN
        ensures |r| self as int + rhs as int > isize::MAX as int ==> r == isize::MAX
        ensures |r| isize::MIN as int <= self as int + rhs as int && self as int + rhs as int <= isize::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if !o {
            return r;
        }
        if rhs < 0 {
            return isize::MIN;
        }
        return isize::MAX;
    }
    /// Subtraction clamped to `[MIN, MAX]`.
    pub const fn saturating_sub(self: isize, rhs: isize) isize
        ensures |r| self as int - rhs as int < isize::MIN as int ==> r == isize::MIN
        ensures |r| self as int - rhs as int > isize::MAX as int ==> r == isize::MAX
        ensures |r| isize::MIN as int <= self as int - rhs as int && self as int - rhs as int <= isize::MAX as int ==> r as int == self as int - rhs as int
    {
        let (r, o) = self.overflowing_sub(rhs);
        if !o {
            return r;
        }
        if rhs > 0 {
            return isize::MIN;
        }
        return isize::MAX;
    }
    /// Multiplication clamped to `[MIN, MAX]`.
    pub const fn saturating_mul(self: isize, rhs: isize) isize
        ensures |r| self as int * rhs as int < isize::MIN as int ==> r == isize::MIN
        ensures |r| self as int * rhs as int > isize::MAX as int ==> r == isize::MAX
        ensures |r| isize::MIN as int <= self as int * rhs as int && self as int * rhs as int <= isize::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if !o {
            return r;
        }
        if self < 0 != rhs < 0 {
            return isize::MIN;
        }
        return isize::MAX;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: isize, n: u32) isize {
        return (self as usize).rotate_left(n) as isize;
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: isize, n: u32) isize {
        return (self as usize).rotate_right(n) as isize;
    }
}

extend u8 {
    /// Smallest representable `u8` value (`0`).
    pub const MIN: u8 = 0;
    /// Largest representable `u8` value.
    pub const MAX: u8 = 255;
    /// Bit width of `u8` (8).
    pub const BITS: u32 = 8;
    /// Counts trailing zero bits (`u8::BITS` for `0`).
    pub const fn trailing_zeros(self: u8) usize {
        return (unsafe sc_ctz64(self as u64 | 1u64 << 8)) as usize;
    }
    /// Counts leading zero bits (`u8::BITS` for `0`).
    pub const fn leading_zeros(self: u8) usize {
        return (unsafe sc_clz64(self) - 56) as usize;
    }
    /// Counts set (`1`) bits.
    pub const fn count_ones(self: u8) usize {
        return (unsafe sc_popcount64(self)) as usize;
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: u8, other: u8) u8 {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: u8, rhs: u8) u8 {
        return (unsafe sc_wadd64(self, rhs)) as u8;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: u8, rhs: u8) u8 {
        return (unsafe sc_wsub64(self, rhs)) as u8;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: u8, rhs: u8) u8 {
        return (unsafe sc_wmul64(self, rhs)) as u8;
    }
    /// Two's-complement negation (`0 - self`) modulo `2^BITS`.
    pub const fn wrapping_neg(self: u8) u8 {
        return (unsafe sc_wsub64(0, self)) as u8;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: u8, n: u32) u8 {
        return (unsafe sc_wshl64(self, n & 7)) as u8;
    }
    /// Logical right shift by `n % BITS`.
    pub const fn wrapping_shr(self: u8, n: u32) u8 {
        return (unsafe sc_wshr64(self, n & 7)) as u8;
    }
    /// Addition clamped to `MAX`.
    pub const fn saturating_add(self: u8, rhs: u8) u8
        ensures |r| self as int + rhs as int > u8::MAX as int ==> r == u8::MAX
        ensures |r| self as int + rhs as int <= u8::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return u8::MAX;
        }
        return r;
    }
    /// Subtraction clamped to `0`.
    pub const fn saturating_sub(self: u8, rhs: u8) u8
        ensures |r| self < rhs ==> r == 0
        ensures |r| self >= rhs ==> r as int == self as int - rhs as int
    {
        if rhs > self {
            return 0;
        }
        return self.wrapping_sub(rhs);
    }
    /// Multiplication clamped to `MAX`.
    pub const fn saturating_mul(self: u8, rhs: u8) u8
        ensures |r| self as int * rhs as int > u8::MAX as int ==> r == u8::MAX
        ensures |r| self as int * rhs as int <= u8::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return u8::MAX;
        }
        return r;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: u8, n: u32) u8 {
        let k = (n & 7) as u8;
        return self << k | self >> (8 - k & 7);
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: u8, n: u32) u8 {
        let k = (n & 7) as u8;
        return self >> k | self << (8 - k & 7);
    }
}

extend u16 {
    /// Smallest representable `u16` value (`0`).
    pub const MIN: u16 = 0;
    /// Largest representable `u16` value.
    pub const MAX: u16 = 65535;
    /// Bit width of `u16` (16).
    pub const BITS: u32 = 16;
    /// Counts trailing zero bits (`u16::BITS` for `0`).
    pub const fn trailing_zeros(self: u16) usize {
        return (unsafe sc_ctz64(self as u64 | 1u64 << 16)) as usize;
    }
    /// Counts leading zero bits (`u16::BITS` for `0`).
    pub const fn leading_zeros(self: u16) usize {
        return (unsafe sc_clz64(self) - 48) as usize;
    }
    /// Counts set (`1`) bits.
    pub const fn count_ones(self: u16) usize {
        return (unsafe sc_popcount64(self)) as usize;
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: u16, other: u16) u16 {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: u16, rhs: u16) u16 {
        return (unsafe sc_wadd64(self, rhs)) as u16;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: u16, rhs: u16) u16 {
        return (unsafe sc_wsub64(self, rhs)) as u16;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: u16, rhs: u16) u16 {
        return (unsafe sc_wmul64(self, rhs)) as u16;
    }
    /// Two's-complement negation (`0 - self`) modulo `2^BITS`.
    pub const fn wrapping_neg(self: u16) u16 {
        return (unsafe sc_wsub64(0, self)) as u16;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: u16, n: u32) u16 {
        return (unsafe sc_wshl64(self, n & 15)) as u16;
    }
    /// Logical right shift by `n % BITS`.
    pub const fn wrapping_shr(self: u16, n: u32) u16 {
        return (unsafe sc_wshr64(self, n & 15)) as u16;
    }
    /// Addition clamped to `MAX`.
    pub const fn saturating_add(self: u16, rhs: u16) u16
        ensures |r| self as int + rhs as int > u16::MAX as int ==> r == u16::MAX
        ensures |r| self as int + rhs as int <= u16::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return u16::MAX;
        }
        return r;
    }
    /// Subtraction clamped to `0`.
    pub const fn saturating_sub(self: u16, rhs: u16) u16
        ensures |r| self < rhs ==> r == 0
        ensures |r| self >= rhs ==> r as int == self as int - rhs as int
    {
        if rhs > self {
            return 0;
        }
        return self.wrapping_sub(rhs);
    }
    /// Multiplication clamped to `MAX`.
    pub const fn saturating_mul(self: u16, rhs: u16) u16
        ensures |r| self as int * rhs as int > u16::MAX as int ==> r == u16::MAX
        ensures |r| self as int * rhs as int <= u16::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return u16::MAX;
        }
        return r;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: u16, n: u32) u16 {
        let k = (n & 15) as u16;
        return self << k | self >> (16 - k & 15);
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: u16, n: u32) u16 {
        let k = (n & 15) as u16;
        return self >> k | self << (16 - k & 15);
    }
}

extend u32 {
    /// Smallest representable `u32` value (`0`).
    pub const MIN: u32 = 0;
    /// Largest representable `u32` value.
    pub const MAX: u32 = 4294967295;
    /// Bit width of `u32` (32).
    pub const BITS: u32 = 32;
    /// Counts trailing zero bits (`u32::BITS` for `0`).
    pub const fn trailing_zeros(self: u32) usize {
        return (unsafe sc_ctz64(self as u64 | 1u64 << 32)) as usize;
    }
    /// Counts leading zero bits (`u32::BITS` for `0`).
    pub const fn leading_zeros(self: u32) usize {
        return (unsafe sc_clz64(self) - 32) as usize;
    }
    /// Counts set (`1`) bits.
    pub const fn count_ones(self: u32) usize {
        return (unsafe sc_popcount64(self)) as usize;
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: u32, other: u32) u32 {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: u32, rhs: u32) u32 {
        return (unsafe sc_wadd64(self, rhs)) as u32;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: u32, rhs: u32) u32 {
        return (unsafe sc_wsub64(self, rhs)) as u32;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: u32, rhs: u32) u32 {
        return (unsafe sc_wmul64(self, rhs)) as u32;
    }
    /// Two's-complement negation (`0 - self`) modulo `2^BITS`.
    pub const fn wrapping_neg(self: u32) u32 {
        return (unsafe sc_wsub64(0, self)) as u32;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: u32, n: u32) u32 {
        return (unsafe sc_wshl64(self, n & 31)) as u32;
    }
    /// Logical right shift by `n % BITS`.
    pub const fn wrapping_shr(self: u32, n: u32) u32 {
        return (unsafe sc_wshr64(self, n & 31)) as u32;
    }
    /// Addition clamped to `MAX`.
    pub const fn saturating_add(self: u32, rhs: u32) u32
        ensures |r| self as int + rhs as int > u32::MAX as int ==> r == u32::MAX
        ensures |r| self as int + rhs as int <= u32::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return u32::MAX;
        }
        return r;
    }
    /// Subtraction clamped to `0`.
    pub const fn saturating_sub(self: u32, rhs: u32) u32
        ensures |r| self < rhs ==> r == 0
        ensures |r| self >= rhs ==> r as int == self as int - rhs as int
    {
        if rhs > self {
            return 0;
        }
        return self.wrapping_sub(rhs);
    }
    /// Multiplication clamped to `MAX`.
    pub const fn saturating_mul(self: u32, rhs: u32) u32
        ensures |r| self as int * rhs as int > u32::MAX as int ==> r == u32::MAX
        ensures |r| self as int * rhs as int <= u32::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return u32::MAX;
        }
        return r;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: u32, n: u32) u32 {
        let k = n & 31;
        return self << k | self >> (32 - k & 31);
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: u32, n: u32) u32 {
        let k = n & 31;
        return self >> k | self << (32 - k & 31);
    }
}

extend u64 {
    /// Smallest representable `u64` value (`0`).
    pub const MIN: u64 = 0;
    /// Largest representable `u64` value.
    pub const MAX: u64 = 18446744073709551615;
    /// Bit width of `u64` (64).
    pub const BITS: u32 = 64;
    /// Counts trailing zero bits (`u64::BITS` for `0`).
    pub const fn trailing_zeros(self: u64) usize
        ensures |r| r <= 64 && self == 0 == (r == 64)
        ensures |r| self != 0 ==> (self >> r as u64 & 1u64) == 1u64 && self >> r as u64 << r as u64 == self
    {
        return (unsafe sc_ctz64(self)) as usize;
    }
    /// Counts leading zero bits (`u64::BITS` for `0`).
    pub const fn leading_zeros(self: u64) usize
        ensures |r| r <= 64 && self == 0 == (r == 64)
        ensures |r| self != 0 ==> self << r as u64 >= 0x8000000000000000u64 && self << r as u64 >> r as u64 == self
    {
        return (unsafe sc_clz64(self)) as usize;
    }
    /// Counts set (`1`) bits.
    pub const fn count_ones(self: u64) usize
        ensures |r| r <= 64 && self == 0 == (r == 0) && self == 0xFFFFFFFFFFFFFFFFu64 == (r == 64)
        ensures |r| 1 <= r && r <= 63 ==> self >= (1u64 << r as u64) - 1
    {
        return (unsafe sc_popcount64(self)) as usize;
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: u64, other: u64) u64 {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: u64, rhs: u64) u64 {
        return unsafe sc_wadd64(self, rhs);
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: u64, rhs: u64) u64 {
        return unsafe sc_wsub64(self, rhs);
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: u64, rhs: u64) u64 {
        return unsafe sc_wmul64(self, rhs);
    }
    /// Two's-complement negation (`0 - self`) modulo `2^BITS`.
    pub const fn wrapping_neg(self: u64) u64 {
        return unsafe sc_wsub64(0, self);
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: u64, n: u32) u64
        ensures |r| r == self << (n & 63) as u64
    {
        return unsafe sc_wshl64(self, n & 63);
    }
    /// Logical right shift by `n % BITS`.
    pub const fn wrapping_shr(self: u64, n: u32) u64
        ensures |r| r == self >> (n & 63) as u64
    {
        return unsafe sc_wshr64(self, n & 63);
    }
    /// Addition clamped to `MAX`.
    pub const fn saturating_add(self: u64, rhs: u64) u64
        ensures |r| self as int + rhs as int > u64::MAX as int ==> r == u64::MAX
        ensures |r| self as int + rhs as int <= u64::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return u64::MAX;
        }
        return r;
    }
    /// Subtraction clamped to `0`.
    pub const fn saturating_sub(self: u64, rhs: u64) u64
        ensures |r| self < rhs ==> r == 0
        ensures |r| self >= rhs ==> r as int == self as int - rhs as int
    {
        if rhs > self {
            return 0;
        }
        return self.wrapping_sub(rhs);
    }
    /// Multiplication clamped to `MAX`.
    pub const fn saturating_mul(self: u64, rhs: u64) u64
        ensures |r| self as int * rhs as int > u64::MAX as int ==> r == u64::MAX
        ensures |r| self as int * rhs as int <= u64::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return u64::MAX;
        }
        return r;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: u64, n: u32) u64 {
        let k = n & 63;
        return self << k | self >> (64 - k & 63);
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: u64, n: u32) u64 {
        let k = n & 63;
        return self >> k | self << (64 - k & 63);
    }
}

extend usize {
    /// Smallest representable `usize` value (`0`).
    pub const MIN: usize = 0;
    /// Largest representable `usize` value.
    pub const MAX: usize = ~0usize;
    /// Bit width of `usize` (pointer width).
    pub const BITS: u32 = sizeof(usize) as u32 * 8;
    /// Counts trailing zero bits (`usize::BITS` for `0`).
    pub const fn trailing_zeros(self: usize) usize {
        if POINTER_WIDTH == 64 {
            return (unsafe sc_ctz64(self as u64)) as usize;
        }
        return (unsafe sc_ctz64(self as u64 | 1u64 << 32)) as usize;
    }
    /// Counts leading zero bits (`usize::BITS` for `0`).
    pub const fn leading_zeros(self: usize) usize {
        if POINTER_WIDTH == 64 {
            return (unsafe sc_clz64(self as u64)) as usize;
        }
        return (unsafe sc_clz64(self as u64) - 32) as usize;
    }
    /// Counts set (`1`) bits.
    pub const fn count_ones(self: usize) usize {
        return (unsafe sc_popcount64(self as u64)) as usize;
    }
    /// Returns the smaller of `self` and `other`.
    pub const fn min(self: usize, other: usize) usize
        ensures |r| r == if self < other {
            self
        } else {
            other
        }
    {
        if self < other {
            return self;
        }
        return other;
    }
    /// Addition modulo `2^BITS`.
    pub const fn wrapping_add(self: usize, rhs: usize) usize {
        return (unsafe sc_wadd64(self as u64, rhs as u64)) as usize;
    }
    /// Subtraction modulo `2^BITS`.
    pub const fn wrapping_sub(self: usize, rhs: usize) usize {
        return (unsafe sc_wsub64(self as u64, rhs as u64)) as usize;
    }
    /// Multiplication modulo `2^BITS`.
    pub const fn wrapping_mul(self: usize, rhs: usize) usize {
        return (unsafe sc_wmul64(self as u64, rhs as u64)) as usize;
    }
    /// Two's-complement negation (`0 - self`) modulo `2^BITS`.
    pub const fn wrapping_neg(self: usize) usize {
        return (unsafe sc_wsub64(0, self as u64)) as usize;
    }
    /// Left shift by `n % BITS`.
    pub const fn wrapping_shl(self: usize, n: u32) usize
        panics if false
    {
        return (unsafe sc_wshl64(self as u64, n & sizeof(usize) as u32 * 8 - 1)) as usize;
    }
    /// Logical right shift by `n % BITS`.
    pub const fn wrapping_shr(self: usize, n: u32) usize
        panics if false
    {
        return (unsafe sc_wshr64(self as u64, n & sizeof(usize) as u32 * 8 - 1)) as usize;
    }
    /// Addition clamped to `MAX`.
    pub const fn saturating_add(self: usize, rhs: usize) usize
        ensures |r| self as int + rhs as int > usize::MAX as int ==> r == usize::MAX
        ensures |r| self as int + rhs as int <= usize::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return usize::MAX;
        }
        return r;
    }
    /// Subtraction clamped to `0`.
    pub const fn saturating_sub(self: usize, rhs: usize) usize
        ensures |r| self < rhs ==> r == 0
        ensures |r| self >= rhs ==> r as int == self as int - rhs as int
    {
        if rhs > self {
            return 0;
        }
        return self.wrapping_sub(rhs);
    }
    /// Multiplication clamped to `MAX`.
    pub const fn saturating_mul(self: usize, rhs: usize) usize
        ensures |r| self as int * rhs as int > usize::MAX as int ==> r == usize::MAX
        ensures |r| self as int * rhs as int <= usize::MAX as int ==> r as int == self as int * rhs as int
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return usize::MAX;
        }
        return r;
    }
    /// Rotates bits left by `n % BITS`.
    pub const fn rotate_left(self: usize, n: u32) usize {
        let k = n & sizeof(usize) as u32 * 8 - 1;
        return self << k as usize | self >> (sizeof(usize) as u32 * 8 - k & sizeof(usize) as u32 * 8 - 1) as usize;
    }
    /// Rotates bits right by `n % BITS`.
    pub const fn rotate_right(self: usize, n: u32) usize {
        let k = n & sizeof(usize) as u32 * 8 - 1;
        return self >> k as usize | self << (sizeof(usize) as u32 * 8 - k & sizeof(usize) as u32 * 8 - 1) as usize;
    }
}

extend f32 {
    /// Most negative finite `f32` value.
    pub const MIN: f32 = -3.40282347e38;
    /// Largest finite `f32` value.
    pub const MAX: f32 = 3.40282347e38;
    /// Difference between `1.0` and the next larger `f32` value.
    pub const EPSILON: f32 = 1.19209290e-7;
    /// Smallest positive normal `f32` value.
    pub const MIN_POSITIVE: f32 = 1.17549435e-38;
    /// Canonical quiet NaN `f32` value.
    pub const NAN: f32 = f32::from_bits(0x7FC0_0000);
    /// Positive infinity (`+inf`).
    pub const INFINITY: f32 = f32::from_bits(0x7F80_0000);
    /// Negative infinity (`-inf`).
    pub const NEG_INFINITY: f32 = f32::from_bits(0xFF80_0000);
    /// Radix (base) of the floating-point representation (`2`).
    pub const RADIX: u32 = 2;
    /// Significand precision in bits including the implicit leading bit.
    pub const MANTISSA_DIGITS: u32 = 24;
    /// Significant decimal digits guaranteed to round-trip through `f32`.
    pub const DIGITS: u32 = 6;
    /// One above the minimum normal binary exponent (`MIN_POSITIVE == 2^(MIN_EXP - 1)`).
    pub const MIN_EXP: i32 = -125;
    /// One above the maximum binary exponent (`MAX < 2^MAX_EXP`).
    pub const MAX_EXP: i32 = 128;
    /// Smallest base-10 exponent `n` such that `10^n` is normal.
    pub const MIN_10_EXP: i32 = -37;
    /// Largest base-10 exponent `n` such that `10^n` is finite.
    pub const MAX_10_EXP: i32 = 38;
    /// Returns `true` if `self` is NaN.
    pub const fn is_nan(self: f32) bool {
        return self != self;
    }
    /// Returns `true` if `self` is `+inf` or `-inf`.
    pub const fn is_infinite(self: f32) bool {
        return self == 1.0 / 0.0 || self == -1.0 / 0.0;
    }
    /// Returns `true` if `self` is neither NaN nor infinite.
    pub const fn is_finite(self: f32) bool {
        return !self.is_nan() && !self.is_infinite();
    }
    /// Returns `true` if the sign bit is clear (includes `+0.0` and positive NaN).
    pub const fn is_sign_positive(self: f32) bool {
        return unsafe copysignf(1.0, self) > 0.0;
    }
    /// Returns `true` if the sign bit is set (includes `-0.0` and negative NaN).
    pub const fn is_sign_negative(self: f32) bool {
        return unsafe copysignf(1.0, self) < 0.0;
    }
    /// Returns `self` with its sign bit cleared.
    pub const fn abs(self: f32) f32 {
        return unsafe fabsf(self);
    }
    /// Returns `1.0` if sign bit is clear, `-1.0` if set, or NaN for NaN.
    pub const fn signum(self: f32) f32 {
        if self.is_nan() {
            return self;
        }
        return unsafe copysignf(1.0, self);
    }
    /// Combines the magnitude of `self` with the sign bit of `sign`.
    pub const fn copysign(self: f32, sign: f32) f32 {
        return unsafe copysignf(self, sign);
    }
    /// Returns the smaller of `self` and `other` (ignoring a single NaN).
    pub const fn min(self: f32, other: f32) f32 {
        return unsafe fminf(self, other);
    }
    /// Returns the larger of `self` and `other` (ignoring a single NaN).
    pub const fn max(self: f32, other: f32) f32 {
        return unsafe fmaxf(self, other);
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max` or either bound is NaN.
    pub const fn clamp(self: f32, min: f32, max: f32) f32 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Rounds downward to the largest integer `<= self`.
    pub const fn floor(self: f32) f32 {
        return unsafe floorf(self);
    }
    /// Rounds upward to the smallest integer `>= self`.
    pub const fn ceil(self: f32) f32 {
        return unsafe ceilf(self);
    }
    /// Rounds to the nearest integer, ties away from zero.
    pub const fn round(self: f32) f32 {
        return unsafe roundf(self);
    }
    /// Rounds toward zero, discarding the fractional part.
    pub const fn trunc(self: f32) f32 {
        return unsafe truncf(self);
    }
    /// Rounds to the nearest integer, ties to even.
    // Bootstrap: release v0.18.3 predates const-eval of nearbyintf.
    @no_const
    pub fn round_ties_even(self: f32) f32 {
        return unsafe nearbyintf(self);
    }
    /// Returns the fractional part `self - self.trunc()` preserving sign.
    pub const fn fract(self: f32) f32 {
        return self - unsafe truncf(self);
    }
    /// Returns the reciprocal `1.0 / self`.
    pub const fn recip(self: f32) f32 {
        return 1.0 / self;
    }
    /// Returns the square root of `self` (NaN for negative values).
    pub const fn sqrt(self: f32) f32 {
        return unsafe sqrtf(self);
    }
    /// Returns the real cube root of `self`.
    pub const fn cbrt(self: f32) f32 {
        return unsafe cbrtf(self);
    }
    /// Raises `self` to floating-point exponent `n`.
    pub const fn powf(self: f32, n: f32) f32 {
        return unsafe powf(self, n);
    }
    /// Raises `self` to integer exponent `n`.
    pub const fn powi(self: f32, n: i32) f32 {
        return unsafe powf(self, n as f32);
    }
    /// Returns `e^self`.
    pub const fn exp(self: f32) f32 {
        return unsafe expf(self);
    }
    /// Returns `2^self`.
    pub const fn exp2(self: f32) f32 {
        return unsafe exp2f(self);
    }
    /// Returns `e^self - 1` accurately for small magnitudes.
    pub const fn exp_m1(self: f32) f32 {
        return unsafe expm1f(self);
    }
    /// Returns the natural logarithm of `self` (`-inf` at `0`, NaN below `0`).
    pub const fn ln(self: f32) f32 {
        return unsafe logf(self);
    }
    /// Returns the logarithm of `self` in `base`.
    pub const fn log(self: f32, base: f32) f32 {
        return unsafe logf(self) / unsafe logf(base);
    }
    /// Returns the base-2 logarithm of `self`.
    pub const fn log2(self: f32) f32 {
        return unsafe log2f(self);
    }
    /// Returns the base-10 logarithm of `self`.
    pub const fn log10(self: f32) f32 {
        return unsafe log10f(self);
    }
    /// Returns `ln(1 + self)` accurately for small magnitudes.
    pub const fn ln_1p(self: f32) f32 {
        return unsafe log1pf(self);
    }
    /// Computes `sqrt(self^2 + other^2)` without spurious intermediate overflow.
    pub const fn hypot(self: f32, other: f32) f32 {
        return unsafe hypotf(self, other);
    }
    /// Returns the sine of `self` (in radians).
    pub const fn sin(self: f32) f32 {
        return unsafe sinf(self);
    }
    /// Returns the cosine of `self` (in radians).
    pub const fn cos(self: f32) f32 {
        return unsafe cosf(self);
    }
    /// Returns the tangent of `self` (in radians).
    pub const fn tan(self: f32) f32 {
        return unsafe tanf(self);
    }
    /// Returns the arc sine of `self` in radians (NaN outside `[-1, 1]`).
    pub const fn asin(self: f32) f32 {
        return unsafe asinf(self);
    }
    /// Returns the arc cosine of `self` in radians (NaN outside `[-1, 1]`).
    pub const fn acos(self: f32) f32 {
        return unsafe acosf(self);
    }
    /// Returns the arc tangent of `self` in radians.
    pub const fn atan(self: f32) f32 {
        return unsafe atanf(self);
    }
    /// Returns the four-quadrant arc tangent of `self / other` in radians.
    pub const fn atan2(self: f32, other: f32) f32 {
        return unsafe atan2f(self, other);
    }
    /// Returns `(self.sin(), self.cos())` for angle `self` in radians.
    pub const fn sin_cos(self: f32) (f32, f32) {
        return (unsafe sinf(self), unsafe cosf(self));
    }
    /// Returns the hyperbolic sine of `self`.
    pub const fn sinh(self: f32) f32 {
        return unsafe sinhf(self);
    }
    /// Returns the hyperbolic cosine of `self`.
    pub const fn cosh(self: f32) f32 {
        return unsafe coshf(self);
    }
    /// Returns the hyperbolic tangent of `self`.
    pub const fn tanh(self: f32) f32 {
        return unsafe tanhf(self);
    }
    /// Returns the inverse hyperbolic sine of `self`.
    pub const fn asinh(self: f32) f32 {
        return unsafe asinhf(self);
    }
    /// Returns the inverse hyperbolic cosine of `self` (NaN below `1`).
    pub const fn acosh(self: f32) f32 {
        return unsafe acoshf(self);
    }
    /// Returns the inverse hyperbolic tangent of `self` (NaN outside `[-1, 1]`).
    pub const fn atanh(self: f32) f32 {
        return unsafe atanhf(self);
    }
    /// Fused multiply-add `self * a + b` with a single rounding.
    pub const fn mul_add(self: f32, a: f32, b: f32) f32 {
        return unsafe fmaf(self, a, b);
    }
    /// IEEE 754 total order (`-NaN < -inf < ... < -0.0 < +0.0 < ... < +inf < +NaN`), returning `-1`, `0`, or `1`.
    pub const fn total_cmp(self: f32, other: f32) i32 {
        return self.cmp(&other);
    }
    /// Converts radians to degrees.
    pub const fn to_degrees(self: f32) f32 {
        return self * 57.29577951308232;
    }
    /// Converts degrees to radians.
    pub const fn to_radians(self: f32) f32 {
        return self * 0.017453292519943295;
    }
    /// Truncates `self` toward zero into integer type `I` without NaN or saturation guards.
    ///
    /// Safety: `self` must be finite and its truncated value must fit in `I`.
    @intrinsic("float.to_int_unchecked")
    pub unsafe const fn to_int_unchecked<I: SimdInt>(self: f32) I;
    /// Reinterprets `self` as its raw IEEE 754 unsigned integer bit pattern.
    pub const fn to_bits(self: f32) u32 {
        let v = F32Bits { f: self };
        return v.u;
    }
    /// Reinterprets raw IEEE 754 integer bits `v` as a float.
    pub const fn from_bits(v: u32) f32 {
        let b = F32Bits { u: v };
        return b.f;
    }
    /// Returns the IEEE 754 bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: f32) [u8; 4] {
        return self.to_bits().to_be_bytes();
    }
    /// Returns the IEEE 754 bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: f32) [u8; 4] {
        return self.to_bits().to_le_bytes();
    }
    /// Returns the IEEE 754 bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: f32) [u8; 4] {
        return self.to_bits().to_ne_bytes();
    }
    /// Constructs a float from big-endian IEEE 754 bytes `b`.
    pub const fn from_be_bytes(b: [u8; 4]) f32 {
        return f32::from_bits(u32::from_be_bytes(b));
    }
    /// Constructs a float from little-endian IEEE 754 bytes `b`.
    pub const fn from_le_bytes(b: [u8; 4]) f32 {
        return f32::from_bits(u32::from_le_bytes(b));
    }
    /// Constructs a float from native-endian IEEE 754 bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 4]) f32 {
        return f32::from_bits(u32::from_ne_bytes(b));
    }
    /// Classifies `self` into its [`FpClass`].
    pub const fn classify(self: f32) FpClass {
        let v = self.to_bits();
        let e = v >> 23 & 0xFF;
        let m = v & 0x7F_FFFF;
        if e == 0 {
            if m == 0 {
                return FP_ZERO;
            }
            return FP_SUBNORMAL;
        }
        if e == 0xFF {
            if m == 0 {
                return FP_INFINITE;
            }
            return FP_NAN;
        }
        return FP_NORMAL;
    }
    /// Returns `true` if `self` is normal (non-zero, non-subnormal, finite).
    pub const fn is_normal(self: f32) bool {
        let e = self.to_bits() >> 23 & 0xFF;
        return e != 0 && e != 0xFF;
    }
    /// Returns `true` if `self` is non-zero with magnitude below `MIN_POSITIVE`.
    pub const fn is_subnormal(self: f32) bool {
        let a = self.to_bits() & 0x7FFF_FFFF;
        return a != 0 && a < 0x0080_0000;
    }
    /// Returns the least representable value greater than `self`.
    pub const fn next_up(self: f32) f32 {
        let v = self.to_bits();
        if self.is_nan() || v == 0x7F80_0000 {
            return self;
        }
        let a = v & 0x7FFF_FFFF;
        if a == 0 {
            return f32::from_bits(1);
        }
        if v == a {
            return f32::from_bits(v + 1);
        }
        return f32::from_bits(v - 1);
    }
    /// Returns the greatest representable value less than `self`.
    pub const fn next_down(self: f32) f32 {
        let v = self.to_bits();
        if self.is_nan() || v == 0xFF80_0000 {
            return self;
        }
        let a = v & 0x7FFF_FFFF;
        if a == 0 {
            return f32::from_bits(0x8000_0000 | 1);
        }
        if v == a {
            return f32::from_bits(v - 1);
        }
        return f32::from_bits(v + 1);
    }
    /// Computes `(self + other) / 2` without spurious intermediate overflow.
    pub const fn midpoint(self: f32, other: f32) f32 {
        return ((self as f64 + other as f64) / 2.0) as f32;
    }
    /// Euclidean floating-point quotient with non-negative remainder.
    pub const fn div_euclid(self: f32, rhs: f32) f32 {
        let q = (self / rhs).trunc();
        if self % rhs < 0.0 {
            if rhs > 0.0 {
                return q - 1.0;
            }
            return q + 1.0;
        }
        return q;
    }
    /// Least non-negative Euclidean remainder of `self / rhs`.
    pub const fn rem_euclid(self: f32, rhs: f32) f32 {
        let r = self % rhs;
        if r < 0.0 {
            return r + rhs.abs();
        }
        return r;
    }
    /// IEEE 754-2019 `maximum` (propagates NaN; `+0.0 > -0.0`).
    pub const fn maximum(self: f32, other: f32) f32 {
        let e = f32::from_bits(self.to_bits() & other.to_bits());
        let m = if self > other {
            self
        } else {
            other
        };
        let k = if self == other {
            e
        } else {
            m
        };
        let q = self + other;
        let r = if self != self {
            q
        } else {
            k
        };
        return if other != other {
            q
        } else {
            r
        };
    }
    /// IEEE 754-2019 `minimum` (propagates NaN; `-0.0 < +0.0`).
    pub const fn minimum(self: f32, other: f32) f32 {
        let e = f32::from_bits(self.to_bits() | other.to_bits());
        let m = if self < other {
            self
        } else {
            other
        };
        let k = if self == other {
            e
        } else {
            m
        };
        let q = self + other;
        let r = if self != self {
            q
        } else {
            k
        };
        return if other != other {
            q
        } else {
            r
        };
    }
}

extend f64 {
    /// Most negative finite `f64` value.
    pub const MIN: f64 = -1.7976931348623157e308;
    /// Largest finite `f64` value.
    pub const MAX: f64 = 1.7976931348623157e308;
    /// Difference between `1.0` and the next larger `f64` value.
    pub const EPSILON: f64 = 2.220446049250313e-16;
    /// Smallest positive normal `f64` value.
    pub const MIN_POSITIVE: f64 = 2.2250738585072014e-308;
    /// Canonical quiet NaN `f64` value.
    pub const NAN: f64 = f64::from_bits(0x7FF8_0000_0000_0000);
    /// Positive infinity (`+inf`).
    pub const INFINITY: f64 = f64::from_bits(0x7FF0_0000_0000_0000);
    /// Negative infinity (`-inf`).
    pub const NEG_INFINITY: f64 = f64::from_bits(0xFFF0_0000_0000_0000);
    /// Radix (base) of the floating-point representation (`2`).
    pub const RADIX: u32 = 2;
    /// Significand precision in bits including the implicit leading bit.
    pub const MANTISSA_DIGITS: u32 = 53;
    /// Significant decimal digits guaranteed to round-trip through `f64`.
    pub const DIGITS: u32 = 15;
    /// One above the minimum normal binary exponent (`MIN_POSITIVE == 2^(MIN_EXP - 1)`).
    pub const MIN_EXP: i32 = -1021;
    /// One above the maximum binary exponent (`MAX < 2^MAX_EXP`).
    pub const MAX_EXP: i32 = 1024;
    /// Smallest base-10 exponent `n` such that `10^n` is normal.
    pub const MIN_10_EXP: i32 = -307;
    /// Largest base-10 exponent `n` such that `10^n` is finite.
    pub const MAX_10_EXP: i32 = 308;
    /// Returns `true` if `self` is NaN.
    pub const fn is_nan(self: f64) bool {
        return self != self;
    }
    /// Returns `true` if `self` is `+inf` or `-inf`.
    pub const fn is_infinite(self: f64) bool {
        return self == 1.0 as f64 / 0.0 as f64 || self == (-1.0) as f64 / 0.0 as f64;
    }
    /// Returns `true` if `self` is neither NaN nor infinite.
    pub const fn is_finite(self: f64) bool {
        return !self.is_nan() && !self.is_infinite();
    }
    /// Returns `true` if the sign bit is clear (includes `+0.0` and positive NaN).
    pub const fn is_sign_positive(self: f64) bool {
        return unsafe copysign(1.0, self) > 0.0;
    }
    /// Returns `true` if the sign bit is set (includes `-0.0` and negative NaN).
    pub const fn is_sign_negative(self: f64) bool {
        return unsafe copysign(1.0, self) < 0.0;
    }
    /// Returns `self` with its sign bit cleared.
    pub const fn abs(self: f64) f64 {
        return unsafe fabs(self);
    }
    /// Returns `1.0` if sign bit is clear, `-1.0` if set, or NaN for NaN.
    pub const fn signum(self: f64) f64 {
        if self.is_nan() {
            return self;
        }
        return unsafe copysign(1.0, self);
    }
    /// Combines the magnitude of `self` with the sign bit of `sign`.
    pub const fn copysign(self: f64, sign: f64) f64 {
        return unsafe copysign(self, sign);
    }
    /// Returns the smaller of `self` and `other` (ignoring a single NaN).
    pub const fn min(self: f64, other: f64) f64 {
        return unsafe fmin(self, other);
    }
    /// Returns the larger of `self` and `other` (ignoring a single NaN).
    pub const fn max(self: f64, other: f64) f64 {
        return unsafe fmax(self, other);
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max` or either bound is NaN.
    pub const fn clamp(self: f64, min: f64, max: f64) f64 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Rounds downward to the largest integer `<= self`.
    pub const fn floor(self: f64) f64 {
        return unsafe floor(self);
    }
    /// Rounds upward to the smallest integer `>= self`.
    pub const fn ceil(self: f64) f64 {
        return unsafe ceil(self);
    }
    /// Rounds to the nearest integer, ties away from zero.
    pub const fn round(self: f64) f64 {
        return unsafe round(self);
    }
    /// Rounds toward zero, discarding the fractional part.
    pub const fn trunc(self: f64) f64 {
        return unsafe trunc(self);
    }
    /// Rounds to the nearest integer, ties to even.
    // Bootstrap: release v0.18.3 predates const-eval of nearbyint.
    @no_const
    pub fn round_ties_even(self: f64) f64 {
        return unsafe nearbyint(self);
    }
    /// Returns the fractional part `self - self.trunc()` preserving sign.
    pub const fn fract(self: f64) f64 {
        return self - unsafe trunc(self);
    }
    /// Returns the reciprocal `1.0 / self`.
    pub const fn recip(self: f64) f64 {
        return 1.0 / self;
    }
    /// Returns the square root of `self` (NaN for negative values).
    pub const fn sqrt(self: f64) f64 {
        return unsafe sqrt(self);
    }
    /// Returns the real cube root of `self`.
    pub const fn cbrt(self: f64) f64 {
        return unsafe cbrt(self);
    }
    /// Raises `self` to floating-point exponent `n`.
    pub const fn powf(self: f64, n: f64) f64 {
        return unsafe pow(self, n);
    }
    /// Raises `self` to integer exponent `n`.
    pub const fn powi(self: f64, n: i32) f64 {
        return unsafe pow(self, n as f64);
    }
    /// Returns `e^self`.
    pub const fn exp(self: f64) f64 {
        return unsafe exp(self);
    }
    /// Returns `2^self`.
    pub const fn exp2(self: f64) f64 {
        return unsafe exp2(self);
    }
    /// Returns `e^self - 1` accurately for small magnitudes.
    pub const fn exp_m1(self: f64) f64 {
        return unsafe expm1(self);
    }
    /// Returns the natural logarithm of `self` (`-inf` at `0`, NaN below `0`).
    pub const fn ln(self: f64) f64 {
        return unsafe log(self);
    }
    /// Returns the logarithm of `self` in `base`.
    pub const fn log(self: f64, base: f64) f64 {
        return unsafe log(self) / unsafe log(base);
    }
    /// Returns the base-2 logarithm of `self`.
    pub const fn log2(self: f64) f64 {
        return unsafe log2(self);
    }
    /// Returns the base-10 logarithm of `self`.
    pub const fn log10(self: f64) f64 {
        return unsafe log10(self);
    }
    /// Returns `ln(1 + self)` accurately for small magnitudes.
    pub const fn ln_1p(self: f64) f64 {
        return unsafe log1p(self);
    }
    /// Computes `sqrt(self^2 + other^2)` without spurious intermediate overflow.
    pub const fn hypot(self: f64, other: f64) f64 {
        return unsafe hypot(self, other);
    }
    /// Returns the sine of `self` (in radians).
    pub const fn sin(self: f64) f64 {
        return unsafe sin(self);
    }
    /// Returns the cosine of `self` (in radians).
    pub const fn cos(self: f64) f64 {
        return unsafe cos(self);
    }
    /// Returns the tangent of `self` (in radians).
    pub const fn tan(self: f64) f64 {
        return unsafe tan(self);
    }
    /// Returns the arc sine of `self` in radians (NaN outside `[-1, 1]`).
    pub const fn asin(self: f64) f64 {
        return unsafe asin(self);
    }
    /// Returns the arc cosine of `self` in radians (NaN outside `[-1, 1]`).
    pub const fn acos(self: f64) f64 {
        return unsafe acos(self);
    }
    /// Returns the arc tangent of `self` in radians.
    pub const fn atan(self: f64) f64 {
        return unsafe atan(self);
    }
    /// Returns the four-quadrant arc tangent of `self / other` in radians.
    pub const fn atan2(self: f64, other: f64) f64 {
        return unsafe atan2(self, other);
    }
    /// Returns `(self.sin(), self.cos())` for angle `self` in radians.
    pub const fn sin_cos(self: f64) (f64, f64) {
        return (unsafe sin(self), unsafe cos(self));
    }
    /// IEEE 754 total order (`-NaN < -inf < ... < -0.0 < +0.0 < ... < +inf < +NaN`), returning `-1`, `0`, or `1`.
    pub const fn total_cmp(self: f64, other: f64) i32 {
        return self.cmp(&other);
    }
    /// Returns the hyperbolic sine of `self`.
    pub const fn sinh(self: f64) f64 {
        return unsafe sinh(self);
    }
    /// Returns the hyperbolic cosine of `self`.
    pub const fn cosh(self: f64) f64 {
        return unsafe cosh(self);
    }
    /// Returns the hyperbolic tangent of `self`.
    pub const fn tanh(self: f64) f64 {
        return unsafe tanh(self);
    }
    /// Returns the inverse hyperbolic sine of `self`.
    pub const fn asinh(self: f64) f64 {
        return unsafe asinh(self);
    }
    /// Returns the inverse hyperbolic cosine of `self` (NaN below `1`).
    pub const fn acosh(self: f64) f64 {
        return unsafe acosh(self);
    }
    /// Returns the inverse hyperbolic tangent of `self` (NaN outside `[-1, 1]`).
    pub const fn atanh(self: f64) f64 {
        return unsafe atanh(self);
    }
    /// Fused multiply-add `self * a + b` with a single rounding.
    pub const fn mul_add(self: f64, a: f64, b: f64) f64 {
        return unsafe fma(self, a, b);
    }
    /// Converts radians to degrees.
    pub const fn to_degrees(self: f64) f64 {
        return self * 57.29577951308232;
    }
    /// Converts degrees to radians.
    pub const fn to_radians(self: f64) f64 {
        return self * 0.017453292519943295;
    }
    /// Truncates `self` toward zero into integer type `I` without NaN or saturation guards.
    ///
    /// Safety: `self` must be finite and its truncated value must fit in `I`.
    @intrinsic("float.to_int_unchecked")
    pub unsafe const fn to_int_unchecked<I: SimdInt>(self: f64) I;
    /// Reinterprets `self` as its raw IEEE 754 unsigned integer bit pattern.
    pub const fn to_bits(self: f64) u64 {
        let v = F64Bits { f: self };
        return v.u;
    }
    /// Reinterprets raw IEEE 754 integer bits `v` as a float.
    pub const fn from_bits(v: u64) f64 {
        let b = F64Bits { u: v };
        return b.f;
    }
    /// Returns the IEEE 754 bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: f64) [u8; 8] {
        return self.to_bits().to_be_bytes();
    }
    /// Returns the IEEE 754 bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: f64) [u8; 8] {
        return self.to_bits().to_le_bytes();
    }
    /// Returns the IEEE 754 bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: f64) [u8; 8] {
        return self.to_bits().to_ne_bytes();
    }
    /// Constructs a float from big-endian IEEE 754 bytes `b`.
    pub const fn from_be_bytes(b: [u8; 8]) f64 {
        return f64::from_bits(u64::from_be_bytes(b));
    }
    /// Constructs a float from little-endian IEEE 754 bytes `b`.
    pub const fn from_le_bytes(b: [u8; 8]) f64 {
        return f64::from_bits(u64::from_le_bytes(b));
    }
    /// Constructs a float from native-endian IEEE 754 bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 8]) f64 {
        return f64::from_bits(u64::from_ne_bytes(b));
    }
    /// Classifies `self` into its [`FpClass`].
    pub const fn classify(self: f64) FpClass {
        let v = self.to_bits();
        let e = v >> 52 & 0x7FF;
        let m = v & 0x000F_FFFF_FFFF_FFFF;
        if e == 0 {
            if m == 0 {
                return FP_ZERO;
            }
            return FP_SUBNORMAL;
        }
        if e == 0x7FF {
            if m == 0 {
                return FP_INFINITE;
            }
            return FP_NAN;
        }
        return FP_NORMAL;
    }
    /// Returns `true` if `self` is normal (non-zero, non-subnormal, finite).
    pub const fn is_normal(self: f64) bool {
        let e = self.to_bits() >> 52 & 0x7FF;
        return e != 0 && e != 0x7FF;
    }
    /// Returns `true` if `self` is non-zero with magnitude below `MIN_POSITIVE`.
    pub const fn is_subnormal(self: f64) bool {
        let a = self.to_bits() & 0x7FFF_FFFF_FFFF_FFFF;
        return a != 0 && a < 0x0010_0000_0000_0000;
    }
    /// Returns the least representable value greater than `self`.
    pub const fn next_up(self: f64) f64 {
        let v = self.to_bits();
        if self.is_nan() || v == 0x7FF0_0000_0000_0000 {
            return self;
        }
        let a = v & 0x7FFF_FFFF_FFFF_FFFF;
        if a == 0 {
            return f64::from_bits(1);
        }
        if v == a {
            return f64::from_bits(v + 1);
        }
        return f64::from_bits(v - 1);
    }
    /// Returns the greatest representable value less than `self`.
    pub const fn next_down(self: f64) f64 {
        let v = self.to_bits();
        if self.is_nan() || v == 0xFFF0_0000_0000_0000 {
            return self;
        }
        let a = v & 0x7FFF_FFFF_FFFF_FFFF;
        if a == 0 {
            return f64::from_bits(0x8000_0000_0000_0000 | 1);
        }
        if v == a {
            return f64::from_bits(v - 1);
        }
        return f64::from_bits(v + 1);
    }
    /// Computes `(self + other) / 2` without spurious intermediate overflow.
    pub const fn midpoint(self: f64, other: f64) f64 {
        let lo: f64 = 4.450147717014403e-308;
        let hi: f64 = 8.988465674311579e307;
        let a = self.abs();
        let b = other.abs();
        if a <= hi && b <= hi {
            return (self + other) / 2.0;
        }
        if a < lo {
            return self + other / 2.0;
        }
        if b < lo {
            return self / 2.0 + other;
        }
        return self / 2.0 + other / 2.0;
    }
    /// Euclidean floating-point quotient with non-negative remainder.
    pub const fn div_euclid(self: f64, rhs: f64) f64 {
        let q = (self / rhs).trunc();
        if self % rhs < 0.0 {
            if rhs > 0.0 {
                return q - 1.0;
            }
            return q + 1.0;
        }
        return q;
    }
    /// Least non-negative Euclidean remainder of `self / rhs`.
    pub const fn rem_euclid(self: f64, rhs: f64) f64 {
        let r = self % rhs;
        if r < 0.0 {
            return r + rhs.abs();
        }
        return r;
    }
    /// IEEE 754-2019 `maximum` (propagates NaN; `+0.0 > -0.0`).
    pub const fn maximum(self: f64, other: f64) f64 {
        let e = f64::from_bits(self.to_bits() & other.to_bits());
        let m = if self > other {
            self
        } else {
            other
        };
        let k = if self == other {
            e
        } else {
            m
        };
        let q = self + other;
        let r = if self != self {
            q
        } else {
            k
        };
        return if other != other {
            q
        } else {
            r
        };
    }
    /// IEEE 754-2019 `minimum` (propagates NaN; `-0.0 < +0.0`).
    pub const fn minimum(self: f64, other: f64) f64 {
        let e = f64::from_bits(self.to_bits() | other.to_bits());
        let m = if self < other {
            self
        } else {
            other
        };
        let k = if self == other {
            e
        } else {
            m
        };
        let q = self + other;
        let r = if self != self {
            q
        } else {
            k
        };
        return if other != other {
            q
        } else {
            r
        };
    }
}

extend bool {
    /// Returns `Some(f())` if `self` is `true`, else `None` without calling `f`.
    pub const fn then<T, F: fn() T>(self: bool, f: F) Option<T> {
        if self {
            return Some(f());
        }
        return None;
    }
    /// Returns `Some(v)` if `self` is `true`, else drops `v` and returns `None`.
    pub const fn then_some<T>(self: bool, v: T) Option<T> {
        if self {
            return Some(v);
        }
        return None;
    }
}

extend char {
    /// Returns `true` for an ASCII character (`0x00..=0x7F`).
    pub const fn is_ascii(self: char) bool {
        return (self as u8).is_ascii();
    }
    /// Returns `true` for ASCII letters (`A..=Z` or `a..=z`).
    pub const fn is_ascii_alphabetic(self: char) bool {
        return (self as u8).is_ascii_alphabetic();
    }
    /// Returns `true` for uppercase ASCII letters (`A..=Z`).
    pub const fn is_ascii_uppercase(self: char) bool {
        return (self as u8).is_ascii_uppercase();
    }
    /// Returns `true` for lowercase ASCII letters (`a..=z`).
    pub const fn is_ascii_lowercase(self: char) bool {
        return (self as u8).is_ascii_lowercase();
    }
    /// Returns `true` for ASCII digits or letters (`0..=9`, `A..=Z`, `a..=z`).
    pub const fn is_ascii_alphanumeric(self: char) bool {
        return (self as u8).is_ascii_alphanumeric();
    }
    /// Returns `true` for ASCII decimal digits (`0..=9`).
    pub const fn is_ascii_digit(self: char) bool {
        return (self as u8).is_ascii_digit();
    }
    /// Returns `true` for ASCII hexadecimal digits (`0..=9`, `A..=F`, `a..=f`).
    pub const fn is_ascii_hexdigit(self: char) bool {
        return (self as u8).is_ascii_hexdigit();
    }
    /// Returns `true` for ASCII graphic punctuation characters.
    pub const fn is_ascii_punctuation(self: char) bool {
        return (self as u8).is_ascii_punctuation();
    }
    /// Returns `true` for visible ASCII characters (`0x21..=0x7E`).
    pub const fn is_ascii_graphic(self: char) bool {
        return (self as u8).is_ascii_graphic();
    }
    /// Returns `true` for ASCII whitespace (space, `\t`, `\n`, `\x0C`, `\r`).
    pub const fn is_ascii_whitespace(self: char) bool {
        return (self as u8).is_ascii_whitespace();
    }
    /// Returns `true` for ASCII control characters (`0x00..=0x1F` or `0x7F`).
    pub const fn is_ascii_control(self: char) bool {
        return (self as u8).is_ascii_control();
    }
    /// Maps ASCII `a..=z` to `A..=Z`, leaving all other characters unchanged.
    pub const fn to_ascii_uppercase(self: char) char {
        return (self as u8).to_ascii_uppercase() as char;
    }
    /// Maps ASCII `A..=Z` to `a..=z`, leaving all other characters unchanged.
    pub const fn to_ascii_lowercase(self: char) char {
        return (self as u8).to_ascii_lowercase() as char;
    }
    /// Returns `true` if `self` and `other` match after ASCII lowercasing.
    pub const fn eq_ignore_ascii_case(self: char, other: char) bool {
        return (self as u8).eq_ignore_ascii_case(other as u8);
    }
    /// Converts an ASCII digit character in `radix` (`2..=36`) to its numeric value, or `None`.
    ///
    /// Panics: if `radix < 2` or `radix > 36`.
    pub const fn to_digit(self: char, radix: u32) Option<u32> {
        if radix < 2 || radix > 36 {
            panic("to_digit: radix must be in 2 to 36");
        }
        let c = self as u32;
        let mut d: u32 = 36;
        if self.is_ascii_digit() {
            d = c - 48;
        } else if self.is_ascii_alphabetic() {
            d = (c | 0x20) - 87;
        }
        if d < radix {
            return Some(d);
        }
        return None;
    }
    /// Converts digit `num` in `radix` (`2..=36`) to its lowercase ASCII character, or `None` if `num >= radix`.
    ///
    /// Panics: if `radix < 2` or `radix > 36`.
    pub const fn from_digit(num: u32, radix: u32) Option<char> {
        if radix < 2 || radix > 36 {
            panic("from_digit: radix must be in 2 to 36");
        }
        if num >= radix {
            return None;
        }
        if num < 10 {
            return Some((48 + num) as char);
        }
        return Some((87 + num) as char);
    }
}

/// Moves the current value out of `slot`, writes `value` in its place, and returns the previous value without running destructors.
pub const fn replace<T>(slot: &mut T, value: T) T
    ensures |r| r == old(*slot) && *slot == value
{
    let p = slot as *mut T;
    let old = unsafe *p;
    unsafe *p = value;
    return old;
}

/// Core interior-mutability primitive allowing controlled mutation through a shared `&UnsafeCell<T>`.
///
/// Prevents `const` emission of backing storage; callers must still uphold aliasing and synchronization rules.
pub struct UnsafeCell<T> {
    value: T,
}

unsafe extend<T> UnsafeCell<T> as Zeroable {}

extend<T> UnsafeCell<T> {
    /// Wraps `value` in a new [`UnsafeCell`].
    pub const fn new(value: T) UnsafeCell<T> {
        return UnsafeCell::<T> { value: value };
    }
    /// Returns a raw mutable pointer to the inner value; caller must prevent data races and aliasing UB.
    pub const fn get(self: &UnsafeCell<T>) *mut T {
        return (&self.value) as *mut T;
    }
    /// Borrows the inner value immutably.
    pub const fn get_ref(self: &UnsafeCell<T>) &T {
        return &self.value;
    }
    /// Borrows the inner value mutably via an exclusive borrow of the cell.
    pub const fn get_mut(self: &mut UnsafeCell<T>) &mut T {
        return &mut self.value;
    }
    /// Consumes the cell and returns the inner value.
    pub const fn into_inner(self: UnsafeCell<T>) T {
        let v = unsafe *self.get();
        forget(self);
        return v;
    }
}

/// Uninitialized storage for a `T` whose destructor is never run automatically.
pub union Uninit<T> {
    /// Initialized payload value (reading requires prior initialization via `unsafe`).
    pub value: T,
    /// Uninitialized byte placeholder used to construct empty storage.
    pub none: u8,
}

/// Takes ownership of `value` and suppresses its `Free` destructor (intentional leak).
pub const fn forget<T>(value: T) {
    let cell = Uninit::<T> { value: value };
    let _ = (&cell) as *const Uninit<T>;
}

/// Top-level kind classification reported by [`TypeInfo::kind`] and [`TypeInfo::elem`].
pub enum TypeTag {
    /// Unit / `void` type.
    Void,
    /// Boolean type `bool`.
    Bool,
    /// Signed integer type (`i8`, `i16`, `i32`, `i64`, `isize`, `char`).
    Int,
    /// Unsigned integer type (`u8`, `u16`, `u32`, `u64`, `usize`).
    Uint,
    /// Floating-point type (`f32`, `f64`).
    Float,
    /// Complex floating-point type.
    Complex,
    /// Raw pointer (`*const T` or `*mut T`).
    Pointer,
    /// Borrowed reference (`&T` or `&mut T`).
    Reference,
    /// Function pointer or closure type.
    Function,
    /// Fixed-size array `[T; N]`.
    Array,
    /// Slice view (`[]T` or `[]mut T`).
    Slice,
    /// Borrowed string view `str`.
    Str,
    /// Tuple type `(T0, T1, ...)`.
    Tuple,
    /// Nominal struct type.
    Struct,
    /// Untagged union type.
    Union,
    /// Tagged or C-like enum type.
    Enum,
    /// Trait/interface object `dyn I`.
    Dyn,
    /// Opaque FFI type.
    Opaque,
    /// Fixed-width SIMD vector `Simd<T, N>`.
    Simd,
    /// Fixed-width SIMD mask `Mask<N>`.
    Mask,
}

/// Value discriminant of a [`MetaInfo`] entry from `@reflect(...)`.
pub enum MetaKind {
    /// Boolean value stored in `MetaInfo.b`.
    Bool,
    /// 64-bit signed integer stored in `MetaInfo.i`.
    Int,
    /// Static string slice stored in `MetaInfo.s`.
    Str,
}

/// Non-owning descriptor of one `@reflect(key = value)` entry.
pub struct MetaInfo {
    /// Attribute key name (e.g. `"hidden"` in `@reflect(hidden)`).
    pub name: str<'static>,
    /// Active value variant selecting `b`, `i`, or `s`.
    pub kind: MetaKind,
    /// Boolean payload (`true` for bare keys), or `false` when inactive.
    pub b: bool,
    /// Integer payload, or `0` when inactive.
    pub i: i64,
    /// String payload, or `""` when inactive.
    pub s: str<'static>,
}

/// Non-owning descriptor of one typed custom attribute attached to a declaration.
pub struct AttrInfo {
    /// Canonical type hash matching `Reflect::type_id::<A>()`.
    pub type_id: u64,
    /// Qualified type name of the attribute struct.
    pub type_name: str<'static>,
    /// Pointer to static constant attribute storage (null for zero-sized attributes).
    pub data: *const void,
}

/// Declaration kind reported in [`AnnotatedItem::kind`].
pub enum ItemKind {
    /// `struct` declaration.
    Struct,
    /// `enum` declaration.
    Enum,
    /// `union` declaration.
    Union,
    /// `interface` declaration.
    Interface,
    /// Free `fn` declaration.
    Fn,
    /// `const` declaration.
    Const,
    /// `static` declaration.
    Static,
}

/// Top-level declaration annotated with `@A`, returned by `Reflect::annotated::<A>()`.
pub struct AnnotatedItem<A> {
    /// Custom attribute value attached to the item.
    pub attr: A,
    /// Canonical module path declaring the item.
    pub module: str<'static>,
    /// Declared item name.
    pub name: str<'static>,
    /// Declaration kind (`Struct`, `Enum`, `Fn`, etc.).
    pub kind: ItemKind,
    /// Reflected [`TypeInfo`] for type declarations, or `None` for non-type items.
    pub type_info: Option<TypeInfo>,
}

/// Top-level function annotated with `@A`, returned by `Reflect::annotated_fns::<A, F>()`.
pub struct AnnotatedFn<A, F> {
    /// Custom attribute value attached to the function.
    pub attr: A,
    /// Canonical module path declaring the function.
    pub module: str<'static>,
    /// Declared function name.
    pub name: str<'static>,
    /// Typed function pointer matching `F`.
    pub func: F,
}

@intrinsic("reflect.type_id")
const fn __reflect_type_id<T>() u64;

extend AttrInfo {
    /// Returns `true` if this entry stores an attribute of type `A`.
    pub const fn is<A>(self: &AttrInfo) bool {
        return self.type_id == __reflect_type_id::<A>();
    }

    /// Copies this entry as type `A`, or returns `None` if its type does not match.
    pub const fn get<A: Copy>(self: &AttrInfo) Option<A> {
        if self.type_id != __reflect_type_id::<A>() {
            return None;
        }
        if sizeof(A) == 0 {
            return Some(unsafe Reflect::zeroed::<A>());
        }
        return Some(unsafe *(self.data as *const A));
    }
}

const fn attrs_has<A>(attrs: Slice<'static, AttrInfo>) bool {
    let want = __reflect_type_id::<A>();
    for i in 0..attrs.len {
        if attrs.get(i).type_id == want {
            return true;
        }
    }
    return false;
}

const fn attrs_first<A: Copy>(attrs: Slice<'static, AttrInfo>) Option<A> {
    let want = __reflect_type_id::<A>();
    for i in 0..attrs.len {
        let a = attrs.get(i);
        if a.type_id == want {
            if sizeof(A) == 0 {
                return Some(unsafe Reflect::zeroed::<A>());
            }
            return Some(unsafe *(a.data as *const A));
        }
    }
    return None;
}

const fn attrs_count<A>(attrs: Slice<'static, AttrInfo>) usize {
    let want = __reflect_type_id::<A>();
    let mut n: usize = 0;
    for i in 0..attrs.len {
        if attrs.get(i).type_id == want {
            n += 1;
        }
    }
    return n;
}

const fn attrs_at<A: Copy>(attrs: Slice<'static, AttrInfo>, index: usize) Option<A> {
    let want = __reflect_type_id::<A>();
    let mut seen: usize = 0;
    for i in 0..attrs.len {
        let a = attrs.get(i);
        if a.type_id == want {
            if seen == index {
                if sizeof(A) == 0 {
                    return Some(unsafe Reflect::zeroed::<A>());
                }
                return Some(unsafe *(a.data as *const A));
            }
            seen += 1;
        }
    }
    return None;
}

/// Non-owning reflection descriptor of one struct, tuple, or union field.
pub struct FieldInfo {
    /// Field name (`_0`, `_1`, ... for tuple elements).
    pub name: str<'static>,
    /// Byte offset within the C layout (`0` for union fields).
    pub offset: usize,
    /// Field size in bytes.
    pub size: usize,
    /// One-level [`TypeTag`] of the field type.
    pub kind: TypeTag,
    /// `@reflect` metadata entries attached to the field in declaration order.
    pub meta: Slice<'static, MetaInfo>,
    /// Typed custom attributes attached to the field in declaration order.
    pub attrs: Slice<'static, AttrInfo>,
}

extend FieldInfo {
    /// Returns the first `@reflect` entry named `name`, or `None`.
    pub const fn meta(self: &FieldInfo, name: str) Option<MetaInfo> {
        for i in 0..self.meta.len {
            let m = self.meta.get(i);
            if m.name == name {
                return Some(*m);
            }
        }
        return None;
    }

    /// Returns `true` if a `@reflect` entry named `name` is attached.
    pub const fn has_meta(self: &FieldInfo, name: str) bool {
        return self.meta(name).is_some();
    }

    /// Returns `true` if a custom attribute of type `A` is attached.
    pub const fn has_attr<A>(self: &FieldInfo) bool {
        return attrs_has::<A>(self.attrs);
    }

    /// Returns the first custom attribute of type `A`, or `None`.
    pub const fn attr<A: Copy>(self: &FieldInfo) Option<A> {
        return attrs_first::<A>(self.attrs);
    }

    /// Returns the number of custom attributes of type `A` attached.
    pub const fn attr_count<A>(self: &FieldInfo) usize {
        return attrs_count::<A>(self.attrs);
    }

    /// Returns the `index`-th custom attribute of type `A`, or `None`.
    pub const fn attr_at<A: Copy>(self: &FieldInfo, index: usize) Option<A> {
        return attrs_at::<A>(self.attrs, index);
    }
}

/// Non-owning reflection descriptor of one enum variant.
pub struct VariantInfo {
    /// Variant name.
    pub name: str<'static>,
    /// Runtime discriminant value (explicit constant or declaration index).
    pub tag: i32,
    /// Number of payload values carried by the variant (`0` for unit variants).
    pub payload: usize,
    /// `@reflect` metadata entries attached to the variant in declaration order.
    pub meta: Slice<'static, MetaInfo>,
    /// Typed custom attributes attached to the variant in declaration order.
    pub attrs: Slice<'static, AttrInfo>,
}

extend VariantInfo {
    /// Returns the first `@reflect` entry named `name`, or `None`.
    pub const fn meta(self: &VariantInfo, name: str) Option<MetaInfo> {
        for i in 0..self.meta.len {
            let m = self.meta.get(i);
            if m.name == name {
                return Some(*m);
            }
        }
        return None;
    }

    /// Returns `true` if a `@reflect` entry named `name` is attached.
    pub const fn has_meta(self: &VariantInfo, name: str) bool {
        return self.meta(name).is_some();
    }

    /// Returns `true` if a custom attribute of type `A` is attached.
    pub const fn has_attr<A>(self: &VariantInfo) bool {
        return attrs_has::<A>(self.attrs);
    }

    /// Returns the first custom attribute of type `A`, or `None`.
    pub const fn attr<A: Copy>(self: &VariantInfo) Option<A> {
        return attrs_first::<A>(self.attrs);
    }

    /// Returns the number of custom attributes of type `A` attached.
    pub const fn attr_count<A>(self: &VariantInfo) usize {
        return attrs_count::<A>(self.attrs);
    }

    /// Returns the `index`-th custom attribute of type `A`, or `None`.
    pub const fn attr_at<A: Copy>(self: &VariantInfo, index: usize) Option<A> {
        return attrs_at::<A>(self.attrs, index);
    }
}

/// Non-owning reflection descriptor of one method declared in an `extend` block.
pub struct MethodInfo {
    /// Method name.
    pub name: str<'static>,
    /// Number of value parameters excluding any `self` receiver.
    pub arity: usize,
    /// `true` if the method is declared `pub`.
    pub is_pub: bool,
    /// One-level [`TypeTag`] of the return type (`Void` for none, multiple, or untagged).
    pub ret: TypeTag,
    /// `@reflect` metadata entries attached to the method in declaration order.
    pub meta: Slice<'static, MetaInfo>,
    /// Typed custom attributes attached to the method in declaration order.
    pub attrs: Slice<'static, AttrInfo>,
}

extend MethodInfo {
    /// Returns the first `@reflect` entry named `name`, or `None`.
    pub const fn meta(self: &MethodInfo, name: str) Option<MetaInfo> {
        for i in 0..self.meta.len {
            let m = self.meta.get(i);
            if m.name == name {
                return Some(*m);
            }
        }
        return None;
    }

    /// Returns `true` if a `@reflect` entry named `name` is attached.
    pub const fn has_meta(self: &MethodInfo, name: str) bool {
        return self.meta(name).is_some();
    }

    /// Returns `true` if a custom attribute of type `A` is attached.
    pub const fn has_attr<A>(self: &MethodInfo) bool {
        return attrs_has::<A>(self.attrs);
    }

    /// Returns the first custom attribute of type `A`, or `None`.
    pub const fn attr<A: Copy>(self: &MethodInfo) Option<A> {
        return attrs_first::<A>(self.attrs);
    }

    /// Returns the number of custom attributes of type `A` attached.
    pub const fn attr_count<A>(self: &MethodInfo) usize {
        return attrs_count::<A>(self.attrs);
    }

    /// Returns the `index`-th custom attribute of type `A`, or `None`.
    pub const fn attr_at<A: Copy>(self: &MethodInfo, index: usize) Option<A> {
        return attrs_at::<A>(self.attrs, index);
    }
}

/// Namespace for compile-time reflection intrinsics (`Reflect::type_info`, `Reflect::fields`, `Reflect::variants`, `Reflect::payloads`, `Reflect::zeroed`).
pub struct Reflect {}

/// Compile-time non-owning reflection descriptor of a type returned by `Reflect::type_info::<T>()`.
pub struct TypeInfo {
    /// Unqualified type name (or `""` for anonymous structural types).
    pub name: str<'static>,
    /// Canonical spelled type name omitting trailing default generic arguments.
    pub qualified_name: str<'static>,
    /// Structural kind of the type.
    pub kind: TypeTag,
    /// Pointee, element, or lane [`TypeTag`] (`Void` otherwise).
    pub elem: TypeTag,
    /// Size of the type in bytes.
    pub size: usize,
    /// Alignment of the type in bytes.
    pub align: usize,
    /// Array element count or SIMD lane count (`0` otherwise).
    pub len: usize,
    /// Reflected fields of a struct, tuple, or union in declaration order.
    pub fields: Slice<'static, FieldInfo>,
    /// Reflected variants of an enum in declaration order.
    pub variants: Slice<'static, VariantInfo>,
    /// `@reflect` metadata entries attached to the type in declaration order.
    pub meta: Slice<'static, MetaInfo>,
    /// Inherent and applicable generic conformance methods declared for the type.
    pub methods: Slice<'static, MethodInfo>,
    /// Typed custom attributes attached to the type in declaration order.
    pub attrs: Slice<'static, AttrInfo>,
}

extend TypeInfo {
    /// Returns the field named `name`, or `None`.
    pub const fn field(self: &TypeInfo, name: str) Option<FieldInfo> {
        for i in 0..self.fields.len {
            let f = self.fields.get(i);
            if f.name == name {
                return Some(*f);
            }
        }
        return None;
    }

    /// Returns the first `@reflect` entry named `name` on the type, or `None`.
    pub const fn meta(self: &TypeInfo, name: str) Option<MetaInfo> {
        for i in 0..self.meta.len {
            let m = self.meta.get(i);
            if m.name == name {
                return Some(*m);
            }
        }
        return None;
    }

    /// Returns `true` if a `@reflect` entry named `name` is attached to the type.
    pub const fn has_meta(self: &TypeInfo, name: str) bool {
        return self.meta(name).is_some();
    }

    /// Returns the enum variant named `name`, or `None`.
    pub const fn variant(self: &TypeInfo, name: str) Option<VariantInfo> {
        for i in 0..self.variants.len {
            let v = self.variants.get(i);
            if v.name == name {
                return Some(*v);
            }
        }
        return None;
    }

    /// Returns the first method named `name`, or `None`.
    pub const fn method(self: &TypeInfo, name: str) Option<MethodInfo> {
        for i in 0..self.methods.len {
            let m = self.methods.get(i);
            if m.name == name {
                return Some(*m);
            }
        }
        return None;
    }

    /// Returns the enum variant whose runtime discriminant equals `tag`, or `None`.
    pub const fn variant_by_tag(self: &TypeInfo, tag: i32) Option<VariantInfo> {
        for i in 0..self.variants.len {
            let v = self.variants.get(i);
            if v.tag == tag {
                return Some(*v);
            }
        }
        return None;
    }

    /// Returns `true` if a custom attribute of type `A` is attached to the type.
    pub const fn has_attr<A>(self: &TypeInfo) bool {
        return attrs_has::<A>(self.attrs);
    }

    /// Returns the first custom attribute of type `A` on the type, or `None`.
    pub const fn attr<A: Copy>(self: &TypeInfo) Option<A> {
        return attrs_first::<A>(self.attrs);
    }

    /// Returns the number of custom attributes of type `A` attached to the type.
    pub const fn attr_count<A>(self: &TypeInfo) usize {
        return attrs_count::<A>(self.attrs);
    }

    /// Returns the `index`-th custom attribute of type `A` on the type, or `None`.
    pub const fn attr_at<A: Copy>(self: &TypeInfo, index: usize) Option<A> {
        return attrs_at::<A>(self.attrs, index);
    }
}

// Scalar `Format` conformances satisfy generic `V: Format` bounds; `{}` formats scalars natively.
extend i8 as Format {
    pub fn fmt(self: &i8) String {
        return format("{}", *self);
    }
}

extend i16 as Format {
    pub fn fmt(self: &i16) String {
        return format("{}", *self);
    }
}

extend i32 as Format {
    pub fn fmt(self: &i32) String {
        return format("{}", *self);
    }
}

extend i64 as Format {
    pub fn fmt(self: &i64) String {
        return format("{}", *self);
    }
}

extend isize as Format {
    pub fn fmt(self: &isize) String {
        return format("{}", *self);
    }
}

extend u8 as Format {
    pub fn fmt(self: &u8) String {
        return format("{}", *self);
    }
}

extend u16 as Format {
    pub fn fmt(self: &u16) String {
        return format("{}", *self);
    }
}

extend u32 as Format {
    pub fn fmt(self: &u32) String {
        return format("{}", *self);
    }
}

extend u64 as Format {
    pub fn fmt(self: &u64) String {
        return format("{}", *self);
    }
}

extend usize as Format {
    pub fn fmt(self: &usize) String {
        return format("{}", *self);
    }
}

extend f32 as Format {
    pub fn fmt(self: &f32) String {
        return format("{}", *self);
    }
}

extend f64 as Format {
    pub fn fmt(self: &f64) String {
        return format("{}", *self);
    }
}

extend bool as Format {
    pub fn fmt(self: &bool) String {
        return format("{}", *self);
    }
}

extend char as Format {
    pub fn fmt(self: &char) String {
        return format("{}", *self);
    }
}

extend i8 as SimdElement {}
extend i16 as SimdElement {}
extend i32 as SimdElement {}
extend i64 as SimdElement {}
extend u8 as SimdElement {}
extend u16 as SimdElement {}
extend u32 as SimdElement {}
extend u64 as SimdElement {}
extend f32 as SimdElement {}
extend f64 as SimdElement {}
extend i8 as SimdInt {
    type Unsigned = u8;
}
extend i16 as SimdInt {
    type Unsigned = u16;
}
extend i32 as SimdInt {
    type Unsigned = u32;
}
extend i64 as SimdInt {
    type Unsigned = u64;
}
extend u8 as SimdInt {
    type Unsigned = u8;
}
extend u16 as SimdInt {
    type Unsigned = u16;
}
extend u32 as SimdInt {
    type Unsigned = u32;
}
extend u64 as SimdInt {
    type Unsigned = u64;
}
extend i8 as SimdSigned {}
extend i16 as SimdSigned {}
extend i32 as SimdSigned {}
extend i64 as SimdSigned {}
extend f32 as SimdSigned {}
extend f64 as SimdSigned {}
extend f32 as SimdFloat {
    type Bits = u32;
}
extend f64 as SimdFloat {
    type Bits = u64;
}
