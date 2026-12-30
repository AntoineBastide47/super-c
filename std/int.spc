// Fixed-width `UInt<BITS>` and `Int<BITS>` arbitrary-bit integers and public API.
import std::spec::seq as *;

spec fn b32() int {
    return 4294967296;
}

pub(package) spec fn b64() int {
    return 18446744073709551616;
}

pub(package) spec fn b128() int {
    return 18446744073709551616 * 18446744073709551616;
}

pub(package) spec fn b192() int {
    return 18446744073709551616 * 18446744073709551616 * 18446744073709551616;
}

pub(package) spec fn recip_ok(d: u64, v: u64) bool {
    return d >= 9223372036854775808 && (v as int + b64()) * d as int < b128() && b128() <= (v as int + b64() + 1) * d as int;
}

pub(package) lemma mul_le_nn(a: int, b: int, c: int, d: int)
    requires 0 <= a && a <= b && 0 <= c && c <= d
    ensures a * c <= b * d
{
    assert a * c <= b * c by {};
    assert b * c <= b * d by {};
}

pub(package) fn mul_wide(a: u64, b: u64, hi: *mut u64) u64
    requires hi != null
    ensures |lo| lo as int + (unsafe *hi) as int * b64() == a as int * b as int
    ensures unsafe *hi <= 0xFFFFFFFFFFFFFFFE
{
    if use_i128() {
        return unsafe sc_mul64(a, b, hi);
    }
    let a0 = a & 0xFFFFFFFFu64;
    let a1 = a >> 32;
    let b0 = b & 0xFFFFFFFFu64;
    let b1 = b >> 32;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 32) + (p01 & 0xFFFFFFFFu64) + (p10 & 0xFFFFFFFFu64);
    let h = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    let lo = p00 & 0xFFFFFFFFu64 | mid << 32;
    assert lo as int + h as int * b64() == a as int * b as int && h <= 0xFFFFFFFFFFFFFFFE by {
        assert a as int == a0 as int + a1 as int * b32() && b as int == b0 as int + b1 as int * b32() by {};
        assert p00 as int == (p00 & 0xFFFFFFFFu64) as int + (p00 >> 32) as int * b32() by {};
        assert p01 as int == (p01 & 0xFFFFFFFFu64) as int + (p01 >> 32) as int * b32() by {};
        assert p10 as int == (p10 & 0xFFFFFFFFu64) as int + (p10 >> 32) as int * b32() by {};
        assert mid as int == (mid & 0xFFFFFFFFu64) as int + (mid >> 32) as int * b32() by {};
        assert lo as int == (p00 & 0xFFFFFFFFu64) as int + (mid & 0xFFFFFFFFu64) as int * b32() by {};
    };
    unsafe *hi = h;
    return lo;
}

// Native 128-bit C runtime fast path; `sc_has_i128()` folds to 0 in CTFE so limb code runs at compile time.
extern "C" {
    fn sc_has_i128() i32;
    @trusted
    pub(package) fn sc_i128_add(al: u64, ah: u64, bl: u64, bh: u64, rl: *mut u64, rh: *mut u64, carry: *mut u64) void
        requires rl != null && rh != null && carry != null
        ensures unsafe *carry <= 1
        ensures (unsafe *rl) as int + (unsafe *rh) as int * b64() + (unsafe *carry) as int * b128() == al as int + ah as int * b64() + bl as int + bh as int * b64();
    @trusted
    pub(package) fn sc_i128_sub(al: u64, ah: u64, bl: u64, bh: u64, rl: *mut u64, rh: *mut u64, borrow: *mut u64) void
        requires rl != null && rh != null && borrow != null
        ensures unsafe *borrow <= 1
        ensures (unsafe *rl) as int + (unsafe *rh) as int * b64() - (unsafe *borrow) as int * b128() == al as int + ah as int * b64() - (bl as int + bh as int * b64());
    @trusted
    pub(package) fn sc_i128_mul(
        al: u64,
        ah: u64,
        bl: u64,
        bh: u64,
        rl: *mut u64,
        rh: *mut u64,
        hl: *mut u64,
        hh: *mut u64,
    ) void
        requires rl != null && rh != null && hl != null && hh != null
        ensures (unsafe *rl) as int + (unsafe *rh) as int * b64() + (unsafe *hl) as int * b128() + (unsafe *hh) as int * b192() == (al as int + ah as int * b64()) * (bl as int + bh as int * b64());
    @trusted
    pub(package) fn sc_i128_divmod(
        al: u64,
        ah: u64,
        bl: u64,
        bh: u64,
        ql: *mut u64,
        qh: *mut u64,
        rl: *mut u64,
        rh: *mut u64,
    ) void
        requires (bl != 0 || bh != 0) && ql != null && qh != null && rl != null && rh != null
        ensures (unsafe *rl) as int + (unsafe *rh) as int * b64() < bl as int + bh as int * b64()
        ensures ((unsafe *ql) as int + (unsafe *qh) as int * b64()) * (bl as int + bh as int * b64()) + (unsafe *rl) as int + (unsafe *rh) as int * b64() == al as int + ah as int * b64();
    @trusted
    fn sc_mul64(a: u64, b: u64, hi: *mut u64) u64
        requires hi != null
        ensures |lo| lo as int + (unsafe *hi) as int * b64() == a as int * b as int
        ensures unsafe *hi <= 0xFFFFFFFFFFFFFFFE;
    @trusted
    fn sc_div128by64(u1: u64, u0: u64, v: u64, r: *mut u64) u64
        requires v != 0 && u1 < v && r != null
        ensures |q| unsafe *r < v && q as int * v as int + (unsafe *r) as int == u1 as int * b64() + u0 as int;
}

const INT_DEC_PAIRS: str<'static> = "00010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899";

@always_inline
unsafe const fn int_dec_write_pair(p: *mut u8, n: u32)
    requires n < 100
{
    let tbl = INT_DEC_PAIRS.ptr();
    let r = (n * 2) as usize;
    p[0] = tbl[r];
    p[1] = tbl[r + 1];
}

@always_inline
unsafe const fn int_dec_write_4(p: *mut u8, n: u32)
    requires n < 10000
{
    let hi = n / 100;
    let lo = n - hi * 100;
    int_dec_write_pair(p, hi);
    int_dec_write_pair(p + 2, lo);
}

@always_inline
unsafe const fn int_dec_write_8(p: *mut u8, n: u32)
    requires n < 100000000
{
    let hi = n / 10000;
    let lo = n - hi * 10000;
    int_dec_write_4(p, hi);
    int_dec_write_4(p + 4, lo);
}

@always_inline
unsafe const fn int_dec_write_19(p: *mut u8, c: u64)
    requires c < 10000000000000000000
{
    let q1 = c / 100000000;
    let lo8 = (c - q1 * 100000000) as u32;
    let top3 = (q1 / 100000000) as u32;
    let mid8 = (q1 - top3 as u64 * 100000000) as u32;
    let h = top3 / 100;
    p[0] = b'0' + h as u8;
    int_dec_write_pair(p + 1, top3 - h * 100);
    int_dec_write_8(p + 3, mid8);
    int_dec_write_8(p + 11, lo8);
}

@always_inline
unsafe const fn int_dec_write_top(p: *mut u8, pos0: usize, mut v: u64) usize
    requires v < 10000000000000000000 && pos0 >= 19
    ensures |r| r < pos0 && pos0 - r <= 19
{
    let mut pos = pos0;
    if v >= 100000000 {
        let q = v / 100000000;
        let r = (v - q * 100000000) as u32;
        pos -= 8;
        int_dec_write_8(p + pos, r);
        v = q;
        if v >= 100000000 {
            let q2 = v / 100000000;
            let r2 = (v - q2 * 100000000) as u32;
            pos -= 8;
            int_dec_write_8(p + pos, r2);
            v = q2;
        }
    }
    let mut u = v as u32;
    if u >= 10000 {
        let q = u / 10000;
        let r = u - q * 10000;
        pos -= 4;
        int_dec_write_4(p + pos, r);
        u = q;
    }
    if u >= 100 {
        let q = u / 100;
        let r = u - q * 100;
        pos -= 2;
        int_dec_write_pair(p + pos, r);
        u = q;
    }
    if u >= 10 {
        pos -= 2;
        int_dec_write_pair(p + pos, u);
    } else {
        pos -= 1;
        p[pos] = b'0' + u as u8;
    }
    return pos;
}

pub(package) const fn use_i128() bool {
    return unsafe sc_has_i128() != 0;
}

pub(package) const fn bswap64(x: u64) u64 {
    let mut v = x << 32 | x >> 32;
    v = (v & 0x0000FFFF0000FFFF) << 16 | v >> 16 & 0x0000FFFF0000FFFF;
    return (v & 0x00FF00FF00FF00FF) << 8 | v >> 8 & 0x00FF00FF00FF00FF;
}

pub(package) const fn rev64(x: u64) u64 {
    let mut v = bswap64(x);
    v = (v & 0x0F0F0F0F0F0F0F0F) << 4 | v >> 4 & 0x0F0F0F0F0F0F0F0F;
    v = (v & 0x3333333333333333) << 2 | v >> 2 & 0x3333333333333333;
    return (v & 0x5555555555555555) << 1 | v >> 1 & 0x5555555555555555;
}

// Runtime overflow traps; `sc_int_overflow` traps in checked profiles and returns in wrapping profiles.
extern "C" {
    fn sc_int_overflow(msg: *const u8) void;
    @trusted
    fn sc_int_div_zero(msg: *const u8) void
        panics if true
        ensures false;
    @trusted
    fn sc_int_div_overflow(msg: *const u8) void
        panics if true
        ensures false;
}

// Little-endian fixed-width `u64` limb array backing arbitrary-width `UInt<BITS>` and `SInt<BITS>`.
// Invariant: unused high bits in the top limb above bit `BITS - 1` are always zero (`valid()`).
pub(package) struct IntBits<const BITS: usize> {
    pub(package) limbs: [u64; (BITS + 63) / 64], // least-significant 64-bit limb at index 0
}

pub(package) spec fn base64(k: int) int
    requires k >= 0
    decreases k
{
    if k == 0 {
        return 1;
    }
    return b64() * base64(k - 1);
}

pub(package) lemma base64_pos(k: int)
    requires k >= 0
    ensures base64(k) >= 1
    decreases k
{
    if k > 0 {
        base64_pos(k - 1);
    }
}

pub(package) lemma base64_add(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures base64(a + b) == base64(a) * base64(b)
    decreases b
{
    if b == 0 {
        assert base64(0) == 1 by {};
    } else {
        base64_add(a, b - 1);
        let x = base64(a);
        let y = base64(b - 1);
        assert a + b > 0 && a + b - 1 == a + (b - 1) by {};
        assert base64(a + b) == b64() * base64(a + b - 1) by {};
        assert base64(b) == b64() * y by {};
        mul_eq_r(base64(a + b - 1), x * y, b64());
        assert b64() * (x * y) == x * (b64() * y) by {};
    }
}

pub(package) lemma pow2_pos(e: int)
    requires e >= 0
    ensures pow_int(2, e) >= 1
    decreases e
{
    if e > 0 {
        pow2_pos(e - 1);
    }
}

pub(package) lemma pow2_add(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures pow_int(2, a + b) == pow_int(2, a) * pow_int(2, b)
    decreases b
{
    if b == 0 {
        assert pow_int(2, 0) == 1 by {};
    } else {
        pow2_add(a, b - 1);
        let x = pow_int(2, a);
        let y = pow_int(2, b - 1);
        assert a + b > 0 && a + b - 1 == a + (b - 1) by {};
        assert pow_int(2, a + b) == 2 * pow_int(2, a + b - 1) by {};
        assert pow_int(2, b) == 2 * y by {};
        mul_eq_r(pow_int(2, a + b - 1), x * y, 2);
        assert 2 * (x * y) == x * (2 * y) by {};
    }
}

pub(package) lemma pow2_1()
    ensures pow_int(2, 0) == 1 && pow_int(2, 1) == 2
{
    assert pow_int(2, 0) == 1 by {};
    assert pow_int(2, 1) == 2 * pow_int(2, 0) by {};
}

pub(package) lemma pow2_64()
    ensures pow_int(2, 64) == b64()
{
    assert pow_int(2, 4) == 16 by {};
    pow2_add(4, 4);
    assert pow_int(2, 8) == 256 by {};
    pow2_add(8, 8);
    assert pow_int(2, 16) == 65536 by {};
    pow2_add(16, 16);
    assert pow_int(2, 32) == b32() by {};
    pow2_add(32, 32);
}

pub(package) lemma pow2_mono(a: int, b: int)
    requires 0 <= a && a <= b
    ensures pow_int(2, a) <= pow_int(2, b)
    decreases b - a
{
    if a < b {
        pow2_mono(a, b - 1);
        pow2_pos(b - 1);
    }
}

pub(package) lemma base64_eq_pow2(k: int)
    requires k >= 0
    ensures base64(k) == pow_int(2, 64 * k)
    decreases k
{
    if k > 0 {
        base64_eq_pow2(k - 1);
        pow2_64();
        pow2_add(64 * (k - 1), 64);
    }
}

pub(package) lemma shl1_eq_pow2(k: u64)
    requires k < 64
    ensures (1u64 << k) as int == pow_int(2, k as int)
{
    let mut i: u64 = 0;
    let mut p: u64 = 1;
    while i < k
        invariant i <= k && p == 1u64 << i && p as int == pow_int(2, i as int)
        decreases k - i
    {
        p = p * 2;
        i = i + 1;
    }
}

pub(package) lemma u64_shr_eq_one(x: u64, e: u64)
    requires e < 64 && x >> e == 1u64
    ensures pow_int(2, e as int) <= x as int && x as int < pow_int(2, e as int + 1)
{
    let mut i: u64 = 0;
    let mut lo: int = 1;
    while i < e
        invariant i <= e && lo >= 1 && lo == pow_int(2, i as int)
        invariant (x >> i) as int * lo <= x as int && x as int < ((x >> i) as int + 1) * lo
        decreases e - i
    {
        let cur = x >> i;
        let nxt = x >> i + 1;
        assert cur as int == 2 * nxt as int + (cur & 1u64) as int by {};
        mul_le_nn(2 * nxt as int, cur as int, lo, lo);
        mul_le_nn(cur as int + 1, 2 * nxt as int + 2, lo, lo);
        assert 2 * nxt as int * lo == nxt as int * (2 * lo) by {};
        assert (2 * nxt as int + 2) * lo == (nxt as int + 1) * (2 * lo) by {};
        lo = 2 * lo;
        i = i + 1;
    }
}

pub(package) lemma div_mod_unique(x: int, d: int, q: int, r: int)
    requires x >= 0 && d > 0 && 0 <= r && r < d && x == q * d + r
    ensures x / d == q && x % d == r
{
    let q0 = x / d;
    let r0 = x % d;
    assert x == q0 * d + r0 && 0 <= r0 && r0 < d by {};
    assert (q0 - q) * d == r - r0 by {};
    if q0 > q {
        mul_le_nn(1, q0 - q, d, d);
        assert false by {};
    }
    if q0 < q {
        mul_le_nn(1, q - q0, d, d);
        assert (q - q0) * d == -(q0 - q) * d by {};
        assert false by {};
    }
}

lemma and_double_plus1(v: u64, m: u64)
    requires m < 9223372036854775808
    ensures (v & 2 * m + 1) == 2 * (v >> 1 & m) + (v & 1)
{}

pub(package) lemma u64_bit0_split(v: u64)
    ensures (v & 1u64) as int == v as int % 2
    ensures (v >> 1) as int == v as int / 2
    ensures v as int == 2 * (v >> 1) as int + (v & 1u64) as int
{}

lemma shl1_mask_step(k: u64)
    requires 1 < k && k < 64
    ensures (1u64 << k) - 1 == 2 * ((1u64 << k - 1) - 1) + 1
    ensures (1u64 << k - 1) - 1 < 9223372036854775808
{}

lemma shr_step_u64(v: u64, k: u64)
    requires 1 < k && k < 64
    ensures v >> k == v >> 1 >> k - 1
{}

lemma shl_step_u64(v: u64, s: u64)
    requires 1 < s && s < 64
    ensures v << s == v << s - 1 << 1
{}

lemma shl1_split_u64(a: u64)
    ensures (a << 1) as int + (a >> 63) as int * b64() == a as int * 2
    ensures (a >> 63) as int < 2
{}

pub(package) lemma add_limb0_ident(a: u64, b: u64)
    ensures (a.wrapping_add(b) < a) as u64 <= 1
    ensures a.wrapping_add(b) as int + ((a.wrapping_add(b) < a) as u64) as int * b64() == a as int + b as int
{}

pub(package) lemma sub_limb0_ident(a: u64, b: u64)
    ensures (a < b) as u64 <= 1
    ensures a.wrapping_sub(b) as int - ((a < b) as u64) as int * b64() == a as int - b as int
{}

pub(package) lemma mask_pow2_mod(v: u64, k: u64)
    requires 1 <= k && k < 64
    ensures (v & (1u64 << k) - 1) as int == v as int % pow_int(2, k as int)
    ensures (v & (1u64 << k) - 1) as int < pow_int(2, k as int)
    ensures (v >> k) as int == v as int / pow_int(2, k as int)
    ensures (v & (1u64 << k) - 1) as int + (v >> k) as int * pow_int(2, k as int) == v as int
    decreases k
{
    if k == 1 {
        pow2_1();
        u64_bit0_split(v);
        assert 1u64 << 1 == 2u64 by {};
    } else {
        let m = (1u64 << k - 1) - 1;
        shl1_mask_step(k);
        and_double_plus1(v, m);
        shr_step_u64(v, k);
        u64_bit0_split(v);
        mask_pow2_mod(v >> 1, k - 1);
        let p = pow_int(2, (k - 1) as int);
        let p2 = pow_int(2, k as int);
        pow2_pos((k - 1) as int);
        assert p2 == 2 * p by {};
        let lo = v >> 1 & m;
        let hi = v >> 1 >> k - 1;
        assert (v >> 1) as int == hi as int * p + lo as int by {};
        let rem = 2 * lo as int + (v & 1u64) as int;
        assert (v & (1u64 << k) - 1) as int == rem by {};
        assert v as int == hi as int * p2 + rem by {};
        assert 0 <= rem && rem < p2 by {};
        div_mod_unique(v as int, p2, hi as int, rem);
        mul_eq_r((v >> k) as int, hi as int, p2);
    }
}

pub(package) lemma or_zero_iff(a: u64, b: u64)
    ensures (a | b) == 0u64 == (a == 0u64 && b == 0u64)
{}

pub(package) lemma xor_zero_iff(a: u64, b: u64)
    ensures (a ^ b) == 0u64 == (a == b)
{}

pub(package) lemma width_pow2_split(bits: int)
    requires bits >= 1
    ensures bits % 64 == 0 ==> pow_int(2, bits) == base64(bits / 64)
    ensures bits % 64 != 0 ==> pow_int(2, bits) == base64(bits / 64) * pow_int(2, bits % 64)
{
    base64_eq_pow2(bits / 64);
    if bits % 64 != 0 {
        pow2_add(64 * (bits / 64), bits % 64);
    }
}

pub(package) lemma clz_norm_pow2(d: u64, s: u64)
    requires d != 0 && s < 64 && d << s >= 0x8000000000000000u64 && d << s >> s == d
    ensures (d << s) as int == d as int * pow_int(2, s as int)
    ensures (d << s >> s) as int * pow_int(2, s as int) == (d << s) as int
{
    if s == 0 {
        assert pow_int(2, 0) == 1 && d << 0u64 == d by {};
    } else {
        shl_u64_split(d, s);
        assert d >> 64 - s == 0u64 by {};
    }
}

@inline
pub(package) const fn norm_u64(x: u64) (u64, u64)
    requires x != 0
    ensures |r| r.0 < 64 && r.1 == x << r.0 && r.1 >= 0x8000000000000000u64 && r.1 >> r.0 == x
    ensures |r| r.1 as int == x as int * pow_int(2, r.0 as int)
    ensures |r| (r.1 >> r.0) as int * pow_int(2, r.0 as int) == r.1 as int
{
    let s = x.leading_zeros() as u64;
    let dn = x << s;
    clz_norm_pow2(x, s);
    return (s, dn);
}

pub(package) lemma wadd_carry_eq(x: u64, y: u64, s: u64)
    requires s == x.wrapping_add(y)
    ensures s as int + (s < x) as int * b64() == x as int + y as int
{
    if x as int + y as int < b64() {
        assert s as int == x as int + y as int && !(s < x) by {};
    } else {
        assert s as int == x as int + y as int - b64() && s < x by {};
    }
}

pub(package) lemma wsub_borrow_eq(x: u64, y: u64, d: u64)
    requires d == x.wrapping_sub(y)
    ensures d as int + y as int == x as int + (x < y) as int * b64()
{
    if x >= y {
        assert d as int == x as int - y as int && !(x < y) by {};
    } else {
        assert d as int == x as int - y as int + b64() && x < y by {};
    }
}

pub(package) lemma add_limb_ident(a: u64, b: u64, cin: u64)
    requires cin <= 1
    ensures ((a.wrapping_add(b) < a) as u64 | (a.wrapping_add(b).wrapping_add(cin) < a.wrapping_add(b)) as u64) <= 1
    ensures a.wrapping_add(b).wrapping_add(cin) as int + ((a.wrapping_add(b) < a) as u64 | (a.wrapping_add(b).wrapping_add(
        cin,
    ) < a.wrapping_add(b)) as u64) as int * b64() == a as int + b as int + cin as int
{
    let s1 = a.wrapping_add(b);
    let c1 = (s1 < a) as u64;
    let s2 = s1.wrapping_add(cin);
    let c2 = (s2 < s1) as u64;
    assert s1 as int + c1 as int * b64() == a as int + b as int by {};
    assert s2 as int + c2 as int * b64() == s1 as int + cin as int by {};
    assert c1 == 0 || c2 == 0 by {};
    assert (c1 | c2) as int == c1 as int + c2 as int by {};
}

pub(package) lemma sub_top_limb_mask(a: u64, b: u64, bin: u64, k: u64, d2: u64, borrow: u64)
    requires 1 <= k && k < 64 && bin <= 1 && borrow <= 1
    requires a as int < pow_int(2, k as int) && b as int < pow_int(2, k as int)
    requires d2 as int - borrow as int * b64() == a as int - b as int - bin as int
    ensures (d2 & (1u64 << k) - 1) as int - borrow as int * pow_int(2, k as int) == a as int - b as int - bin as int
{
    let pk = pow_int(2, k as int);
    let pr = pow_int(2, 64 - k as int);
    pow2_pos(k as int);
    pow2_pos(64 - k as int);
    pow2_64();
    pow2_add(k as int, 64 - k as int);
    assert pk * pr == b64() by {};
    mask_pow2_mod(d2, k);
    let diff = a as int - b as int - bin as int;
    if borrow == 0 {
        assert 0 <= diff && diff < pk && d2 as int == diff by {};
        div_mod_unique(d2 as int, pk, 0, diff);
        assert borrow as int * pk == 0 by {};
    } else {
        assert borrow == 1 && borrow as int * pk == pk by {};
        assert -pk <= diff && diff < 0 && d2 as int == b64() + diff by {};
        assert 0 <= pk + diff && pk + diff < pk by {};
        assert d2 as int == (pr - 1) * pk + (pk + diff) by {};
        div_mod_unique(d2 as int, pk, pr - 1, pk + diff);
    }
}

lemma shl1_or(a: u64, b: u64)
    ensures (a | b) << 1 == (a << 1 | b << 1)
{}

pub(package) lemma u64_as_i64_split(u: u64)
    ensures u as i64 < 0 ==> u as int >= 9223372036854775808 && u as int == (u as i64) as int + b64()
    ensures u as i64 >= 0 ==> u as int <= 9223372036854775807 && u as int == (u as i64) as int
{}

lemma u64_shr_range(v: u64, r: u64)
    requires 1 <= r && r < 64
    ensures (v >> r) as int * pow_int(2, r as int) <= v as int
    ensures v as int < ((v >> r) as int + 1) * pow_int(2, r as int)
{
    mask_pow2_mod(v, r);
}

pub(package) lemma shl_u64_split(v: u64, s: u64)
    requires 1 <= s && s < 64
    ensures (v << s) as int + (v >> 64 - s) as int * b64() == v as int * pow_int(2, s as int)
    ensures (v >> 64 - s) as int < pow_int(2, s as int)
    decreases s
{
    let r = 64 - s;
    u64_shr_range(v, r);
    let vhi = (v >> r) as int;
    let ps = pow_int(2, s as int);
    let pr = pow_int(2, r as int);
    let vlo = v as int - vhi * pr;
    pow2_pos(s as int);
    pow2_pos(r as int);
    pow2_64();
    pow2_add(r as int, s as int);
    assert pr * ps == b64() && 0 <= vlo && vlo < pr && vlo + vhi * pr == v as int by {};
    mul_eq_r(vlo + vhi * pr, v as int, ps);
    assert vhi * pr * ps == vhi * (pr * ps) by {};
    mul_eq_r(pr * ps, b64(), vhi);
    mul_le_nn(0, vlo, 0, ps);
    mul_le_nn(vlo + 1, pr, ps, ps);
    assert 0 <= vlo * ps && vlo * ps < b64() by {};
    if s == 1 {
        pow2_1();
        shl1_split_u64(v);
    } else {
        shl_u64_split(v, s - 1);
        let a = v << s - 1;
        let b = v >> 64 - (s - 1);
        let pm = pow_int(2, (s - 1) as int);
        assert ps == 2 * pm by {};
        shl_step_u64(v, s);
        shl1_split_u64(a);
        assert 2 * (a as int + b as int * b64()) == 2 * (v as int * pm) by {};
        mul_eq_r(2 * pm, ps, v as int);
        assert 2 * (v as int * pm) == v as int * ps by {};
        let q1 = 2 * b as int + (a >> 63) as int;
        assert (v << s) as int + q1 * b64() == v as int * ps by {};
        assert vlo * ps + vhi * b64() == v as int * ps by {};
        div_mod_unique(v as int * ps, b64(), q1, (v << s) as int);
        div_mod_unique(v as int * ps, b64(), vhi, vlo * ps);
        assert q1 == vhi && (v << s) as int == vlo * ps by {};
        if vhi >= ps {
            mul_le_nn(ps, vhi, pr, pr);
            assert false by {};
        }
    }
}

pub(package) lemma or_shl_add(v: u64, s: u64, x: u64)
    requires 1 <= s && s < 64 && x as int < pow_int(2, s as int)
    ensures (v << s | x) as int == (v << s) as int + x as int
    decreases s
{
    if s == 1 {
        assert pow_int(2, 1) == 2 && x <= 1 by {};
        assert (v << 1 | x) as int == (v << 1) as int + x as int by {};
    } else {
        let p = pow_int(2, (s - 1) as int);
        pow2_64();
        pow2_mono((s - 1) as int, 62);
        assert pow_int(2, 64) == 4 * pow_int(2, 62) && p <= 4611686018427387904 by {};
        assert pow_int(2, s as int) == 2 * p by {};
        let xh = x >> 1;
        let xl = x & 1u64;
        assert x as int == 2 * xh as int + xl as int && xh as int < p by {};
        or_shl_add(v, s - 1, xh);
        let a = v << s - 1;
        let t = a | xh;
        shl1_or(a, xh);
        assert a << 1 == v << s && xh << 1 == 2 * xh && (xh << 1 | xl) == x by {};
        assert (t << 1 | xl) == (v << s | xh << 1 | xl) && (v << s | xh << 1 | xl) == (v << s | x) by {};
        assert (t << 1 | xl) as int == (t << 1) as int + xl as int by {};
        assert t as int == a as int + xh as int by {};
        assert a >> 63 == t >> 63 by {};
        assert (a << 1) as int + (a >> 63) as int * b64() == 2 * a as int by {};
        assert (t << 1) as int + (t >> 63) as int * b64() == 2 * t as int by {};
        assert (t << 1) as int == (v << s) as int + 2 * xh as int by {};
    }
}

pub(package) lemma shr_wrap_not(x: u64, s: u64)
    requires s < 64
    ensures x >> 1 >> (~(s as u32) & 63u32) as u64 == if s == 0 {
        0u64
    } else {
        x >> 64 - s
    }
{
    let n = ~(s as u32);
    let sh = n & 63u32;
    assert n as int == 4294967295 - s as int by {};
    assert (4294967295 - s as int) % 64 == 63 - s as int by {};
    assert sh as int == n as int % 64 && sh as u64 == 63 - s by {};
    if s == 0 {
        assert x >> 1 >> 63u64 == 0u64 by {};
    } else {
        assert x >> 1 >> 63 - s == x >> 64 - s by {};
    }
}

pub(package) lemma shl_wrap_not(x: u64, s: u64)
    requires s < 64
    ensures x << 1 << (~(s as u32) & 63u32) as u64 == if s == 0 {
        0u64
    } else {
        x << 64 - s
    }
{
    let n = ~(s as u32);
    let sh = n & 63u32;
    assert n as int == 4294967295 - s as int by {};
    assert (4294967295 - s as int) % 64 == 63 - s as int by {};
    assert sh as int == n as int % 64 && sh as u64 == 63 - s by {};
    if s == 0 {
        assert x << 1 << 63u64 == 0u64 by {};
    } else {
        assert x << 1 << 63 - s == x << 64 - s by {};
    }
}

pub(package) lemma bit_ops_lt_pow2(a: u64, b: u64, k: u64)
    requires 1 <= k && k < 64 && a as int < pow_int(2, k as int) && b as int < pow_int(2, k as int)
    ensures (a & b) as int < pow_int(2, k as int)
    ensures (a | b) as int < pow_int(2, k as int)
    ensures (a ^ b) as int < pow_int(2, k as int)
    ensures (~a & (1u64 << k) - 1) as int + a as int == pow_int(2, k as int) - 1
{
    shl1_eq_pow2(k);
    let m = (1u64 << k) - 1;
    assert a <= m && b <= m by {};
    assert (a & m) == a && (b & m) == b by {};
    assert (a & b & m) == (a & b) && (a & b) <= m by {};
    assert ((a | b) & m) == (a | b) && (a | b) <= m by {};
    assert ((a ^ b) & m) == (a ^ b) && (a ^ b) <= m by {};
    assert (~a & m) == m - a by {};
}

pub(package) lemma shr_top_lt_pow2(v: u64, k: u64)
    requires 1 <= k && k < 64
    ensures (v >> 64 - k) as int < pow_int(2, k as int)
{
    let a = 64 - k;
    mask_pow2_mod(v, a);
    pow2_pos(k as int);
    pow2_pos(a as int);
    pow2_64();
    pow2_add(a as int, k as int);
    let pa = pow_int(2, a as int);
    let pk = pow_int(2, k as int);
    let q = v >> a;
    assert q as int * pa <= v as int && v as int < b64() && b64() == pa * pk by {};
    if q as int >= pk {
        mul_le_nn(pk, q as int, pa, pa);
        assert false by {};
    }
}

pub(package) lemma limbs_val_all_eq<const BITS: usize>(a: &IntBits<BITS>, b: &IntBits<BITS>, k: usize)
    requires k <= IntBits::<BITS>::nlimbs()
    requires forall i in 0..k { a.limbs[i] == b.limbs[i] }
    ensures a.limbs_val(k) == b.limbs_val(k)
    decreases k
{
    if k > 0 {
        limbs_val_all_eq::<BITS>(a, b, k - 1);
    }
}

pub(package) lemma i64_ashr_split(hi: i64, s: u64)
    requires 1 <= s && s < 64
    ensures (hi >> s as i64) as int * pow_int(2, s as int) + (hi as u64 & (1u64 << s) - 1) as int == hi as int
    ensures (hi as u64 & (1u64 << s) - 1) as int < pow_int(2, s as int)
    decreases s
{
    let u = hi as u64;
    if s == 1 {
        assert pow_int(2, 1) == 2 && (1u64 << 1) - 1 == 1u64 by {};
        assert (hi >> 1i64) as int * 2 + (u & 1u64) as int == hi as int by {};
    } else {
        let h1 = hi >> 1i64;
        let b0 = u & 1u64;
        assert h1 as int * 2 + b0 as int == hi as int by {};

        assert h1 as u64 == (u >> 1 | if hi < 0 {
            9223372036854775808u64
        } else {
            0u64
        }) by {};
        let m = (1u64 << s - 1) - 1;
        shl1_eq_pow2(s - 1);
        shl1_eq_pow2(s);
        assert (1u64 << s) - 1 == 2 * m + 1 && m < 9223372036854775808 by {};
        and_double_plus1(u, m);
        assert (h1 as u64 & m) == (u >> 1 & m) by {};
        i64_ashr_split(h1, s - 1);
        let p = pow_int(2, (s - 1) as int);
        assert pow_int(2, s as int) == 2 * p && hi >> s as i64 == h1 >> (s - 1) as i64 by {};
        assert (h1 >> (s - 1) as i64) as int * p * 2 == (hi >> s as i64) as int * (2 * p) by {};
    }
}

pub(package) lemma pow2_le_base64_nlimbs(bits: usize, n: usize)
    requires bits >= 1 && bits <= isize::MAX as usize && n == bits / 64 + (bits % 64 + 63) / 64
    ensures pow_int(2, bits as int) <= base64(n as int)
{
    let q = bits / 64;
    let r = bits % 64;
    width_pow2_split(bits as int);
    base64_pos(q as int);
    pow2_pos(r as int);
    pow2_64();
    pow2_mono(r as int, 64);
    if r == 0 {
        assert n == q && pow_int(2, bits as int) == base64(q as int) by {};
    } else {
        assert (r + 63) / 64 == 1 && n == q + 1 && base64(n as int) == b64() * base64(q as int) by {};
        mul_le_nn(base64(q as int), base64(q as int), pow_int(2, r as int), b64());
        assert base64(q as int) * b64() == b64() * base64(q as int) by {};
    }
}

@always_inline
pub(package) const fn set_arr<const N: usize>(a: &mut [u64; N], idx: usize, v: u64)
    requires idx < N
    ensures a[idx] == v && forall j in 0..N { j == idx || a[j] == old(*a)[j] }
{
    a[idx] = v;
}

pub(package) lemma uval_bounds_combine(lo: int, hi: int, b: int, p: int)
    requires 0 <= lo && lo < b && 0 <= hi && hi < p && b >= 1 && p >= 1
    ensures 0 <= lo + hi * b && lo + hi * b < b * p
{
    mul_le_nn(hi, p - 1, b, b);
    mul_comm(b, p);
    assert (p - 1) * b == p * b - b by {};
}

pub(package) lemma add_carry_split(a: int, b: int, r: int, c: u64, p: int)
    requires c <= 1 && r + c as int * p == a + b
    ensures c == 0 ==> r == a + b
    ensures c == 1 ==> r + p == a + b
{
    if c == 0 {
        mul_eq_r(c as int, 0, p);
    } else {
        mul_eq_r(c as int, 1, p);
    }
}

pub(package) lemma sub_borrow_split(a: int, b: int, r: int, k: u64, p: int)
    requires k <= 1 && r - k as int * p == a - b
    ensures k == 0 ==> r == a - b
    ensures k == 1 ==> r - p == a - b
{
    if k == 0 {
        mul_eq_r(k as int, 0, p);
    } else {
        mul_eq_r(k as int, 1, p);
    }
}

pub(package) lemma add_step_limb(
    a_prev: int,
    b_prev: int,
    r_prev: int,
    a: u64,
    b: u64,
    r: u64,
    cin: u64,
    cout: u64,
    bi: int,
    bi1: int,
)
    requires cin <= 1 && cout <= 1 && bi1 == b64() * bi
    requires r_prev + cin as int * bi == a_prev + b_prev
    requires r as int + cout as int * b64() == a as int + b as int + cin as int
    ensures r_prev + r as int * bi + cout as int * bi1 == a_prev + a as int * bi + (b_prev + b as int * bi)
{
    mul_eq_r(r as int + cout as int * b64(), a as int + b as int + cin as int, bi);
    assert cout as int * b64() * bi == cout as int * (b64() * bi) by {};
    mul_eq_r(b64() * bi, bi1, cout as int);
}

pub(package) lemma sub_step_limb(
    a_prev: int,
    b_prev: int,
    r_prev: int,
    a: u64,
    b: u64,
    r: u64,
    bin: u64,
    bout: u64,
    bi: int,
    bi1: int,
)
    requires bin <= 1 && bout <= 1 && bi1 == b64() * bi
    requires r_prev - bin as int * bi == a_prev - b_prev
    requires r as int - bout as int * b64() == a as int - b as int - bin as int
    ensures r_prev + r as int * bi - bout as int * bi1 == a_prev + a as int * bi - (b_prev + b as int * bi)
{
    mul_eq_r(r as int - bout as int * b64(), a as int - b as int - bin as int, bi);
    assert bout as int * b64() * bi == bout as int * (b64() * bi) by {};
    mul_eq_r(b64() * bi, bi1, bout as int);
}

pub(package) lemma base64_small()
    ensures base64(0) == 1 && base64(1) == b64() && base64(2) == b128()
{
    assert base64(0) == 1 by {};
    assert base64(1) == b64() * base64(0) by {};
    assert base64(2) == b64() * base64(1) by {};
}

pub(package) lemma base64_small4()
    ensures base64(0) == 1 && base64(1) == b64() && base64(2) == b128() && base64(3) == b192()
{
    base64_small();
    assert base64(3) == b64() * base64(2) by {};
}

pub(package) lemma sub_limb_ident(a: u64, b: u64, bin: u64)
    requires bin <= 1
    ensures ((a < b) as u64 | (a.wrapping_sub(b) < bin) as u64) <= 1
    ensures a.wrapping_sub(b).wrapping_sub(bin) as int - ((a < b) as u64 | (a.wrapping_sub(b) < bin) as u64) as int * b64() == a as int - b as int - bin as int
{
    let d1 = a.wrapping_sub(b);
    let b1 = (a < b) as u64;
    let d2 = d1.wrapping_sub(bin);
    let b2 = (d1 < bin) as u64;
    assert d1 as int - b1 as int * b64() == a as int - b as int by {};
    assert d2 as int - b2 as int * b64() == d1 as int - bin as int by {};
    assert b1 == 0 || b2 == 0 by {};
    assert (b1 | b2) as int == b1 as int + b2 as int by {};
}

lemma popcount_lt_pow2_u64(x: u64, c: usize, m: usize)
    requires 1 <= m && m < 64 && x as int < pow_int(2, m as int)
    requires c <= 64 && (c == 64 ==> x == 0xFFFFFFFFFFFFFFFFu64)
    requires 1 <= c && c <= 63 ==> x >= (1u64 << c as u64) - 1
    ensures c <= m
{
    if c > m {
        shl1_eq_pow2(m as u64);
        if c == 64 {
            assert (1u64 << m as u64) as int == pow_int(2, m as int) by {};
        } else {
            shl1_eq_pow2(c as u64);
            pow2_pos(m as int);
            pow2_pos(c as int);
            pow2_1();
            pow2_add(m as int, 1);
            pow2_mono(m as int + 1, c as int);
            let p = 1u64 << c as u64;
            assert p >= 1u64 && (p - 1) as int == p as int - 1 && x as int >= p as int - 1 by {};
        }
    }
}

@inline
const fn limb_popcount(x: u64, m: usize) usize
    requires 1 <= m && m <= 64 && (m < 64 ==> x as int < pow_int(2, m as int))
    ensures |r| r <= m
{
    let c = x.count_ones();
    if m < 64 {
        popcount_lt_pow2_u64(x, c, m);
    }
    return c;
}

lemma ctz_lt_pow2(x: u64, m: usize)
    requires 1 <= m && m < 64 && x != 0 && x as int < pow_int(2, m as int)
    ensures x.trailing_zeros() < m
{
    let tz = x.trailing_zeros();
    if tz >= m {
        let q = x >> tz as u64;
        assert (q & 1u64) == 1u64 && q >= 1u64 by {};
        mask_pow2_mod(x, tz as u64);
        pow2_pos(tz as int);
        mul_le_nn(1, q as int, pow_int(2, tz as int), pow_int(2, tz as int));
        pow2_mono(m as int, tz as int);
    }
}

/// Fixed-width `BITS`-bit unsigned integer stored as little-endian `u64` limbs (`Copy`, zero heap allocation).
pub struct UInt<const BITS: usize>
    invariant self.bits.valid()
{
    bits: IntBits<BITS>,
}

extend<const BITS: usize> UInt<BITS> {
    /// Specification model returning the non-negative mathematical value of `self`.
    pub spec fn uval(self: &UInt<BITS>) int {
        return self.bits.uval();
    }

    /// Returns the bit width `BITS`.
    pub const fn bits() usize
        ensures |r| r == BITS
    {
        return BITS;
    }

    /// Returns the byte count required to store `BITS` bits (`ceil(BITS / 8)`).
    pub const fn bytes() usize
        ensures |r| r as int == (BITS as int + 7) / 8
    {
        return BITS / 8 + (BITS % 8 + 7) / 8;
    }

    /// Returns the number of 64-bit limbs (`ceil(BITS / 64)`).
    pub const fn limbs() usize
        ensures |r| r as int == (BITS as int + 63) / 64
    {
        return IntBits::<BITS>::nlimbs();
    }

    const fn from_bits(b: IntBits<BITS>) UInt<BITS>
        requires b.valid()
        ensures |r| r.bits == b
    {
        return UInt::<BITS> { bits: b };
    }

    const fn raw(self: &UInt<BITS>) IntBits<BITS>
        ensures |r| r == self.bits && r.valid()
    {
        return self.bits;
    }

    /// Returns `0`.
    pub const fn zero() UInt<BITS>
        ensures |r| r.uval() == 0
    {
        return UInt::<BITS> { bits: IntBits::<BITS>::zero() };
    }

    /// Returns `1`.
    pub const fn one() UInt<BITS>
        ensures |r| r.uval() == 1
    {
        let b = IntBits::<BITS>::from_u64(1);
        pow2_1();
        pow2_mono(1, BITS as int);
        div_mod_unique(1, pow_int(2, BITS as int), 0, 1);
        return UInt::<BITS> { bits: b };
    }

    /// Returns the maximum value (`2^BITS - 1`).
    pub const fn max() UInt<BITS>
        ensures |r| r.uval() == pow_int(2, BITS as int) - 1
    {
        return UInt::<BITS> { bits: IntBits::<BITS>::zero().bit_not() };
    }

    /// Returns the minimum value (`0`).
    pub const fn min() UInt<BITS>
        ensures |r| r.uval() == 0
    {
        return UInt::<BITS>::zero();
    }

    /// Constructs a `UInt<BITS>` from `v`, truncating if `BITS < 64`.
    pub const fn from_u64(v: u64) UInt<BITS>
        ensures |r| r.uval() == v as int % pow_int(2, BITS as int)
    {
        if BITS >= 64 {
            pow2_mono(64, BITS as int);
            pow2_64();
            div_mod_unique(v as int, pow_int(2, BITS as int), 0, v as int);
        }
        return UInt::<BITS> { bits: IntBits::<BITS>::from_u64(v) };
    }

    /// Returns the low 64 bits of `self`, discarding higher bits.
    pub const fn to_u64(self: &UInt<BITS>) u64 {
        return self.bits.limbs[0];
    }

    /// Returns 64-bit limb `i` (least significant first), or `0` if `i >= limbs()`.
    @inline
    pub const fn limb(self: &UInt<BITS>, i: usize) u64
        ensures |r| (i >= UInt::<BITS>::limbs() ==> r == 0) && (i < UInt::<BITS>::limbs() ==> r == self.bits.limbs[i])
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if i >= n {
            return 0;
        }
        return self.bits.limbs[i];
    }

    /// Overwrites 64-bit limb `i`, masking bits above `BITS`.
    pub const fn set_limb(self: &mut UInt<BITS>, i: usize, v: u64) {
        self.bits.set(i, v);
    }

    /// Returns `true` if every bit is `0`.
    pub const fn is_zero(self: &UInt<BITS>) bool
        ensures |r| r == (self.uval() == 0)
    {
        return self.bits.is_zero();
    }

    /// Returns `true` if bit `i` (`0` = least significant) is set (`false` for `i >= BITS`).
    pub const fn bit(self: &UInt<BITS>, i: usize) bool {
        return self.bits.bit(i) != 0;
    }

    /// Returns the minimum number of bits required to represent `self` (`0` for zero).
    pub const fn bit_length(self: &UInt<BITS>) usize
        ensures |r| r <= BITS && r == 0 == (self.uval() == 0)
    {
        self.bits.uval_bounds();
        let tb = self.bits.top_bit();
        return (tb + 1) as usize;
    }

    /// Returns the number of leading zero bits (`BITS` for zero).
    pub const fn leading_zeros(self: &UInt<BITS>) usize
        ensures |r| r <= BITS && r + self.bit_length() == BITS
    {
        return BITS - self.bit_length();
    }

    /// Returns the number of set (`1`) bits.
    pub const fn count_ones(self: &UInt<BITS>) usize
        ensures |r| r <= BITS
    {
        let nl = UInt::<BITS>::limbs();
        let mut n: usize = 0;
        for i in 0..nl
            invariant 0 <= i && i <= nl && nl == UInt::<BITS>::limbs()
            invariant i < nl ==> n <= i * 64
            invariant i == nl ==> n <= BITS
        {
            let l = self.bits.get(i);
            let lim = if i + 1 == nl && BITS % 64 != 0 {
                BITS % 64
            } else {
                64
            };
            let c = limb_popcount(l, lim);
            if i + 1 == nl && BITS % 64 != 0 {
                assert i == BITS / 64 && i * 64 + BITS % 64 == BITS && n + c <= BITS by {};
            } else if i + 1 == nl {
                assert nl == BITS / 64 && (i + 1) * 64 == BITS by {};
            }
            n = n + c;
        }
        return n;
    }

    /// Returns the number of clear (`0`) bits.
    pub const fn count_zeros(self: &UInt<BITS>) usize
        ensures |r| r <= BITS
    {
        return BITS - self.count_ones();
    }

    /// Returns the number of trailing zero bits (`BITS` for zero).
    pub const fn trailing_zeros(self: &UInt<BITS>) usize
        ensures |r| r <= BITS
    {
        let nl = BITS / 64 + (BITS % 64 + 63) / 64;
        for i in 0..nl
            invariant 0 <= i && i <= nl && nl == UInt::<BITS>::limbs()
        {
            let l = self.bits.limbs[i];
            if l != 0 {
                let tz = l.trailing_zeros();
                if i + 1 == nl && BITS % 64 != 0 {
                    ctz_lt_pow2(l, BITS % 64);
                    assert i == BITS / 64 && i * 64 + tz < BITS by {};
                } else {
                    assert (i + 1) * 64 <= BITS by {};
                }
                return i * 64 + tz;
            }
        }
        return BITS;
    }

    /// Rotates all `BITS` bits left by `amount % BITS`.
    pub const fn rotate_left(self: &UInt<BITS>, amount: usize) UInt<BITS>
        ensures |r| amount % BITS == 0 ==> r == *self
    {
        let k = amount % BITS;
        if k == 0 {
            return *self;
        }
        let hi = self.shr(BITS - k);
        return self.shl(k).bit_or(&hi);
    }

    /// Rotates all `BITS` bits right by `amount % BITS`.
    pub const fn rotate_right(self: &UInt<BITS>, amount: usize) UInt<BITS>
        ensures |r| amount % BITS == 0 ==> r == *self
    {
        let k = amount % BITS;
        if k == 0 {
            return *self;
        }
        let hi = self.shl(BITS - k);
        return self.shr(k).bit_or(&hi);
    }

    /// Reverses byte order across the `bytes()` storage bytes (for whole-byte widths).
    pub const fn swap_bytes(self: &UInt<BITS>) UInt<BITS> {
        static_assert(BITS % 8 == 0, "swap_bytes needs a whole number of bytes");
        return UInt::<BITS> { bits: self.bits.reversed(false) };
    }

    /// Reverses bit order across all `BITS` bits.
    pub const fn reverse_bits(self: &UInt<BITS>) UInt<BITS> {
        return UInt::<BITS> { bits: self.bits.reversed(true) };
    }

    /// Returns `true` if `self` has exactly one set bit.
    pub const fn is_power_of_two(self: &UInt<BITS>) bool {
        return self.count_ones() == 1;
    }

    /// Returns the smallest power of two `>= self`.
    ///
    /// Panics: if the result exceeds `UInt::max()`.
    pub fn next_power_of_two(self: &UInt<BITS>) UInt<BITS>
        panics if true
    {
        switch self.checked_next_power_of_two() {
            Some(v) => {
                return v;
            },
            None => {
                panic("arithmetic overflow");
            },
        }
    }

    /// Returns the smallest power of two `>= self`, or `None` on overflow.
    pub fn checked_next_power_of_two(self: &UInt<BITS>) Option<UInt<BITS>>
        ensures |r| self.uval() <= 1 ==> r.is_some()
    {
        let one = UInt::<BITS>::one();
        if self.bits.cmp_unsigned(&one.bits) <= 0 {
            return Some(one);
        }
        let n = self.wrapping_sub(&one).bit_length();
        if n >= BITS {
            return None;
        }
        return Some(one.shl(n));
    }

    /// Addition modulo `2^BITS`.
    pub fn wrapping_add(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| self.uval() + other.uval() < pow_int(2, BITS as int) ==> r.uval() == self.uval() + other.uval()
        ensures |r| self.uval() + other.uval() >= pow_int(2, BITS as int) ==> r.uval() == self.uval() + other.uval() - pow_int(
            2,
            BITS as int,
        )
    {
        let mut c: u64 = 0;
        let b = self.bits.add_carry(&other.bits, &mut c);

        assert (self.uval() + other.uval() < pow_int(2, BITS as int) ==> b.uval() == self.uval() + other.uval()) && (self.uval() + other.uval() >= pow_int(
            2,
            BITS as int,
        ) ==> b.uval() == self.uval() + other.uval() - pow_int(2, BITS as int)) by {
            b.uval_bounds();
            self.bits.uval_bounds();
            other.bits.uval_bounds();
        };
        return UInt::<BITS> { bits: b };
    }

    /// Subtraction modulo `2^BITS`.
    pub fn wrapping_sub(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| self.uval() >= other.uval() ==> r.uval() == self.uval() - other.uval()
        ensures |r| self.uval() < other.uval() ==> r.uval() == self.uval() - other.uval() + pow_int(2, BITS as int)
    {
        let mut b: u64 = 0;
        let res = self.bits.sub_borrow(&other.bits, &mut b);

        assert (self.uval() >= other.uval() ==> res.uval() == self.uval() - other.uval()) && (self.uval() < other.uval() ==> res.uval() == self.uval() - other.uval() + pow_int(
            2,
            BITS as int,
        )) by {
            res.uval_bounds();
            self.bits.uval_bounds();
            other.bits.uval_bounds();
        };
        return UInt::<BITS> { bits: res };
    }

    /// Multiplication modulo `2^BITS`.
    pub fn wrapping_mul(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
    {
        let mut o = false;
        return UInt::<BITS> { bits: self.bits.mul_wrap(&other.bits, &mut o) };
    }

    /// Two's-complement negation modulo `2^BITS`.
    pub fn wrapping_neg(self: &UInt<BITS>) UInt<BITS>
        ensures |r| (self.uval() == 0 ==> r.uval() == 0) && (self.uval() > 0 ==> r.uval() == pow_int(2, BITS as int) - self.uval())
    {
        return UInt::<BITS> { bits: self.bits.negate() };
    }

    /// Computes the full `2 * BITS`-bit product, writing the high half to `hi` and returning the low half.
    pub fn widening_mul(self: &UInt<BITS>, other: &UInt<BITS>, hi: &mut UInt<BITS>) UInt<BITS>
        ensures |lo| lo.uval() + hi.uval() * pow_int(2, BITS as int) == self.uval() * other.uval()
    {
        IntBits::<{BITS * 2}>::bits_width_ok();
        let mut h = IntBits::<BITS>::zero();
        let lo = self.bits.mul_full(&other.bits, &mut h);
        *hi = UInt::<BITS>::from_bits(h);
        return UInt::<BITS>::from_bits(lo);
    }

    /// Zero-extends `v` from narrower-or-equal width `M` into `UInt<BITS>`.
    pub const fn widen<const M: usize>(v: &UInt<M>) UInt<BITS> {
        static_assert(M <= BITS, "widen: the target must be at least as wide as the source");
        let mut r = UInt::<BITS>::zero();
        for i in 0..UInt::<M>::limbs() {
            r.set_limb(i, v.limb(i));
        }
        return r;
    }

    /// Converts `self` to the nearest `f64` with a single round-to-nearest-even rounding.
    pub const fn to_f64(self: &UInt<BITS>) f64 {
        let n = self.bit_length();
        if n <= 64 {
            return self.limb(0) as f64;
        }
        let mut shift = n - 64;
        let top = self.shr(shift);
        let mut u = top.limb(0);
        let back = top.shl(shift);
        if !(back == *self) {
            u = u | 1;
        }
        let mut f = u as f64;
        if shift > 1100 {
            shift = 1100;
        }
        while shift >= 64 {
            f = f * 18446744073709551616.0;
            shift = shift - 64;
        }
        return f * (1u64 << shift as u64) as f64;
    }

    /// Converts `self` to the nearest `f32` with a single round-to-nearest-even rounding.
    pub const fn to_f32(self: &UInt<BITS>) f32 {
        let n = self.bit_length();
        if n <= 64 {
            return self.limb(0) as f32;
        }
        let mut shift = n - 64;
        let top = self.shr(shift);
        let mut u = top.limb(0);
        let back = top.shl(shift);
        if !(back == *self) {
            u = u | 1;
        }
        let mut f = u as f32;
        if shift > 200 {
            shift = 200;
        }
        while shift >= 64 {
            f = f * 18446744073709551616.0f32;
            shift = shift - 64;
        }
        return f * (1u64 << shift as u64) as f32;
    }

    /// Truncates `v` toward zero into `UInt<BITS>`, saturating negatives/NaN to `0` and overflow to `max()`.
    pub const fn from_f64(v: f64) UInt<BITS> {
        if !(v == v) || v < 1.0 {
            return UInt::<BITS>::zero();
        }
        if v > 1.7976931348623157e308 {
            return UInt::<BITS>::max();
        }
        let t64: f64 = 18446744073709551616.0;
        let t128 = t64 * t64;
        let t256 = t128 * t128;
        let t512 = t256 * t256;
        let mut x = v;
        let mut p: f64 = 1.0;
        let mut k: usize = 0;
        if x >= t512 {
            x = x / t512;
            p = p * t512;
            k = k + 8;
        }
        if x >= t256 {
            x = x / t256;
            p = p * t256;
            k = k + 4;
        }
        if x >= t128 {
            x = x / t128;
            p = p * t128;
            k = k + 2;
        }
        if x >= t64 {
            x = x / t64;
            p = p * t64;
            k = k + 1;
        }
        let top = x as u64;
        if 64 * k + 64 - top.leading_zeros() > BITS {
            return UInt::<BITS>::max();
        }
        let mut r = UInt::<BITS>::zero();
        let mut rest = v;
        let mut j = k + 1;
        while j > 0 && rest != 0.0 {
            j = j - 1;
            let c = (rest / p) as u64;
            r.set_limb(j, c);
            rest = rest - c as f64 * p;
            p = p / t64;
        }
        return r;
    }

    /// Converts `UInt<M>` to `UInt<BITS>` by truncating or zero-extending.
    pub const fn cast_unsigned<const M: usize>(v: &UInt<M>) UInt<BITS> {
        let mut r = UInt::<BITS>::zero();
        for i in 0..UInt::<BITS>::limbs() {
            if i < UInt::<M>::limbs() {
                r.set_limb(i, v.limb(i));
            }
        }
        return r;
    }

    /// Converts `Int<M>` to `UInt<BITS>` by truncating or sign-extending.
    pub const fn cast_signed<const M: usize>(v: &Int<M>) UInt<BITS> {
        let fill = if v.is_negative() {
            0xFFFFFFFFFFFFFFFFu64
        } else {
            0u64
        };
        let mut r = UInt::<BITS>::zero();
        for i in 0..UInt::<BITS>::limbs() {
            if i < Int::<M>::limbs() {
                r.set_limb(i, v.limb(i));
            } else {
                r.set_limb(i, fill);
            }
        }
        if fill != 0 && M % 64 != 0 && M < BITS {
            r.set_limb(M / 64, v.limb(M / 64) | fill << (M % 64) as u64);
        }
        return r;
    }

    /// Returns the exact double-width product as `UInt<{BITS * 2}>`.
    pub fn full_mul(self: &UInt<BITS>, other: &UInt<BITS>) UInt<{BITS * 2}>
        ensures |r| r.uval() == self.uval() * other.uval()
    {
        IntBits::<{BITS * 2}>::bits_width_ok();
        return UInt::<{BITS * 2}>::from_bits(self.bits.mul_double(&other.bits));
    }

    /// Returns `Some(self + other)`, or `None` on overflow.
    pub fn checked_add(self: &UInt<BITS>, other: &UInt<BITS>) Option<UInt<BITS>>
        ensures |r| r.is_some() == self.uval() + other.uval() < pow_int(2, BITS as int)
        ensures |r| switch r {
            Some(v) => v.uval() == self.uval() + other.uval(),
            None => true,
        }
    {
        let mut c: u64 = 0;
        let b = self.bits.add_carry(&other.bits, &mut c);
        assert c == 0 == self.uval() + other.uval() < pow_int(2, BITS as int) by {
            b.uval_bounds();
            self.bits.uval_bounds();
            other.bits.uval_bounds();
        };
        if c != 0 {
            return None;
        }
        return Some(UInt::<BITS> { bits: b });
    }

    /// Returns `Some(self - other)`, or `None` on underflow.
    pub fn checked_sub(self: &UInt<BITS>, other: &UInt<BITS>) Option<UInt<BITS>>
        ensures |r| r.is_some() == self.uval() >= other.uval()
        ensures |r| switch r {
            Some(v) => v.uval() == self.uval() - other.uval(),
            None => true,
        }
    {
        let mut b: u64 = 0;
        let res = self.bits.sub_borrow(&other.bits, &mut b);
        assert b == 0 == self.uval() >= other.uval() by {
            res.uval_bounds();
            self.bits.uval_bounds();
            other.bits.uval_bounds();
        };
        if b != 0 {
            return None;
        }
        return Some(UInt::<BITS> { bits: res });
    }

    /// Returns `Some(self * other)`, or `None` on overflow.
    pub fn checked_mul(self: &UInt<BITS>, other: &UInt<BITS>) Option<UInt<BITS>>
        ensures |r| r.is_some() == self.uval() * other.uval() < pow_int(2, BITS as int)
        ensures |r| switch r {
            Some(v) => v.uval() == self.uval() * other.uval(),
            None => true,
        }
    {
        let mut o = false;
        let b = self.bits.mul_wrap(&other.bits, &mut o);
        if o {
            return None;
        }
        self.bits.uval_bounds();
        other.bits.uval_bounds();
        mul_le_nn(0, self.uval(), 0, other.uval());
        div_mod_unique(self.uval() * other.uval(), pow_int(2, BITS as int), 0, self.uval() * other.uval());
        return Some(UInt::<BITS> { bits: b });
    }

    /// Addition clamped to `UInt::max()`.
    pub fn saturating_add(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| self.uval() + other.uval() < pow_int(2, BITS as int) ==> r.uval() == self.uval() + other.uval()
        ensures |r| self.uval() + other.uval() >= pow_int(2, BITS as int) ==> r.uval() == pow_int(2, BITS as int) - 1
    {
        switch self.checked_add(other) {
            Some(v) => {
                return v;
            },
            None => {
                return UInt::<BITS>::max();
            },
        }
    }

    /// Subtraction clamped to `0`.
    pub fn saturating_sub(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| self.uval() >= other.uval() ==> r.uval() == self.uval() - other.uval()
        ensures |r| self.uval() < other.uval() ==> r.uval() == 0
    {
        switch self.checked_sub(other) {
            Some(v) => {
                return v;
            },
            None => {
                return UInt::<BITS>::zero();
            },
        }
    }

    /// Multiplication clamped to `UInt::max()`.
    pub fn saturating_mul(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| self.uval() * other.uval() < pow_int(2, BITS as int) ==> r.uval() == self.uval() * other.uval()
        ensures |r| self.uval() * other.uval() >= pow_int(2, BITS as int) ==> r.uval() == pow_int(2, BITS as int) - 1
    {
        switch self.checked_mul(other) {
            Some(v) => {
                return v;
            },
            None => {
                return UInt::<BITS>::max();
            },
        }
    }

    /// Returns `(wrapping_add(other), overflowed)`.
    pub fn overflowing_add(self: &UInt<BITS>, other: &UInt<BITS>) (UInt<BITS>, bool)
        ensures |r| r.1 == self.uval() + other.uval() >= pow_int(2, BITS as int)
        ensures |r| r.0.uval() + r.1 as int * pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let mut c: u64 = 0;
        let b = self.bits.add_carry(&other.bits, &mut c);
        let ov = c != 0;

        assert ov == self.uval() + other.uval() >= pow_int(2, BITS as int) && b.uval() + ov as int * pow_int(
            2,
            BITS as int,
        ) == self.uval() + other.uval() by {
            b.uval_bounds();
            self.bits.uval_bounds();
            other.bits.uval_bounds();
            mul_eq_r(ov as int, c as int, pow_int(2, BITS as int));
        };
        return (UInt::<BITS> { bits: b }, ov);
    }

    /// Returns `(wrapping_sub(other), borrowed)`.
    pub fn overflowing_sub(self: &UInt<BITS>, other: &UInt<BITS>) (UInt<BITS>, bool)
        ensures |r| r.1 == self.uval() < other.uval()
        ensures |r| r.0.uval() - r.1 as int * pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let mut b: u64 = 0;
        let res = self.bits.sub_borrow(&other.bits, &mut b);
        let ov = b != 0;
        assert ov == self.uval() < other.uval() && res.uval() - ov as int * pow_int(2, BITS as int) == self.uval() - other.uval() by {
            res.uval_bounds();
            self.bits.uval_bounds();
            other.bits.uval_bounds();
            mul_eq_r(ov as int, b as int, pow_int(2, BITS as int));
        };
        return (UInt::<BITS> { bits: res }, ov);
    }

    /// Returns `(wrapping_mul(other), overflowed)`.
    pub fn overflowing_mul(self: &UInt<BITS>, other: &UInt<BITS>) (UInt<BITS>, bool)
        ensures |r| r.1 == self.uval() * other.uval() >= pow_int(2, BITS as int)
        ensures |r| r.0.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
    {
        let mut o = false;
        let r = UInt::<BITS> { bits: self.bits.mul_wrap(&other.bits, &mut o) };
        return (r, o);
    }

    /// Raises `self` to `exp` by squaring, trapping or wrapping on overflow per build profile.
    pub fn pow(self: &UInt<BITS>, exp: u32) UInt<BITS> {
        switch self.checked_pow(exp) {
            Some(v) => {
                return v;
            },
            None => {
                unsafe sc_int_overflow("attempt to multiply with overflow".ptr());
                return self.wrapping_pow(exp);
            },
        }
    }

    /// Raises `self` to `exp` modulo `2^BITS`.
    pub fn wrapping_pow(self: &UInt<BITS>, exp: u32) UInt<BITS> {
        let mut acc = IntBits::<BITS>::from_u64(1);
        let mut base = self.bits;
        let mut e = exp;
        let mut o = false;
        while e != 0
            invariant acc.valid() && base.valid()
            decreases e
        {
            if (e & 1) != 0 {
                acc = acc.mul_wrap(&base, &mut o);
            }
            base = base.mul_wrap(&base, &mut o);
            e = e >> 1;
        }
        return UInt::<BITS> { bits: acc };
    }

    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub fn checked_pow(self: &UInt<BITS>, exp: u32) Option<UInt<BITS>> {
        let mut acc = IntBits::<BITS>::from_u64(1);
        let mut base = self.bits;
        let mut e = exp;
        let mut over = false;
        while e != 0
            invariant acc.valid() && base.valid()
            decreases e
        {
            if (e & 1) != 0 {
                acc = acc.mul_wrap(&base, &mut over);
                if over {
                    return None;
                }
            }
            e = e >> 1;
            if e == 0 {
                break;
            }
            base = base.mul_wrap(&base, &mut over);
            if over {
                return None;
            }
        }
        return Some(UInt::<BITS> { bits: acc });
    }

    /// Returns exact `|self - other|`.
    pub fn abs_diff(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| r.uval() == if self.uval() >= other.uval() {
            self.uval() - other.uval()
        } else {
            other.uval() - self.uval()
        }
    {
        if self.bits.cmp_unsigned(&other.bits) >= 0 {
            return self.wrapping_sub(other);
        }
        return other.wrapping_sub(self);
    }

    fn divmod_nonzero(self: &UInt<BITS>, other: &UInt<BITS>, rem: &mut UInt<BITS>) UInt<BITS>
        requires other.uval() != 0
        ensures |q| rem.uval() < other.uval() && q.uval() * other.uval() + rem.uval() == self.uval()
    {
        other.bits.uval_bounds();
        let mut q = IntBits::<BITS>::zero();
        let mut r = IntBits::<BITS>::zero();
        self.bits.divmod_unsigned_nonzero(&other.bits, &mut q, &mut r);
        *rem = UInt::<BITS> { bits: r };
        return UInt::<BITS> { bits: q };
    }

    /// Computes quotient and remainder in one pass, storing the remainder in `rem`.
    ///
    /// Panics: if `other` is zero.
    pub fn divmod(self: &UInt<BITS>, other: &UInt<BITS>, rem: &mut UInt<BITS>) UInt<BITS>
        panics if other.uval() == 0
        ensures |q| other.uval() > 0 ==> rem.uval() < other.uval() && q.uval() * other.uval() + rem.uval() == self.uval()
    {
        other.bits.uval_bounds();
        if other.is_zero() {
            unsafe sc_int_div_zero("attempt to divide by zero".ptr());
        }
        return self.divmod_nonzero(other, rem);
    }

    /// Returns `Some(self / other)`, or `None` if `other` is zero.
    pub fn checked_div(self: &UInt<BITS>, other: &UInt<BITS>) Option<UInt<BITS>>
        ensures |r| r.is_some() == (other.uval() != 0)
        ensures |r| switch r {
            Some(q) => other.uval() > 0 && q.uval() * other.uval() <= self.uval() && self.uval() < (q.uval() + 1) * other.uval(),
            None => true,
        }
    {
        other.bits.uval_bounds();
        if other.is_zero() {
            return None;
        }
        let mut r = UInt::<BITS>::zero();
        let q = self.divmod_nonzero(other, &mut r);
        r.bits.uval_bounds();
        assert (q.uval() + 1) * other.uval() == q.uval() * other.uval() + other.uval() by {};
        return Some(q);
    }

    /// Returns `Some(self % other)`, or `None` if `other` is zero.
    pub fn checked_rem(self: &UInt<BITS>, other: &UInt<BITS>) Option<UInt<BITS>>
        ensures |r| r.is_some() == (other.uval() != 0)
        ensures |r| switch r {
            Some(rem) => other.uval() > 0 && rem.uval() < other.uval(),
            None => true,
        }
    {
        other.bits.uval_bounds();
        if other.is_zero() {
            return None;
        }
        let mut r = UInt::<BITS>::zero();
        let _ = self.divmod_nonzero(other, &mut r);
        return Some(r);
    }

    /// Writes `self` in little-endian byte order into `out` (`out.len >= bytes()`).
    pub const fn to_le_bytes(self: &UInt<BITS>, out: []mut u8)
        panics if out.len() < UInt::<BITS>::bytes()
    {
        let nb = UInt::<BITS>::bytes();
        if out.len() < nb {
            panic("to_le_bytes: the buffer is smaller than the value");
        }
        for i in 0..nb {
            out[i] = (self.bits.get(i / 8) >> (i % 8 * 8) as u64) as u8;
        }
    }

    /// Reads a little-endian value from `b`, zero-extending short slices and ignoring excess bytes.
    pub const fn from_le_bytes(b: []u8) UInt<BITS> {
        let mut nb = UInt::<BITS>::bytes();
        if b.len() < nb {
            nb = b.len();
        }
        let mut r = UInt::<BITS>::zero();
        for i in 0..nb {
            let li = i / 8;
            r.bits.set(li, r.bits.get(li) | b[i] as u64 << (i % 8 * 8) as u64);
        }
        return r;
    }

    /// Writes `self` in big-endian byte order into `out` (`out.len >= bytes()`).
    pub const fn to_be_bytes(self: &UInt<BITS>, out: []mut u8)
        panics if out.len() < UInt::<BITS>::bytes()
    {
        let nb = UInt::<BITS>::bytes();
        if out.len() < nb {
            panic("to_be_bytes: the buffer is smaller than the value");
        }
        for i in 0..nb {
            out[nb - 1 - i] = (self.bits.get(i / 8) >> (i % 8 * 8) as u64) as u8;
        }
    }

    /// Reads a big-endian value from `b`, zero-extending short slices and ignoring excess bytes.
    pub const fn from_be_bytes(b: []u8) UInt<BITS> {
        let n = b.len();
        let mut nb = UInt::<BITS>::bytes();
        if n < nb {
            nb = n;
        }
        let mut r = UInt::<BITS>::zero();
        for i in 0..nb {
            let li = i / 8;
            r.bits.set(li, r.bits.get(li) | b[n - 1 - i] as u64 << (i % 8 * 8) as u64);
        }
        return r;
    }

    /// Formats `self` as base-10 decimal digits.
    pub fn to_string(self: &UInt<BITS>) String
        panics if true
    {
        let mut out = String::new();
        self.push_digits(&mut out, 10);
        return out;
    }

    @inline
    fn radix_chunk_params(radix: u32) (usize, u64, u64, u64)
        requires 2 <= radix && radix <= 36
        ensures |p| 1 <= p.0 && p.0 <= 64 && p.1 < 64 && p.2 >= 0x8000000000000000u64 && recip_ok(p.2, p.3)
        ensures |p| (p.2 >> p.1) as int * pow_int(2, p.1 as int) == p.2 as int
    {
        let r = radix as u64;
        let mut big = r;
        let mut k: usize = 1;
        pow2_1();
        while big <= 0xFFFFFFFFFFFFFFFF / r
            invariant big >= 2 && 1 <= k && k <= 64 && big as int >= pow_int(2, k as int - 1)
        {
            assert big as int * r as int <= 0xFFFFFFFFFFFFFFFFu64 as int by {
                mul_le_nn(big as int, (0xFFFFFFFFFFFFFFFFu64 / r) as int, r as int, r as int);
            };
            assert k < 64 && big as int * r as int >= pow_int(2, k as int) by {
                pow2_1();
                pow2_add(k as int - 1, 1);
                pow2_pos(k as int - 1);
                if k == 64 {
                    pow2_64();
                    mul_le_nn(big as int, big as int, 2, r as int);
                }
                mul_le_nn(pow_int(2, k as int - 1), big as int, 2, r as int);
            };
            big = big * r;
            k = k + 1;
        }
        let (s, dn) = norm_u64(big);
        let v = reciprocal(dn);
        return (k, s, dn, v);
    }

    fn push_dec_digits(self: &UInt<BITS>, out: &mut String)
        panics if true
    {
        if BITS <= 64 {
            out.push_u64(self.bits.get(0));
            return;
        }
        const BIG: u64 = 10000000000000000000;
        let v = reciprocal(BIG);
        let chunks: usize = (BITS / 3 + 2) / 19 + 1;
        let cap: usize = chunks * 19;
        let mut buf = Uninit::<[u8; BITS / 3 + 21]> { none: 0 };
        let p = (&mut unsafe buf.value[0]) as *mut u8;
        let mut cur = self.bits;
        let mut pos = cap;
        let mut done = false;
        assert (BIG >> 0u64) as int * pow_int(2, 0) == BIG as int by {};
        for chunk in 0..chunks
            invariant cur.valid() && pos <= cap && pos == (chunks - chunk) * 19
        {
            let mut q = IntBits::<BITS>::zero();
            let c = cur.divmod_limb(0, BIG, v, &mut q);
            if q.is_zero() {
                pos = unsafe int_dec_write_top(p, pos, c);
                done = true;
                break;
            }
            pos -= 19;
            unsafe int_dec_write_19(p + pos, c);
            cur = q;
        }
        if !done {
            panic("UInt: more digits than the buffer holds");
        }
        out.push_bytes(unsafe Slice::<u8> { ptr: p + pos, len: cap - pos });
    }

    fn push_digits(self: &UInt<BITS>, out: &mut String, radix: u32)
        requires 2 <= radix && radix <= 36
        panics if true
    {
        if radix == 10 {
            self.push_dec_digits(out);
            return;
        }
        let r = radix as u64;
        let (k, s, dn, v) = UInt::<BITS>::radix_chunk_params(radix);
        let mut buf = Uninit::<[u8; BITS + 1]> { none: 0 };
        let mut cur = self.bits;
        let mut c: u64 = 0;
        let mut m = k;
        let mut last = false;
        let mut n: usize = 0;
        for i in 0..BITS + 1
            invariant 0 <= i && i <= BITS + 1 && n <= i && cur.valid() && m <= k
        {
            if m == k {
                if last {
                    break;
                }
                let mut q = IntBits::<BITS>::zero();
                c = cur.divmod_limb(s, dn, v, &mut q);
                last = q.is_zero();
                cur = q;
                m = 0;
            }
            if last && c == 0 && m > 0 {
                break;
            }
            let d = c % r;
            c = c / r;
            if d < 10 {
                unsafe buf.value[BITS - i] = b'0' + d as u8;
            } else {
                unsafe buf.value[BITS - i] = b'a' + (d - 10) as u8;
            }
            n = i + 1;
            m = m + 1;
        }
        if !(last && (c == 0 || m == k)) {
            panic("UInt: more digits than the buffer holds");
        }
        let p = (&unsafe buf.value[0]) as *const u8;
        out.push_bytes(unsafe Slice::<u8> { ptr: p + (BITS + 1 - n), len: n });
    }

    /// Parses base-10 decimal digits into `UInt<BITS>`, returning `None` on invalid input or overflow.
    pub fn from_str(s: str) Option<UInt<BITS>> {
        return UInt::<BITS>::from_str_radix(s, 10);
    }

    /// Formats `self` in `radix` (`2..=36`, lowercase `a..=z`).
    ///
    /// Panics: if `radix < 2` or `radix > 36`.
    pub fn to_string_radix(self: &UInt<BITS>, radix: u32) String
        panics if true
    {
        if radix < 2 || radix > 36 {
            panic("radix must be between 2 and 36");
        }
        let mut out = String::new();
        self.push_digits(&mut out, radix);
        return out;
    }

    /// Parses digits in `radix` (`2..=36`, case-insensitive), returning `None` on invalid input, bad radix, or overflow.
    pub fn from_str_radix(s: str, radix: u32) Option<UInt<BITS>> {
        if radix < 2 || radix > 36 || s.len() == 0 {
            return None;
        }
        let r = radix as u64;
        let mut acc = IntBits::<BITS>::zero();
        let mut c: u64 = 0;
        let mut m: u64 = 1;
        for i in 0..s.len()
            invariant acc.valid() && 1 <= m && m <= 0xFFFFFFFFFFFFFFFF / r && c < m
        {
            let ch = s.byte_at(i);
            let mut d: u32 = 255;
            if ch >= b'0' && ch <= b'9' {
                d = ch - b'0';
            } else if ch >= b'a' && ch <= b'z' {
                d = ch - b'a' + 10;
            } else if ch >= b'A' && ch <= b'Z' {
                d = ch - b'A' + 10;
            }
            if d >= radix {
                return None;
            }
            assert m as int * r as int <= u64::MAX as int && c as int * r as int + d as int < m as int * r as int by {
                assert (u64::MAX / r) as int * r as int <= u64::MAX as int by {};
                mul_le_nn(m as int, (u64::MAX / r) as int, r as int, r as int);
                mul_le_nn(c as int, m as int - 1, r as int, r as int);
                assert (m as int - 1) * r as int == m as int * r as int - r as int by {};
            };
            c = c * r + d as u64;
            m = m * r;
            if m > 0xFFFFFFFFFFFFFFFF / r || i + 1 == s.len() {
                let mut over = false;
                acc = acc.mul_limb_add(m, c, &mut over);
                if over {
                    return None;
                }
                c = 0;
                m = 1;
            }
        }
        return Some(UInt::<BITS> { bits: acc });
    }
}

extend<const BITS: usize> UInt<BITS> as Add {
    type Output = UInt<BITS>;

    pub fn add(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| self.uval() + other.uval() < pow_int(2, BITS as int) ==> r.uval() == self.uval() + other.uval()
    {
        let (r, o) = self.overflowing_add(other);
        if o {
            unsafe sc_int_overflow("attempt to add with overflow".ptr());
        }
        return r;
    }
}

extend<const BITS: usize> UInt<BITS> as Sub {
    type Output = UInt<BITS>;

    pub fn sub(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| self.uval() >= other.uval() ==> r.uval() == self.uval() - other.uval()
    {
        let (r, o) = self.overflowing_sub(other);
        if o {
            unsafe sc_int_overflow("attempt to subtract with overflow".ptr());
        }
        return r;
    }
}

extend<const BITS: usize> UInt<BITS> as Mul {
    type Output = UInt<BITS>;

    pub fn mul(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| self.uval() * other.uval() < pow_int(2, BITS as int) ==> r.uval() == self.uval() * other.uval()
    {
        let (r, o) = self.overflowing_mul(other);
        if o {
            unsafe sc_int_overflow("attempt to multiply with overflow".ptr());
        }
        if !o {
            self.bits.uval_bounds();
            other.bits.uval_bounds();
            pow2_pos(BITS as int);
            mul_le_nn(0, self.uval(), 0, other.uval());
            div_mod_unique(self.uval() * other.uval(), pow_int(2, BITS as int), 0, self.uval() * other.uval());
        }
        return r;
    }
}

extend<const BITS: usize> UInt<BITS> as From<u64> {
    pub const fn from(v: u64) UInt<BITS>
        ensures |r| r.uval() == v as int % pow_int(2, BITS as int)
    {
        return UInt::<BITS>::from_u64(v);
    }
}

extend<const BITS: usize> UInt<BITS> as BitAnd {
    type Output = UInt<BITS>;

    pub fn bit_and(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS> {
        return UInt::<BITS> { bits: self.bits.bit_and(&other.bits) };
    }
}

extend<const BITS: usize> UInt<BITS> as BitOr {
    type Output = UInt<BITS>;

    pub fn bit_or(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS> {
        return UInt::<BITS> { bits: self.bits.bit_or(&other.bits) };
    }
}

extend<const BITS: usize> UInt<BITS> as BitXor {
    type Output = UInt<BITS>;

    pub fn bit_xor(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS> {
        return UInt::<BITS> { bits: self.bits.bit_xor(&other.bits) };
    }
}

extend<const BITS: usize> UInt<BITS> as BitNot {
    type Output = UInt<BITS>;

    pub fn bit_not(self: &UInt<BITS>) UInt<BITS>
        ensures |r| r.uval() == pow_int(2, BITS as int) - 1 - self.uval()
    {
        return UInt::<BITS> { bits: self.bits.bit_not() };
    }
}

extend<const BITS: usize> UInt<BITS> as Shl {
    type Output = UInt<BITS>;

    pub fn shl(self: &UInt<BITS>, amount: usize) UInt<BITS>
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        return UInt::<BITS> { bits: self.bits.shl(amount) };
    }
}

extend<const BITS: usize> UInt<BITS> as Shr {
    type Output = UInt<BITS>;

    pub fn shr(self: &UInt<BITS>, amount: usize) UInt<BITS>
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() / pow_int(2, amount as int)
    {
        return UInt::<BITS> { bits: self.bits.shr_logical(amount) };
    }
}

extend<const BITS: usize> UInt<BITS> as Div {
    type Output = UInt<BITS>;

    pub fn div(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        panics if other.uval() == 0
        ensures |q| other.uval() > 0 ==> q.uval() * other.uval() <= self.uval() && self.uval() < (q.uval() + 1) * other.uval()
    {
        let mut r = UInt::<BITS>::zero();
        let q = self.divmod(other, &mut r);
        r.bits.uval_bounds();
        assert (q.uval() + 1) * other.uval() == q.uval() * other.uval() + other.uval() by {};
        return q;
    }
}

extend<const BITS: usize> UInt<BITS> as Rem {
    type Output = UInt<BITS>;

    pub fn rem(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        panics if other.uval() == 0
        ensures |r| other.uval() > 0 ==> r.uval() < other.uval()
    {
        if other.is_zero() {
            unsafe sc_int_div_zero("attempt to calculate the remainder with a divisor of zero".ptr());
        }
        let mut r = UInt::<BITS>::zero();
        let _ = self.divmod_nonzero(other, &mut r);
        return r;
    }
}

extend<const BITS: usize> UInt<BITS> as Eq {
    spec fn equiv(self: &UInt<BITS>, other: &UInt<BITS>) bool {
        return self.bits == other.bits;
    }

    pub const fn eq(self: &UInt<BITS>, other: &UInt<BITS>) bool {
        return self.bits.eq_bits(&other.bits);
    }

    lemma equiv_refl(a: &UInt<BITS>) {}

    lemma equiv_sym(a: &UInt<BITS>, b: &UInt<BITS>) {}

    lemma equiv_trans(a: &UInt<BITS>, b: &UInt<BITS>, c: &UInt<BITS>) {}
}

extend<const BITS: usize> UInt<BITS> as Ord {
    pub const fn cmp(self: &UInt<BITS>, other: &UInt<BITS>) i32 {
        return self.bits.cmp_unsigned(&other.bits);
    }

    lemma less_irrefl(a: &UInt<BITS>) {}

    lemma less_trans(a: &UInt<BITS>, b: &UInt<BITS>, c: &UInt<BITS>) {}

    lemma less_total(a: &UInt<BITS>, b: &UInt<BITS>) {}

    lemma less_equiv(a: &UInt<BITS>, b: &UInt<BITS>, c: &UInt<BITS>) {}
}

spec fn limb_chunks<const BITS: usize>(b: &IntBits<BITS>, n: usize) Seq<Seq<u8>>
    decreases n
{
    return if n == 0 {
        Seq::<Seq<u8>>::empty()
    } else {
        limb_chunks(b, n - 1).push(le_u64(b.get(n - 1)))
    };
}

extend<const BITS: usize> UInt<BITS> as Hash {
    spec fn hash_chunks(self: &UInt<BITS>) Seq<Seq<u8>> {
        return limb_chunks(&self.bits, UInt::<BITS>::limbs());
    }

    lemma hash_equiv(a: &UInt<BITS>, b: &UInt<BITS>) {}

    pub fn hash_into<H: Hasher>(self: &UInt<BITS>, h: &mut H) {
        ghost let h0 = &old(*h);
        for i in 0..UInt::<BITS>::limbs()
            invariant *h == after_all(h0, limb_chunks(&self.bits, i))
        {
            after_push(h0, limb_chunks(&self.bits, i), le_u64(self.bits.get(i)));
            h.write_u64(self.bits.get(i));
        }
    }
}

extend<const BITS: usize> UInt<BITS> as Default {
    pub fn default() UInt<BITS> {
        return UInt::<BITS>::zero();
    }
}

extend<const BITS: usize> UInt<BITS> as Clone {
    pub fn clone(self: &UInt<BITS>) UInt<BITS> {
        return *self;
    }
}

extend<const BITS: usize> UInt<BITS> as Format {
    pub fn fmt(self: &UInt<BITS>) String {
        return self.to_string();
    }
}

/// Fixed-width `BITS`-bit signed two's-complement integer stored as little-endian `u64` limbs (`Copy`, zero heap allocation).
pub struct Int<const BITS: usize>
    invariant self.bits.valid()
{
    bits: IntBits<BITS>,
}

extend<const BITS: usize> Int<BITS> {
    /// Specification model returning the signed mathematical value of `self`.
    pub spec fn sval(self: &Int<BITS>) int {
        return self.bits.sval();
    }

    /// Returns the bit width `BITS`.
    pub const fn bits() usize
        ensures |r| r == BITS
    {
        return BITS;
    }

    /// Returns the byte count required to store `BITS` bits (`ceil(BITS / 8)`).
    pub const fn bytes() usize
        ensures |r| r as int == (BITS as int + 7) / 8
    {
        return BITS / 8 + (BITS % 8 + 7) / 8;
    }

    /// Returns the number of 64-bit limbs (`ceil(BITS / 64)`).
    pub const fn limbs() usize
        ensures |r| r as int == (BITS as int + 63) / 64
    {
        return IntBits::<BITS>::nlimbs();
    }

    const fn from_bits(b: IntBits<BITS>) Int<BITS>
        requires b.valid()
        ensures |r| r.bits == b
    {
        return Int::<BITS> { bits: b };
    }

    /// Returns `0`.
    pub const fn zero() Int<BITS>
        ensures |r| r.bits.uval() == 0 && r.sval() == 0
    {
        static_assert(BITS >= 1, "an integer width must be positive");
        let b = IntBits::<BITS> {};
        assert b.valid() && b.uval() == 0 && b.sval() == 0 by {
            b.zero_struct_ok();
            if BITS % 64 != 0 {
                pow2_pos((BITS % 64) as int);
            }
            b.limbs_val_zero_range(IntBits::<BITS>::nlimbs());
            pow2_pos((BITS - 1) as int);
        };
        return Int::<BITS> { bits: b };
    }

    /// Returns `1`.
    pub const fn one() Int<BITS>
        ensures |r| r.bits.uval() == 1
    {
        static_assert(BITS >= 1, "an integer width must be positive");
        let mut b = IntBits::<BITS>::zero();
        ghost let b0 = b;
        assert BITS >= 1 && BITS <= isize::MAX as usize by {
            IntBits::<BITS>::bits_width_ok();
        };
        b.set_limb_raw(0, 1);
        b.one_ok(&b0);
        return Int::<BITS> { bits: b };
    }

    /// Returns the minimum two's-complement value (`-2^(BITS - 1)`).
    pub const fn min() Int<BITS> {
        let mut b = IntBits::<BITS>::zero();
        b.set_bit(BITS - 1, true);
        return Int::<BITS> { bits: b };
    }

    /// Returns the maximum two's-complement value (`2^(BITS - 1) - 1`).
    pub const fn max() Int<BITS>
        ensures |r| r.bits.uval() == pow_int(2, BITS as int - 1) - 1
    {
        let all1 = IntBits::<BITS>::zero().bit_not();
        let res = all1.shr_logical(1);
        assert res.uval() == pow_int(2, BITS as int - 1) - 1 by {
            pow2_1();
            if BITS == 1 {
                assert all1.uval() == 1 by {};
                div_mod_unique(1, 2, 0, 1);
            } else {
                pow2_add(BITS as int - 1, 1);
                pow2_pos(BITS as int - 1);
                let h = pow_int(2, BITS as int - 1);
                assert pow_int(2, BITS as int) == h * 2 && all1.uval() == (h - 1) * 2 + 1 by {};
                div_mod_unique(all1.uval(), 2, h - 1, 1);
            }
        };
        return Int::<BITS> { bits: res };
    }

    /// Constructs an `Int<BITS>` by sign-extending or truncating `v`.
    pub const fn from_i64(v: i64) Int<BITS>
        ensures |r| (BITS >= 64 ==> r.bits.limbs[0] == v as u64) && (BITS < 64 ==> r.bits.limbs[0] == (v as u64 & IntBits::<
            BITS
        >::top_mask()))
    {
        static_assert(BITS >= 1, "an integer width must be positive");
        assert BITS >= 1 && BITS <= isize::MAX as usize by {
            IntBits::<BITS>::bits_width_ok();
        };
        let mut b = IntBits::<BITS> {};
        if BITS < 64 {
            b.limbs[0] = v as u64 & IntBits::<BITS>::top_mask();
            assert b.valid() by {
                mask_pow2_mod(v as u64, (BITS % 64) as u64);
                assert BITS / 64 == 0 && BITS % 64 == BITS && b.limbs[BITS / 64] == b.limbs[0] && IntBits::<BITS>::top_mask() == (1u64 << (BITS % 64) as u64) - 1 by {};
            };
            return Int::<BITS> { bits: b };
        }
        let l0 = v as u64;
        b.limbs[0] = l0;
        if BITS == 128 {
            let i1: usize = 1;
            b.limbs[i1] = (v >> 63) as u64;
            return Int::<BITS> { bits: b };
        }
        if v < 0 {
            let n = BITS / 64 + (BITS % 64 + 63) / 64;
            if n == 4 && BITS % 64 == 0 {
                let i1: usize = 1;
                let i2: usize = 2;
                let i3: usize = 3;
                b.limbs[i1] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i2] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i3] = 0xFFFFFFFFFFFFFFFF;
                return Int::<BITS> { bits: b };
            }
            if n == 9 && BITS % 64 == 0 {
                let i1: usize = 1;
                let i2: usize = 2;
                let i3: usize = 3;
                let i4: usize = 4;
                let i5: usize = 5;
                let i6: usize = 6;
                let i7: usize = 7;
                let i8: usize = 8;
                b.limbs[i1] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i2] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i3] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i4] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i5] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i6] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i7] = 0xFFFFFFFFFFFFFFFF;
                b.limbs[i8] = 0xFFFFFFFFFFFFFFFF;
                return Int::<BITS> { bits: b };
            }
            if BITS % 64 != 0 {
                assert BITS / 64 >= 1 && BITS / 64 < IntBits::<BITS>::nlimbs() by {
                    nlimbs_split(BITS);
                };
                b.limbs[BITS / 64] = 0;
                assert b.valid() && b.limbs[0] == l0 by {
                    pow2_pos((BITS % 64) as int);
                };
            }
            for i in 1..n
                invariant 1 <= i && i <= n && b.valid() && b.limbs[0] == l0
            {
                assert i != 0 && i < IntBits::<BITS>::nlimbs() by {
                    nlimbs_split(BITS);
                };
                if i + 1 == n {
                    b.limbs[i] = IntBits::<BITS>::top_mask();
                    if BITS % 64 != 0 {
                        shl1_eq_pow2((BITS % 64) as u64);
                        assert i == BITS / 64 && b.limbs[BITS / 64] as int < pow_int(2, (BITS % 64) as int) by {};
                    }
                } else {
                    if BITS % 64 != 0 {
                        assert i < BITS / 64 && i != BITS / 64 by {};
                    }
                    b.limbs[i] = 0xFFFFFFFFFFFFFFFF;
                }
            }
            return Int::<BITS> { bits: b };
        }
        if BITS % 64 != 0 {
            assert BITS / 64 >= 1 && BITS / 64 < IntBits::<BITS>::nlimbs() by {
                nlimbs_split(BITS);
            };
            b.limbs[BITS / 64] = 0;
            assert b.valid() && b.limbs[0] == l0 by {
                pow2_pos((BITS % 64) as int);
            };
        }
        return Int::<BITS> { bits: b };
    }

    /// Returns the low 64 bits as `i64` (sign-extending when `BITS < 64`).
    pub const fn to_i64(self: &Int<BITS>) i64 {
        if BITS < 64 {
            let sh = (64 - BITS) as u64;
            return (self.bits.limbs[0] << sh) as i64 >> sh as i64;
        }
        return self.bits.limbs[0] as i64;
    }

    /// Returns `true` if `self` fits losslessly in an `i64`.
    pub const fn in_i64(self: &Int<BITS>) bool
        ensures |_| true
    {
        let n = Int::<BITS>::limbs();
        if n <= 1 {
            return true;
        }
        let fill = (self.bits.limbs[0] as i64 >> 63) as u64;
        let top_fill = fill & IntBits::<BITS>::top_mask();
        if n == 4 {
            return (self.bits.get(1) ^ fill | self.bits.get(2) ^ fill | self.bits.get(3) ^ top_fill) == 0;
        }
        if n == 9 {
            return (self.bits.get(1) ^ fill | self.bits.get(2) ^ fill | self.bits.get(3) ^ fill | self.bits.get(4) ^ fill | self.bits.get(
                5,
            ) ^ fill | self.bits.get(6) ^ fill | self.bits.get(7) ^ fill | self.bits.get(8) ^ top_fill) == 0;
        }
        for i in 1..n - 1 {
            if self.bits.limbs[i] != fill {
                return false;
            }
        }
        return self.bits.limbs[n - 1] == top_fill;
    }

    /// Returns 64-bit limb `i` (least significant first), or `0` if `i >= limbs()`.
    @inline
    pub const fn limb(self: &Int<BITS>, i: usize) u64
        ensures |r| (i >= Int::<BITS>::limbs() ==> r == 0) && (i < Int::<BITS>::limbs() ==> r == self.bits.limbs[i])
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if i >= n {
            return 0;
        }
        return self.bits.limbs[i];
    }

    /// Overwrites 64-bit limb `i`, masking bits above `BITS`.
    pub const fn set_limb(self: &mut Int<BITS>, i: usize, v: u64) {
        self.bits.set(i, v);
    }

    /// Returns `true` if every bit is `0`.
    pub const fn is_zero(self: &Int<BITS>) bool
        ensures |r| r == (self.bits.uval() == 0)
    {
        return self.bits.is_zero();
    }

    /// Returns `true` if the sign bit (`BITS - 1`) is set.
    pub const fn is_negative(self: &Int<BITS>) bool {
        return (self.bits.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0;
    }

    /// Returns `true` if bit `i` (`0` = least significant) is set (`false` for `i >= BITS`).
    pub const fn bit(self: &Int<BITS>, i: usize) bool {
        return self.bits.bit(i) != 0;
    }

    /// Returns the number of set (`1`) bits in the two's-complement encoding.
    pub const fn count_ones(self: &Int<BITS>) usize
        ensures |r| r <= BITS
    {
        return self.to_unsigned().count_ones();
    }

    /// Returns the number of clear (`0`) bits in the two's-complement encoding.
    pub const fn count_zeros(self: &Int<BITS>) usize
        ensures |r| r <= BITS
    {
        return BITS - self.count_ones();
    }

    /// Returns the number of leading zero bits (`BITS` for zero).
    pub const fn leading_zeros(self: &Int<BITS>) usize
        ensures |r| r <= BITS
    {
        return self.to_unsigned().leading_zeros();
    }

    /// Returns the number of trailing zero bits (`BITS` for zero).
    pub const fn trailing_zeros(self: &Int<BITS>) usize
        ensures |r| r <= BITS
    {
        let nl = BITS / 64 + (BITS % 64 + 63) / 64;
        for i in 0..nl
            invariant 0 <= i && i <= nl && nl == Int::<BITS>::limbs()
        {
            let l = self.bits.limbs[i];
            if l != 0 {
                let tz = l.trailing_zeros();
                if i + 1 == nl && BITS % 64 != 0 {
                    ctz_lt_pow2(l, BITS % 64);
                    assert i == BITS / 64 && i * 64 + tz < BITS by {};
                } else {
                    assert (i + 1) * 64 <= BITS by {};
                }
                return i * 64 + tz;
            }
        }
        return BITS;
    }

    /// Rotates all `BITS` bits left by `amount % BITS`.
    pub const fn rotate_left(self: &Int<BITS>, amount: usize) Int<BITS> {
        let u = self.to_unsigned().rotate_left(amount);
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Rotates all `BITS` bits right by `amount % BITS`.
    pub const fn rotate_right(self: &Int<BITS>, amount: usize) Int<BITS> {
        let u = self.to_unsigned().rotate_right(amount);
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Reverses byte order across the `bytes()` storage bytes.
    pub const fn swap_bytes(self: &Int<BITS>) Int<BITS> {
        let u = self.to_unsigned().swap_bytes();
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Reverses bit order across all `BITS` bits.
    pub const fn reverse_bits(self: &Int<BITS>) Int<BITS> {
        let u = self.to_unsigned().reverse_bits();
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Returns `-1`, `0`, or `1` according to the sign of `self`.
    pub const fn signum(self: &Int<BITS>) Int<BITS> {
        if self.is_negative() {
            return Int::<BITS>::from_i64(-1);
        }
        if self.is_zero() {
            return Int::<BITS>::zero();
        }
        return Int::<BITS>::one();
    }

    /// Returns exact `|self - other|` as `UInt<BITS>` without overflow.
    pub fn abs_diff(self: &Int<BITS>, other: &Int<BITS>) UInt<BITS> {
        if self.cmp(other) >= 0 {
            return self.wrapping_sub(other).to_unsigned();
        }
        return other.wrapping_sub(self).to_unsigned();
    }

    /// Sign-extends `v` from narrower-or-equal width `M` into `Int<BITS>`.
    pub const fn widen<const M: usize>(v: &Int<M>) Int<BITS> {
        static_assert(M <= BITS, "widen: the target must be at least as wide as the source");
        return Int::<BITS>::cast_signed(v);
    }

    /// Converts `self` to the nearest `f64` (round-to-nearest-even).
    pub fn to_f64(self: &Int<BITS>) f64 {
        if self.is_negative() {
            return 0.0 - self.wrapping_neg().to_unsigned().to_f64();
        }
        return self.to_unsigned().to_f64();
    }

    /// Converts `self` to the nearest `f32` (round-to-nearest-even).
    pub fn to_f32(self: &Int<BITS>) f32 {
        if self.is_negative() {
            return 0.0f32 - self.wrapping_neg().to_unsigned().to_f32();
        }
        return self.to_unsigned().to_f32();
    }

    /// Truncates `v` toward zero into `Int<BITS>`, saturating at `min()`/`max()` and mapping NaN to `0`.
    pub fn from_f64(v: f64) Int<BITS> {
        if !(v == v) {
            return Int::<BITS>::zero();
        }
        let lim = UInt::<BITS>::one().shl(BITS - 1);
        if v < 0.0 {
            let mag = UInt::<BITS>::from_f64(0.0 - v);
            if mag > lim {
                return Int::<BITS>::min();
            }
            return Int::<BITS>::from_unsigned(&mag).wrapping_neg();
        }
        let mag = UInt::<BITS>::from_f64(v);
        if !(mag < lim) {
            return Int::<BITS>::max();
        }
        return Int::<BITS>::from_unsigned(&mag);
    }

    /// Converts `Int<M>` to `Int<BITS>` by truncating or sign-extending.
    pub const fn cast_signed<const M: usize>(v: &Int<M>) Int<BITS> {
        let fill = if v.is_negative() {
            0xFFFFFFFFFFFFFFFFu64
        } else {
            0u64
        };
        let mut r = Int::<BITS>::zero();
        for i in 0..Int::<BITS>::limbs() {
            if i < Int::<M>::limbs() {
                r.set_limb(i, v.limb(i));
            } else {
                r.set_limb(i, fill);
            }
        }
        if fill != 0 && M % 64 != 0 && M < BITS {
            r.set_limb(M / 64, v.limb(M / 64) | fill << (M % 64) as u64);
        }
        return r;
    }

    /// Converts `UInt<M>` to `Int<BITS>` by truncating or zero-extending.
    pub const fn cast_unsigned<const M: usize>(v: &UInt<M>) Int<BITS> {
        let mut r = Int::<BITS>::zero();
        for i in 0..Int::<BITS>::limbs() {
            if i < UInt::<M>::limbs() {
                r.set_limb(i, v.limb(i));
            }
        }
        return r;
    }

    /// Reinterprets the two's-complement bits of `self` as `UInt<BITS>`.
    pub const fn to_unsigned(self: &Int<BITS>) UInt<BITS>
        ensures |r| r.bits == self.bits
    {
        return UInt::<BITS>::from_bits(self.bits);
    }

    /// Reinterprets the bits of `v` as two's-complement `Int<BITS>`.
    pub const fn from_unsigned(v: &UInt<BITS>) Int<BITS>
        ensures |r| r.bits == v.bits
    {
        return Int::<BITS>::from_bits(v.raw());
    }

    /// Addition modulo `2^BITS`.
    pub fn wrapping_add(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        ensures |r| self.bits.uval() + other.bits.uval() < pow_int(2, BITS as int) ==> r.bits.uval() == self.bits.uval() + other.bits.uval()
        ensures |r| self.bits.uval() + other.bits.uval() >= pow_int(2, BITS as int) ==> r.bits.uval() == self.bits.uval() + other.bits.uval() - pow_int(
            2,
            BITS as int,
        )
    {
        let mut c: u64 = 0;
        let b = self.bits.add_carry(&other.bits, &mut c);

        assert (self.bits.uval() + other.bits.uval() < pow_int(2, BITS as int) ==> b.uval() == self.bits.uval() + other.bits.uval()) && (self.bits.uval() + other.bits.uval() >= pow_int(
            2,
            BITS as int,
        ) ==> b.uval() == self.bits.uval() + other.bits.uval() - pow_int(2, BITS as int)) by {
            b.uval_bounds();
            self.bits.uval_bounds();
            other.bits.uval_bounds();
        };
        return Int::<BITS> { bits: b };
    }

    /// Subtraction modulo `2^BITS`.
    pub fn wrapping_sub(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        ensures |r| self.bits.uval() >= other.bits.uval() ==> r.bits.uval() == self.bits.uval() - other.bits.uval()
        ensures |r| self.bits.uval() < other.bits.uval() ==> r.bits.uval() == self.bits.uval() - other.bits.uval() + pow_int(
            2,
            BITS as int,
        )
    {
        let mut b: u64 = 0;
        let res = self.bits.sub_borrow(&other.bits, &mut b);

        assert (self.bits.uval() >= other.bits.uval() ==> res.uval() == self.bits.uval() - other.bits.uval()) && (self.bits.uval() < other.bits.uval() ==> res.uval() == self.bits.uval() - other.bits.uval() + pow_int(
            2,
            BITS as int,
        )) by {
            res.uval_bounds();
            self.bits.uval_bounds();
            other.bits.uval_bounds();
        };
        return Int::<BITS> { bits: res };
    }

    /// Multiplication modulo `2^BITS`.
    pub fn wrapping_mul(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        ensures |r| r.bits.uval() == self.bits.uval() * other.bits.uval() % pow_int(2, BITS as int)
    {
        let mut o = false;
        return Int::<BITS> { bits: self.bits.mul_wrap(&other.bits, &mut o) };
    }

    /// Two's-complement negation modulo `2^BITS` (`min()` wraps to `min()`).
    pub fn wrapping_neg(self: &Int<BITS>) Int<BITS>
        ensures |r| (self.bits.uval() == 0 ==> r.bits.uval() == 0) && (self.bits.uval() > 0 ==> r.bits.uval() == pow_int(
            2,
            BITS as int,
        ) - self.bits.uval())
    {
        return Int::<BITS> { bits: self.bits.negate() };
    }

    /// Returns `Some(self + other)`, or `None` on signed overflow.
    pub fn checked_add(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>> {
        let r = self.wrapping_add(other);
        let sa = self.is_negative();
        let sb = other.is_negative();
        if sa == sb && r.is_negative() != sa {
            return None;
        }
        return Some(r);
    }

    /// Returns `Some(self - other)`, or `None` on signed overflow.
    pub fn checked_sub(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>> {
        let r = self.wrapping_sub(other);
        let sa = self.is_negative();
        let sb = other.is_negative();
        if sa != sb && r.is_negative() != sa {
            return None;
        }
        return Some(r);
    }

    /// Returns `Some(-self)`, or `None` when `self == min()`.
    pub fn checked_neg(self: &Int<BITS>) Option<Int<BITS>> {
        let mn = Int::<BITS>::min();
        if self.eq(&mn) {
            return None;
        }
        return Some(self.wrapping_neg());
    }

    /// Returns `Some(self * other)`, or `None` on signed overflow.
    pub fn checked_mul(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>> {
        let mut over = false;
        let r = self.mul_over(other, &mut over);
        if over {
            return None;
        }
        return Some(r);
    }

    @always_inline
    fn mul_over(self: &Int<BITS>, other: &Int<BITS>, overflow: *mut bool) Int<BITS> {
        if BITS >= 128 {
            let nl = IntBits::<BITS>::nlimbs();
            let a0 = self.bits.get(0);
            let b0 = other.bits.get(0);
            let a_fill = (a0 as i64 >> 63) as u64;
            let b_fill = (b0 as i64 >> 63) as u64;
            let mut small = true;
            for i in 1..nl {
                if self.bits.get(i) != a_fill || other.bits.get(i) != b_fill {
                    small = false;
                    break;
                }
            }
            if small {
                let mut hi: u64 = 0;
                let lo = mul_wide(a0, b0, &mut hi);
                let shi = hi.wrapping_sub(a_fill & b0).wrapping_sub(b_fill & a0);
                let mut r = Int::<BITS>::zero();
                r.bits.set(0, lo);
                r.bits.set(1, shi);
                if BITS > 128 {
                    let sign = (shi as i64 >> 63) as u64;
                    for i in 2..nl {
                        r.bits.set(i, sign);
                    }
                    if BITS % 64 != 0 {
                        r.bits.set(BITS / 64, sign & IntBits::<BITS>::top_mask());
                    }
                }
                unsafe *overflow = false;
                return r;
            }
        }
        return self.mul_over_general(other, overflow);
    }

    fn mul_over_general(self: &Int<BITS>, other: &Int<BITS>, overflow: *mut bool) Int<BITS> {
        let neg = self.is_negative() != other.is_negative();
        let ma = if self.is_negative() {
            self.wrapping_neg()
        } else {
            *self
        };
        let mb = if other.is_negative() {
            other.wrapping_neg()
        } else {
            *other
        };
        let mut over = false;
        let mut r = Int::<BITS> { bits: ma.bits.mul_wrap(&mb.bits, &mut over) };
        if neg {
            r = r.wrapping_neg();
        }
        unsafe *overflow = over || !r.is_zero() && r.is_negative() != neg;
        return r;
    }

    /// Signed addition clamped to `[min(), max()]`.
    pub fn saturating_add(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        switch self.checked_add(other) {
            Some(v) => {
                return v;
            },
            None => {
                if self.is_negative() {
                    return Int::<BITS>::min();
                }
                return Int::<BITS>::max();
            },
        }
    }

    /// Signed subtraction clamped to `[min(), max()]`.
    pub fn saturating_sub(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        switch self.checked_sub(other) {
            Some(v) => {
                return v;
            },
            None => {
                if self.is_negative() {
                    return Int::<BITS>::min();
                }
                return Int::<BITS>::max();
            },
        }
    }

    /// Signed multiplication clamped to `[min(), max()]`.
    pub fn saturating_mul(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        switch self.checked_mul(other) {
            Some(v) => {
                return v;
            },
            None => {
                if self.is_negative() != other.is_negative() {
                    return Int::<BITS>::min();
                }
                return Int::<BITS>::max();
            },
        }
    }

    /// Returns `(wrapping_add(other), overflowed)`.
    pub fn overflowing_add(self: &Int<BITS>, other: &Int<BITS>) (Int<BITS>, bool) {
        let r = self.wrapping_add(other);
        let sa = self.is_negative();
        return (r, sa == other.is_negative() && r.is_negative() != sa);
    }

    /// Returns `(wrapping_sub(other), overflowed)`.
    pub fn overflowing_sub(self: &Int<BITS>, other: &Int<BITS>) (Int<BITS>, bool) {
        let r = self.wrapping_sub(other);
        let sa = self.is_negative();
        return (r, sa != other.is_negative() && r.is_negative() != sa);
    }

    /// Returns `(wrapping_mul(other), overflowed)`.
    pub fn overflowing_mul(self: &Int<BITS>, other: &Int<BITS>) (Int<BITS>, bool) {
        let mut over = false;
        let r = self.mul_over(other, &mut over);
        return (r, over);
    }

    /// Raises `self` to `exp` by squaring, trapping or wrapping on overflow per build profile.
    pub fn pow(self: &Int<BITS>, exp: u32) Int<BITS> {
        switch self.checked_pow(exp) {
            Some(v) => {
                return v;
            },
            None => {
                unsafe sc_int_overflow("attempt to multiply with overflow".ptr());
                let u = self.to_unsigned().wrapping_pow(exp);
                return Int::<BITS>::from_unsigned(&u);
            },
        }
    }

    /// Returns `Some(self^exp)`, or `None` on signed overflow.
    pub fn checked_pow(self: &Int<BITS>, exp: u32) Option<Int<BITS>> {
        let mut acc = Int::<BITS>::one();
        let mut base = *self;
        let mut e = exp;
        let mut over = false;
        while e != 0
            decreases e
        {
            if (e & 1) != 0 {
                let next = acc.mul_over(&base, &mut over);
                if over {
                    return None;
                }
                acc = next;
            }
            e = e >> 1;
            if e == 0 {
                break;
            }
            let next_b = base.mul_over(&base, &mut over);
            if over {
                return None;
            }
            base = next_b;
        }
        return Some(acc);
    }

    /// Returns `|self|`; traps or wraps on `min()` per build profile.
    pub fn abs(self: &Int<BITS>) Int<BITS> {
        if !self.is_negative() {
            return *self;
        }
        switch self.checked_neg() {
            Some(v) => {
                return v;
            },
            None => {
                unsafe sc_int_overflow("attempt to negate with overflow".ptr());
                return *self;
            },
        }
    }

    @always_inline
    fn divmod_unchecked(self: &Int<BITS>, other: &Int<BITS>, rem: &mut Int<BITS>) Int<BITS>
        requires other.bits.uval() != 0 && !(self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval())
    {
        other.bits.uval_bounds();
        if BITS > 64 && self.in_i64() && other.in_i64() {
            let a = self.to_i64();
            let b = other.to_i64();
            if b != 0 && (a != i64::MIN || b != -1) {
                *rem = Int::<BITS>::from_i64(a % b);
                return Int::<BITS>::from_i64(a / b);
            }
        }
        let neg_a = self.is_negative();
        let neg_b = other.is_negative();
        let ua = if neg_a {
            self.wrapping_neg().to_unsigned()
        } else {
            self.to_unsigned()
        };
        let ub = if neg_b {
            other.wrapping_neg().to_unsigned()
        } else {
            other.to_unsigned()
        };
        assert ub.uval() != 0 by {
            pow2_pos(BITS as int);
        };
        let mut ur = UInt::<BITS>::zero();
        let uq = ua.divmod_nonzero(&ub, &mut ur);
        let mut q = Int::<BITS>::from_unsigned(&uq);
        let mut r = Int::<BITS>::from_unsigned(&ur);
        if neg_a != neg_b {
            q = q.wrapping_neg();
        }
        if neg_a {
            r = r.wrapping_neg();
        }
        *rem = r;
        return q;
    }

    /// Computes truncating quotient and remainder in one pass, storing the remainder in `rem`.
    ///
    /// Panics: if `other` is zero or on `min() / -1`.
    @always_inline
    pub fn divmod(self: &Int<BITS>, other: &Int<BITS>, rem: &mut Int<BITS>) Int<BITS>
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        if other.is_zero() {
            unsafe sc_int_div_zero("attempt to divide by zero".ptr());
        }
        if self.is_min_by_neg1(other) {
            unsafe sc_int_div_overflow("attempt to divide with overflow".ptr());
        }
        return self.divmod_unchecked(other, rem);
    }

    const fn is_min_by_neg1(self: &Int<BITS>, other: &Int<BITS>) bool
        ensures |r| r == (self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<BITS>::from_i64(
            -1,
        ).bits.uval())
    {
        let mn = Int::<BITS>::min();
        let neg1 = Int::<BITS>::from_i64(-1);
        return self.bits.eq_bits(&mn.bits) && other.bits.eq_bits(&neg1.bits);
    }

    const fn rem_traps(self: &Int<BITS>, other: &Int<BITS>)
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
        ensures other.bits.uval() != 0 && !(self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval())
    {
        if other.is_zero() {
            unsafe sc_int_div_zero("attempt to calculate the remainder with a divisor of zero".ptr());
        }
        if self.is_min_by_neg1(other) {
            unsafe sc_int_div_overflow("attempt to calculate the remainder with overflow".ptr());
        }
    }

    /// Returns truncating quotient `Some(self / other)`, or `None` for zero divisor or `min() / -1`.
    pub fn checked_div(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>>
        ensures |r| r.is_some() == (other.bits.uval() != 0 && !(self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()))
    {
        if other.is_zero() || self.is_min_by_neg1(other) {
            return None;
        }
        let mut r = Int::<BITS>::zero();
        return Some(self.divmod_unchecked(other, &mut r));
    }

    /// Returns truncating remainder `Some(self % other)`, or `None` for zero divisor or `min() % -1`.
    pub fn checked_rem(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>>
        ensures |r| r.is_some() == (other.bits.uval() != 0 && !(self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()))
    {
        if other.is_zero() || self.is_min_by_neg1(other) {
            return None;
        }
        let mut r = Int::<BITS>::zero();
        let _ = self.divmod_unchecked(other, &mut r);
        return Some(r);
    }

    /// Euclidean division yielding a non-negative remainder in `[0, |other|)`.
    ///
    /// Panics: if `other` is zero or on `min() / -1`.
    pub fn div_euclid(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        let mut r = Int::<BITS>::zero();
        let q = self.divmod(other, &mut r);
        if r.is_negative() {
            let one = Int::<BITS>::one();
            if other.is_negative() {
                return q.wrapping_add(&one);
            }
            return q.wrapping_sub(&one);
        }
        return q;
    }

    /// Non-negative Euclidean remainder in `[0, |other|)`.
    ///
    /// Panics: if `other` is zero or on `min() % -1`.
    pub fn rem_euclid(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        self.rem_traps(other);
        let mut r = Int::<BITS>::zero();
        let _ = self.divmod_unchecked(other, &mut r);
        if r.is_negative() {
            if other.is_negative() {
                return r.wrapping_sub(other);
            }
            return r.wrapping_add(other);
        }
        return r;
    }

    /// Writes two's-complement bytes in little-endian order into `out` (`out.len >= bytes()`).
    pub const fn to_le_bytes(self: &Int<BITS>, out: []mut u8)
        panics if out.len() < Int::<BITS>::bytes()
    {
        self.to_unsigned().to_le_bytes(out);
    }

    /// Reads little-endian bytes from `b`, zero-extending short slices and ignoring excess bytes.
    pub const fn from_le_bytes(b: []u8) Int<BITS> {
        let u = UInt::<BITS>::from_le_bytes(b);
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Writes two's-complement bytes in big-endian order into `out` (`out.len >= bytes()`).
    pub const fn to_be_bytes(self: &Int<BITS>, out: []mut u8)
        panics if out.len() < Int::<BITS>::bytes()
    {
        self.to_unsigned().to_be_bytes(out);
    }

    /// Reads big-endian bytes from `b`, zero-extending short slices and ignoring excess bytes.
    pub const fn from_be_bytes(b: []u8) Int<BITS> {
        let u = UInt::<BITS>::from_be_bytes(b);
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Formats `self` in base 10 with a leading `-` when negative.
    pub fn to_string(self: &Int<BITS>) String
        panics if true
    {
        return self.to_string_radix(10);
    }

    /// Parses an optionally signed base-10 integer, returning `None` on invalid input or out-of-range value.
    pub fn from_str(s: str) Option<Int<BITS>> {
        return Int::<BITS>::from_str_radix(s, 10);
    }

    /// Formats `self` in `radix` (`2..=36`) with a leading `-` when negative.
    ///
    /// Panics: if `radix < 2` or `radix > 36`.
    pub fn to_string_radix(self: &Int<BITS>, radix: u32) String
        panics if true
    {
        if !self.is_negative() {
            return self.to_unsigned().to_string_radix(radix);
        }
        if radix < 2 || radix > 36 {
            panic("radix must be between 2 and 36");
        }
        let mut out = String::from_str("-");
        self.wrapping_neg().to_unsigned().push_digits(&mut out, radix);
        return out;
    }

    /// Parses an optionally signed integer in `radix` (`2..=36`, case-insensitive), returning `None` on invalid input or overflow.
    pub fn from_str_radix(s: str, radix: u32) Option<Int<BITS>> {
        if s.len() == 0 {
            return None;
        }
        let neg = s.byte_at(0) == b'-';
        let body = if neg || s.byte_at(0) == b'+' {
            s.slice(1, s.len())
        } else {
            s
        };
        switch UInt::<BITS>::from_str_radix(body, radix) {
            Some(u) => {
                let v = Int::<BITS>::from_unsigned(&u);
                if neg {
                    let mn = Int::<BITS>::min();
                    if v.is_negative() && !v.eq(&mn) {
                        return None;
                    }
                    return Some(v.wrapping_neg());
                }
                if v.is_negative() {
                    return None;
                }
                return Some(v);
            },
            None => {
                return Option::<Int<BITS>>::None;
            },
        }
    }
}

extend<const BITS: usize> Int<BITS> as Add {
    type Output = Int<BITS>;

    pub fn add(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        switch self.checked_add(other) {
            Some(v) => {
                return v;
            },
            None => {
                unsafe sc_int_overflow("attempt to add with overflow".ptr());
                return self.wrapping_add(other);
            },
        }
    }
}

extend<const BITS: usize> Int<BITS> as Sub {
    type Output = Int<BITS>;

    pub fn sub(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        switch self.checked_sub(other) {
            Some(v) => {
                return v;
            },
            None => {
                unsafe sc_int_overflow("attempt to subtract with overflow".ptr());
                return self.wrapping_sub(other);
            },
        }
    }
}

extend<const BITS: usize> Int<BITS> as Mul {
    type Output = Int<BITS>;

    @always_inline
    pub fn mul(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        let mut over = false;
        let r = self.mul_over(other, &mut over);
        if over {
            unsafe sc_int_overflow("attempt to multiply with overflow".ptr());
        }
        return r;
    }
}

extend<const BITS: usize> Int<BITS> as From<i64> {
    pub const fn from(v: i64) Int<BITS>
        ensures |r| (BITS >= 64 ==> r.bits.limbs[0] == v as u64) && (BITS < 64 ==> r.bits.limbs[0] == (v as u64 & IntBits::<
            BITS
        >::top_mask()))
    {
        return Int::<BITS>::from_i64(v);
    }
}

extend<const BITS: usize> Int<BITS> as BitAnd {
    type Output = Int<BITS>;

    pub fn bit_and(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        return Int::<BITS> { bits: self.bits.bit_and(&other.bits) };
    }
}

extend<const BITS: usize> Int<BITS> as BitOr {
    type Output = Int<BITS>;

    pub fn bit_or(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        return Int::<BITS> { bits: self.bits.bit_or(&other.bits) };
    }
}

extend<const BITS: usize> Int<BITS> as BitXor {
    type Output = Int<BITS>;

    pub fn bit_xor(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        return Int::<BITS> { bits: self.bits.bit_xor(&other.bits) };
    }
}

extend<const BITS: usize> Int<BITS> as BitNot {
    type Output = Int<BITS>;

    pub fn bit_not(self: &Int<BITS>) Int<BITS> {
        return Int::<BITS> { bits: self.bits.bit_not() };
    }
}

extend<const BITS: usize> Int<BITS> as Shl {
    type Output = Int<BITS>;

    pub fn shl(self: &Int<BITS>, amount: usize) Int<BITS>
        ensures |r| amount >= BITS ==> r.bits.uval() == 0
        ensures |r| amount < BITS ==> r.bits.uval() == self.bits.uval() * pow_int(2, amount as int) % pow_int(
            2,
            BITS as int,
        )
    {
        return Int::<BITS> { bits: self.bits.shl(amount) };
    }
}

extend<const BITS: usize> Int<BITS> as Shr {
    type Output = Int<BITS>;

    pub fn shr(self: &Int<BITS>, amount: usize) Int<BITS>
        ensures |r| amount >= BITS ==> r.sval() == if self.sval() < 0 {
            -1
        } else {
            0
        }
        ensures |r| amount < BITS ==> r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        return Int::<BITS> { bits: self.bits.shr_arith(amount) };
    }
}

extend<const BITS: usize> Int<BITS> as Div {
    type Output = Int<BITS>;

    pub fn div(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        let mut r = Int::<BITS>::zero();
        return self.divmod(other, &mut r);
    }
}

extend<const BITS: usize> Int<BITS> as Rem {
    type Output = Int<BITS>;

    pub fn rem(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        self.rem_traps(other);
        let mut r = Int::<BITS>::zero();
        let _ = self.divmod_unchecked(other, &mut r);
        return r;
    }
}

extend<const BITS: usize> Int<BITS> as Eq {
    spec fn equiv(self: &Int<BITS>, other: &Int<BITS>) bool {
        return self.bits == other.bits;
    }

    pub const fn eq(self: &Int<BITS>, other: &Int<BITS>) bool {
        return self.bits.eq_bits(&other.bits);
    }

    lemma equiv_refl(a: &Int<BITS>) {}

    lemma equiv_sym(a: &Int<BITS>, b: &Int<BITS>) {}

    lemma equiv_trans(a: &Int<BITS>, b: &Int<BITS>, c: &Int<BITS>) {}
}

extend<const BITS: usize> Int<BITS> as Ord {
    pub const fn cmp(self: &Int<BITS>, other: &Int<BITS>) i32 {
        if BITS == 128 {
            let a1 = self.bits.get(1) as i64;
            let b1 = other.bits.get(1) as i64;
            if a1 < b1 {
                return -1;
            }
            if a1 > b1 {
                return 1;
            }
            let a0 = self.bits.limbs[0];
            let b0 = other.bits.limbs[0];
            if a0 < b0 {
                return -1;
            }
            if a0 > b0 {
                return 1;
            }
            return 0;
        }
        let sa = self.is_negative();
        let sb = other.is_negative();
        if sa != sb {
            if sa {
                return -1;
            }
            return 1;
        }
        return self.bits.cmp_unsigned(&other.bits);
    }

    lemma less_irrefl(a: &Int<BITS>) {}

    lemma less_trans(a: &Int<BITS>, b: &Int<BITS>, c: &Int<BITS>) {}

    lemma less_total(a: &Int<BITS>, b: &Int<BITS>) {}

    lemma less_equiv(a: &Int<BITS>, b: &Int<BITS>, c: &Int<BITS>) {}
}

extend<const BITS: usize> Int<BITS> as Hash {
    spec fn hash_chunks(self: &Int<BITS>) Seq<Seq<u8>> {
        return limb_chunks(&self.bits, Int::<BITS>::limbs());
    }

    lemma hash_equiv(a: &Int<BITS>, b: &Int<BITS>) {}

    pub fn hash_into<H: Hasher>(self: &Int<BITS>, h: &mut H) {
        ghost let h0 = &old(*h);
        for i in 0..Int::<BITS>::limbs()
            invariant *h == after_all(h0, limb_chunks(&self.bits, i))
        {
            after_push(h0, limb_chunks(&self.bits, i), le_u64(self.bits.get(i)));
            h.write_u64(self.bits.get(i));
        }
    }
}

extend<const BITS: usize> Int<BITS> as Default {
    pub fn default() Int<BITS> {
        return Int::<BITS>::zero();
    }
}

extend<const BITS: usize> Int<BITS> as Clone {
    pub fn clone(self: &Int<BITS>) Int<BITS> {
        return *self;
    }
}

extend<const BITS: usize> Int<BITS> as Format {
    pub fn fmt(self: &Int<BITS>) String {
        return self.to_string();
    }
}

/// 128-bit unsigned integer (`UInt<128>`).
pub type u128 = UInt<128>;
/// 256-bit unsigned integer (`UInt<256>`).
pub type u256 = UInt<256>;
/// 512-bit unsigned integer (`UInt<512>`).
pub type u512 = UInt<512>;
/// 1024-bit unsigned integer (`UInt<1024>`).
pub type u1024 = UInt<1024>;

/// 128-bit signed two's-complement integer (`Int<128>`).
pub type i128 = Int<128>;
/// 256-bit signed two's-complement integer (`Int<256>`).
pub type i256 = Int<256>;
/// 512-bit signed two's-complement integer (`Int<512>`).
pub type i512 = Int<512>;
/// 1024-bit signed two's-complement integer (`Int<1024>`).
pub type i1024 = Int<1024>;
