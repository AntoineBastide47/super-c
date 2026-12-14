// Fixed-width integers of any size: `UInt<BITS>` and `Int<BITS>`, monomorphized per width, with the
// aliases `u128`/`u256`/`u512`/`u1024` and `i128`/`i256`/`i512`/`i1024` on top. A top-level std file, so
// the aliases resolve unqualified everywhere and these read like the built-in integers: `let a: u128 = 42`
// converts the literal through the `From` conformances below, exactly as a narrower built-in widens.
//
// The generic argument is the BIT width, not a limb count: `UInt<256>` says what it is at every use site
// and in every diagnostic, and the storage `[u64; (BITS + 63) / 64]` follows from it. ANY positive width
// works, 64-multiple or not: the top limb's unused bits stay zero, an invariant `set` enforces at the one
// place limbs are written, so every operation wraps at exactly BITS.
//
// Storage is `u64` limbs, LEAST SIGNIFICANT FIRST, for signed values too. A signed value is two's
// complement over the whole width, so `Int<256>` is exactly `UInt<256>`'s bit pattern read differently:
// addition, subtraction, multiplication, the bitwise operations and left shift are the SAME limb code for
// both, and only ordering, division, remainder, right shift, overflow detection and formatting differ.
// Signed limbs would put C's undefined signed overflow and implementation-defined signed shifts underneath
// all of that; unsigned limbs make every step defined and portable.
//
// Overflow in `+`, `-`, `*` and `pow` (and `Int`'s `abs`) follows the build profile, as in the built-in
// integers: it traps with overflow checks and wraps without (`sc_int_overflow`, a runtime primitive,
// decides).
// Division by zero and MIN / -1 panic either way. `wrapping_*`, `checked_*`, `overflowing_*` and
// `saturating_*` give the other answers in every profile.
//
// The 128-bit width additionally routes addition, subtraction, multiplication and division through the
// C compiler's native 128-bit integer type where one exists (the `sc_i128_*` primitives of the C
// backend's runtime); targets without one, and every other width, run the limb code. Identical
// results either way: the two paths are pinned against each other in the tests.
//
// Both are plain values: no heap, no allocator, no `Free`. They copy like the built-in integers do.

import std::spec::seq as *;

spec fn b32() int {
    return 4294967296;
}

spec fn b64() int {
    return 18446744073709551616;
}

spec fn b128() int {
    return 18446744073709551616 * 18446744073709551616;
}

spec fn b192() int {
    return 18446744073709551616 * 18446744073709551616 * 18446744073709551616;
}

spec fn recip_ok(d: u64, v: u64) bool {
    return d >= 9223372036854775808 && (v as int + b64()) * d as int < b128() && b128() <= (v as int + b64() + 1) * d as int;
}

lemma mul_le_nn(a: int, b: int, c: int, d: int)
    requires 0 <= a && a <= b && 0 <= c && c <= d
    ensures a * c <= b * d
{
    assert a * c <= b * c by {};
    assert b * c <= b * d by {};
}

// 64x64 -> 128 multiply.

// The full product of two limbs: the low half is returned, the high half stored through `hi`. The C
// compiler's 128-bit type where it has one (one multiply instruction pair); else 32-bit halves, each
// partial product at most (2^32-1)^2, which a u64 holds exactly. Compile time runs the halves.
fn mul_wide(a: u64, b: u64, hi: *mut u64) u64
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

// The native 128-bit fast path.

// Whether the C compiler building the emitted code has a native 128-bit integer type is knowable only
// THERE, so the choice is made there: `sc_has_i128()` (a primitive of the C backend's runtime) folds to a
// constant, a `BITS == 128 && use_i128()` branch keeps exactly one side, and on targets without the
// type the helpers below are never-reached stubs. Limbs pass as explicit 64-bit halves, least
// significant first.
extern "C" {
    fn sc_has_i128() i32;
    @trusted
    fn sc_i128_add(al: u64, ah: u64, bl: u64, bh: u64, rl: *mut u64, rh: *mut u64, carry: *mut u64) void
        requires rl != null && rh != null && carry != null
        ensures unsafe *carry <= 1
        ensures (unsafe *rl) as int + (unsafe *rh) as int * b64() + (unsafe *carry) as int * b128() == al as int + ah as int * b64() + bl as int + bh as int * b64();
    @trusted
    fn sc_i128_sub(al: u64, ah: u64, bl: u64, bh: u64, rl: *mut u64, rh: *mut u64, borrow: *mut u64) void
        requires rl != null && rh != null && borrow != null
        ensures unsafe *borrow <= 1
        ensures (unsafe *rl) as int + (unsafe *rh) as int * b64() - (unsafe *borrow) as int * b128() == al as int + ah as int * b64() - (bl as int + bh as int * b64());
    @trusted
    fn sc_i128_mul(al: u64, ah: u64, bl: u64, bh: u64, rl: *mut u64, rh: *mut u64, hl: *mut u64, hh: *mut u64) void
        requires rl != null && rh != null && hl != null && hh != null
        ensures (unsafe *rl) as int + (unsafe *rh) as int * b64() + (unsafe *hl) as int * b128() + (unsafe *hh) as int * b192() == (al as int + ah as int * b64()) * (bl as int + bh as int * b64());
    @trusted
    fn sc_i128_divmod(al: u64, ah: u64, bl: u64, bh: u64, ql: *mut u64, qh: *mut u64, rl: *mut u64, rh: *mut u64) void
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

// Two-digit decimal lookup table ("00".."99") for `UInt::push_dec_digits`.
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

// Write a 19-digit zero-padded decimal chunk (`c < 10^19`) into `p[0..19]`.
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

// Write `c` (`0 <= c < 10^19`) without leading zeros ending at `p + pos0`; return the new start offset.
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

// Precomputed `floor((2^19 - 3 * 2^8) / (256 + i))` for Moller-Granlund Algorithm 2 (`reciprocal`).
const RECIP_TABLE: [u16; 256] = [
    2045,
    2037,
    2029,
    2021,
    2013,
    2005,
    1998,
    1990,
    1983,
    1975,
    1968,
    1960,
    1953,
    1946,
    1938,
    1931,
    1924,
    1917,
    1910,
    1903,
    1896,
    1889,
    1883,
    1876,
    1869,
    1863,
    1856,
    1849,
    1843,
    1836,
    1830,
    1824,
    1817,
    1811,
    1805,
    1799,
    1792,
    1786,
    1780,
    1774,
    1768,
    1762,
    1756,
    1750,
    1745,
    1739,
    1733,
    1727,
    1722,
    1716,
    1710,
    1705,
    1699,
    1694,
    1688,
    1683,
    1677,
    1672,
    1667,
    1661,
    1656,
    1651,
    1646,
    1641,
    1636,
    1630,
    1625,
    1620,
    1615,
    1610,
    1605,
    1600,
    1596,
    1591,
    1586,
    1581,
    1576,
    1572,
    1567,
    1562,
    1558,
    1553,
    1548,
    1544,
    1539,
    1535,
    1530,
    1526,
    1521,
    1517,
    1513,
    1508,
    1504,
    1500,
    1495,
    1491,
    1487,
    1483,
    1478,
    1474,
    1470,
    1466,
    1462,
    1458,
    1454,
    1450,
    1446,
    1442,
    1438,
    1434,
    1430,
    1426,
    1422,
    1418,
    1414,
    1411,
    1407,
    1403,
    1399,
    1396,
    1392,
    1388,
    1384,
    1381,
    1377,
    1374,
    1370,
    1366,
    1363,
    1359,
    1356,
    1352,
    1349,
    1345,
    1342,
    1338,
    1335,
    1332,
    1328,
    1325,
    1322,
    1318,
    1315,
    1312,
    1308,
    1305,
    1302,
    1299,
    1295,
    1292,
    1289,
    1286,
    1283,
    1280,
    1276,
    1273,
    1270,
    1267,
    1264,
    1261,
    1258,
    1255,
    1252,
    1249,
    1246,
    1243,
    1240,
    1237,
    1234,
    1231,
    1228,
    1226,
    1223,
    1220,
    1217,
    1214,
    1211,
    1209,
    1206,
    1203,
    1200,
    1197,
    1195,
    1192,
    1189,
    1187,
    1184,
    1181,
    1179,
    1176,
    1173,
    1171,
    1168,
    1165,
    1163,
    1160,
    1158,
    1155,
    1153,
    1150,
    1148,
    1145,
    1143,
    1140,
    1138,
    1135,
    1133,
    1130,
    1128,
    1125,
    1123,
    1121,
    1118,
    1116,
    1113,
    1111,
    1109,
    1106,
    1104,
    1102,
    1099,
    1097,
    1095,
    1092,
    1090,
    1088,
    1086,
    1083,
    1081,
    1079,
    1077,
    1074,
    1072,
    1070,
    1068,
    1066,
    1064,
    1061,
    1059,
    1057,
    1055,
    1053,
    1051,
    1049,
    1047,
    1044,
    1042,
    1040,
    1038,
    1036,
    1034,
    1032,
    1030,
    1028,
    1026,
    1024,
];

@trusted
const fn recip_table_get(i: usize) u64
    requires i < 256
    ensures |v0| v0 as int == (524288 - 768) / (256 + i as int)
{
    return unsafe RECIP_TABLE[i];
}

lemma sq_bound(x: int, m: int)
    requires 0 <= m && -m <= x && x <= m
    ensures 0 <= x * x && x * x <= m * m
{
    if x >= 0 {
        mul_le_nn(0, x, 0, x);
        mul_le_nn(x, m, x, m);
    } else {
        assert -x * -x == x * x by {};
        mul_le_nn(0, -x, 0, -x);
        mul_le_nn(-x, m, -x, m);
    }
}

lemma recip_step1_p(d: int, d9: int, d40: int, v0: int)
    requires 9223372036854775808 <= d && d < b64()
    requires d9 == d / 36028797018963968 && d40 == d / 16777216 + 1
    requires v0 == (524288 - 768) / d9
    ensures 1024 <= v0 && v0 <= 2045
    ensures 549755813888 < d40 && d40 <= 1099511627776
    ensures 0 <= (1125899906842624 - v0 * d40) * (1125899906842624 - v0 * d40)
    ensures (1125899906842624 - v0 * d40) * (1125899906842624 - v0 * d40) <= 6871947673600 * 1099511627776
{
    let t31: int = 2147483648;
    let t40: int = 1099511627776;
    let t50: int = 1125899906842624;
    assert 256 <= d9 && d9 <= 511 by {};
    assert d9 * t31 < d40 && d40 <= (d9 + 1) * t31 by {};
    let vd9 = v0 * d9;
    assert 523520 - d9 < vd9 && vd9 <= 523520 by {};
    mul_le_nn(1024, 1024, d9, 511);
    mul_le_nn(2046, 2046, 256, d9);
    if v0 < 1024 {
        mul_le_nn(v0 + 1, 1024, d9, 511);
    }
    if v0 > 2045 {
        mul_le_nn(2046, v0, 256, d9);
    }
    assert 1024 <= v0 && v0 <= 2045 by {};
    mul_le_nn(523009, vd9, t31, t31);
    mul_le_nn(vd9, 523520, t31, t31);
    mul_le_nn(v0, v0, d9 * t31 + 1, d40);
    mul_le_nn(v0, v0, d40, (d9 + 1) * t31);
    assert v0 * (d9 * t31) == vd9 * t31 by {};
    assert v0 * ((d9 + 1) * t31) == (vd9 + v0) * t31 by {};
    let p = v0 * d40;
    assert 523009 * t31 < p && p <= 525565 * t31 by {};
    let e0 = t50 - p;
    assert -1279 * t31 <= e0 && e0 <= 1279 * t31 by {};
    sq_bound(e0, 1279 * t31);
    assert 1279 * t31 * (1279 * t31) <= 6871947673600 * t40 by {};
}

lemma recip_step1_v1(d40: int, v0: int, v1: int)
    requires 1024 <= v0 && v0 <= 2045
    requires 549755813888 < d40 && d40 <= 1099511627776
    requires 0 <= (1125899906842624 - v0 * d40) * (1125899906842624 - v0 * d40)
    requires (1125899906842624 - v0 * d40) * (1125899906842624 - v0 * d40) <= 6871947673600 * 1099511627776
    requires v1 == v0 * 2048 - v0 * v0 * d40 / 1099511627776 - 1
    ensures 1048569 <= v1 && v1 <= 2097151
    ensures 1152913533147545600 <= v1 * d40 && v1 * d40 < 1152921504606846976
{
    let t40: int = 1099511627776;
    let t50: int = 1125899906842624;
    let t60: int = 1152921504606846976;
    let p = v0 * d40;
    let e0 = t50 - p;
    let v0p = v0 * p;
    assert v0 * v0 * d40 == v0p && v0p >= 0 by {};
    let q = v0p / t40;
    assert q * t40 <= v0p && v0p < (q + 1) * t40 by {};
    mul_le_nn(q * t40, v0p, d40, d40);
    mul_le_nn(v0p, (q + 1) * t40 - 1, d40, d40);
    assert v0p * d40 == p * p by {};
    assert 2048 * t40 == 2 * t50 by {};
    assert 2048 * v0 * t40 * d40 == p * (2 * t50) by {};
    assert p * (2 * t50) - p * p == t50 * t50 - e0 * e0 by {};
    assert t50 * t50 == t60 * t40 by {};
    let lhs = v1 * d40 * t40;
    assert lhs == 2048 * v0 * t40 * d40 - q * t40 * d40 - t40 * d40 by {};
    assert lhs <= p * (2 * t50) - p * p - d40 by {};
    assert p * (2 * t50) - p * p - t40 * d40 <= lhs by {};
    assert lhs < t60 * t40 by {};
    assert t60 * t40 - 7971459301376 * t40 <= lhs by {};
    if v1 < 0 {
        mul_le_nn(0, -v1, 0, d40);
        assert -v1 * d40 == -(v1 * d40) by {};
        assert false by {};
    }
    if v1 < 1048569 {
        mul_le_nn(v1, 1048568, d40, t40);
        assert false by {};
    }
    if v1 > 2097151 {
        mul_le_nn(2097152, v1, 549755813889, d40);
        assert false by {};
    }
}

lemma recip_step1(d: int, d9: int, d40: int, v0: int, v1: int)
    requires 9223372036854775808 <= d && d < b64()
    requires d9 == d / 36028797018963968 && d40 == d / 16777216 + 1
    requires v0 == (524288 - 768) / d9
    requires v1 == v0 * 2048 - v0 * v0 * d40 / 1099511627776 - 1
    ensures 1024 <= v0 && v0 <= 2045
    ensures 1048569 <= v1 && v1 <= 2097151
    ensures 1152913533147545600 <= v1 * d40 && v1 * d40 < 1152921504606846976
{
    recip_step1_p(d, d9, d40, v0);
    recip_step1_v1(d40, v0, v1);
}

lemma recip_step2(d40: int, v1: int, v2: int)
    requires 549755813888 < d40 && d40 <= 1099511627776
    requires 1048569 <= v1 && v1 <= 2097151
    requires 1152913533147545600 <= v1 * d40 && v1 * d40 < 1152921504606846976
    requires v2 == v1 * 8192 + v1 * (1152921504606846976 - v1 * d40) / 140737488355328
    ensures 8589934591 <= v2 && v2 < 17179869184
    ensures 9444732965287290427392 - d40 <= v2 * d40 && v2 * d40 <= 9444732965739290427392
{
    let t40: int = 1099511627776;
    let t47: int = 140737488355328;
    let t60: int = 1152921504606846976;
    let t73: int = 9444732965739290427392;
    let p = v1 * d40;
    let e1 = t60 - p;
    assert 1 <= e1 && e1 <= 7971459301376 by {};
    mul_le_nn(1, e1, 1, e1);
    mul_le_nn(e1, 7971459301376, e1, 7971459301376);
    let q = v1 * e1 / t47;
    assert v1 * e1 >= 0 && q * t47 <= v1 * e1 && v1 * e1 < (q + 1) * t47 by {};
    mul_le_nn(q * t47, v1 * e1, d40, d40);
    mul_le_nn(v1 * e1, (q + 1) * t47 - 1, d40, d40);
    assert v1 * e1 * d40 == p * e1 by {};
    assert p * t60 + p * e1 == t60 * t60 - e1 * e1 by {};
    assert t60 * t60 == t73 * t47 by {};
    assert 8192 * t47 == t60 by {};
    let lhs = v2 * d40 * t47;
    assert lhs == p * t60 + q * t47 * d40 by {};
    assert lhs <= p * t60 + p * e1 by {};
    assert p * t60 + p * e1 - t47 * d40 < lhs by {};
    assert p * t60 + p * e1 <= t73 * t47 by {};
    assert lhs <= t73 * t47 by {};
    assert 7971459301376 * 7971459301376 <= 452000000000 * t47 by {};
    assert t73 * t47 - 452000000000 * t47 - t47 * d40 <= lhs by {};
    assert v2 >= 0 by {};
    if v2 < 8589934591 {
        mul_le_nn(v2, 8589934590, d40, t40);
        assert false by {};
    }
    if v2 >= 17179869184 {
        mul_le_nn(17179869184, v2, 549755813889, d40);
        assert false by {};
    }
}

lemma wrap_sub_mul_b64(a: int, b: int, c: int, prod: int, res: int)
    requires 0 <= prod && prod < b64() && (prod - b * c) % b64() == 0
    requires 0 <= res && res < b64() && (res - (a - prod)) % b64() == 0
    ensures (res - (a - b * c)) % b64() == 0
{
    let k1 = (prod - b * c) / b64();
    let k2 = (res - (a - prod)) / b64();
    assert prod - b * c == k1 * b64() && res - (a - prod) == k2 * b64() by {};
    assert res - (a - b * c) == (k2 - k1) * b64() by {};
}

lemma wrap_add_b64(a: int, a_full: int, b: int, res: int)
    requires (a - a_full) % b64() == 0 && (res - (a + b)) % b64() == 0
    ensures (res - (a_full + b)) % b64() == 0
{
    let k1 = (a - a_full) / b64();
    let k2 = (res - (a + b)) / b64();
    assert a - a_full == k1 * b64() && res - (a + b) == k2 * b64() by {};
    assert res - (a_full + b) == (k1 + k2) * b64() by {};
}

lemma recip_step3_parity(d: int, d0: int, d63: int, v2: int, half: int)
    requires d >= 0 && d0 == d % 2 && d63 == d / 2 + d0 && v2 >= 0
    requires half == if d0 != 0 {
        v2 / 2
    } else {
        0
    }
    ensures 2 * (v2 * d63 - half) == v2 * d + if d0 != 0 {
        v2 % 2
    } else {
        0
    }
{
    let dq = d / 2;
    let vh = v2 / 2;
    let vr = v2 % 2;
    assert d == 2 * dq + d0 && v2 == 2 * vh + vr by {};
    if d0 == 0 {
        assert 2 * d63 == d by {};
        mul_eq_r(2 * d63, d, v2);
        assert 2 * (v2 * d63) == v2 * d by {};
    } else {
        assert d0 == 1 && 2 * d63 == d + 1 by {};
        mul_eq_r(2 * d63, d + 1, v2);
        assert 2 * (v2 * d63) == v2 * d + v2 by {};
        assert 2 * (v2 * d63 - vh) == v2 * d + vr by {};
    }
}

lemma recip_step3a(d: int, d0: int, d40: int, d63: int, v2: int, half: int, e: int)
    requires 9223372036854775808 <= d && d < b64()
    requires d0 == d % 2 && d40 == d / 16777216 + 1 && d63 == d / 2 + d0
    requires 8589934591 <= v2 && v2 < 17179869184
    requires 9444732965287290427392 - d40 <= v2 * d40 && v2 * d40 <= 9444732965739290427392
    requires half == if d0 != 0 {
        v2 / 2
    } else {
        0
    }
    requires 0 <= e && e < b64() && (e - (half - v2 * d63)) % b64() == 0
    ensures v2 * d < 2 * b64() * 4294967296
    ensures 2 * e == 2 * b64() * 4294967296 - v2 * d - if d0 != 0 {
        v2 % 2
    } else {
        0
    }
    ensures 0 <= e && e < 13500000000000000000
    ensures 2 * b64() * 4294967296 - v2 * d < 2 * d
{
    let t24: int = 16777216;
    let t32: int = 4294967296;
    let t73: int = 9444732965739290427392;
    let t96: int = b64() * t32;
    let t97: int = 2 * t96;
    assert (d40 - 1) * t24 <= d && d < d40 * t24 by {};
    mul_le_nn(v2, v2, (d40 - 1) * t24, d);
    mul_le_nn(v2, v2, d, d40 * t24 - 1);
    assert v2 * ((d40 - 1) * t24) == v2 * d40 * t24 - v2 * t24 by {};
    assert v2 * (d40 * t24) == v2 * d40 * t24 by {};
    assert t73 * t24 == t97 by {};
    let vd = v2 * d;
    assert t97 - 7871535641477513216 - d <= vd && vd < t97 by {};
    assert t97 - vd < 2 * d by {};
    recip_step3_parity(d, d0, d63, v2, half);
    let adj = if d0 != 0 {
        v2 % 2
    } else {
        0
    };
    let e_true = t96 - (v2 * d63 - half);
    assert 2 * e_true == t97 - (vd + adj) by {};
    assert 0 <= e_true && e_true < 13500000000000000000 by {};
    assert (e - e_true) % b64() == 0 by {};
    let ke = (e - e_true) / b64();
    assert e - e_true == ke * b64() && -b64() < e - e_true && e - e_true < b64() by {};
    assert e == e_true by {};
}

lemma recip_step3b(d: int, v2: int, e: int, adj: int, p_hi: int, v3: int)
    requires 9223372036854775808 <= d && d < b64()
    requires 8589934591 <= v2 && v2 < 17179869184
    requires 0 <= adj && adj <= 1 && v2 * d < 2 * b64() * 4294967296
    requires 0 <= e && e < 13500000000000000000
    requires 2 * b64() * 4294967296 - v2 * d < 2 * d
    requires 2 * e == 2 * b64() * 4294967296 - v2 * d - adj
    requires 0 <= p_hi && p_hi * b64() <= v2 * e && v2 * e < (p_hi + 1) * b64()
    requires 0 <= v3 && v3 < b64() && (v3 - (v2 * 2147483648 + p_hi / 2)) % b64() == 0
    ensures (v3 + b64()) * d < b128()
    ensures b128() - d < (v3 + b64() + 1) * d
{
    let t31: int = 2147483648;
    let t32: int = 4294967296;
    let t96: int = b64() * t32;
    let t97: int = 2 * t96;
    let tb64: int = 2 * b64();
    let vd = v2 * d;
    let p2 = p_hi / 2;
    assert 2 * p2 <= p_hi && p_hi <= 2 * p2 + 1 by {};
    let w = v2 * t31 + p2;
    assert tb64 * p2 <= v2 * e && v2 * e < tb64 * (p2 + 1) by {};
    mul_le_nn(tb64 * p2, v2 * e, d, d);
    mul_le_nn(v2 * e, tb64 * (p2 + 1) - 1, d, d);
    assert v2 * e * d == vd * e by {};
    let er = t97 - vd;
    assert er == 2 * e + adj && 1 <= er && er < 2 * d by {};
    assert tb64 * t31 == t96 by {};
    assert tb64 * (w * d) == vd * t96 + tb64 * p2 * d by {};
    assert vd * t96 + vd * e == vd * (t96 + e) by {};
    assert vd == t97 - er by {};
    mul_eq_r(vd, t97 - er, t96 + e);
    assert (t97 - er) * (t96 + e) == t97 * t96 + t97 * e - er * t96 - er * e by {};
    assert t97 * e - er * t96 == -adj * t96 by {};
    assert t97 * t96 == tb64 * b128() by {};
    assert tb64 * (w * d) <= vd * (t96 + e) by {};
    assert vd * (t96 + e) < tb64 * b128() by {};
    assert w * d < b128() by {};
    mul_le_nn(er, 2 * d, e, 13500000000000000000);
    assert er * e + t96 < tb64 * d by {};
    assert tb64 * ((w + 1) * d) == tb64 * (w * d) + tb64 * d by {};
    assert tb64 * ((w + 1) * d) > vd * (t96 + e) by {};
    assert tb64 * ((w + 1) * d) > tb64 * b128() - tb64 * d by {};
    assert b128() - d < (w + 1) * d by {};
    assert b128() - 2 * d < (w + 1) * d by {};
    if w < b64() {
        mul_le_nn(w + 1, b64(), d, d);
        assert (w + 1) * d <= b64() * d by {};
        assert b64() * d <= b128() - b64() by {};
        assert false by {};
    }
    if w >= tb64 {
        mul_le_nn(tb64, w, d, d);
        assert tb64 * d <= w * d by {};
        assert b128() <= tb64 * d by {};
        assert false by {};
    }
    let kw = (v3 - w) / b64();
    assert v3 - w == kw * b64() by {};
    assert v3 - (w - b64()) == (kw + 1) * b64() by {};
    assert -b64() < v3 - (w - b64()) && v3 - (w - b64()) < b64() by {};
    assert v3 == w - b64() by {};
}

lemma recip_v1_no_underflow(d9: int, d40: int, v0: int, q1: int)
    requires 256 <= d9 && d9 < 512 && 0 <= d40 && d40 <= (d9 + 1) * 2147483648
    requires v0 == (524288 - 768) / d9 && 0 <= q1 && q1 == v0 * v0 * d40 / 1099511627776
    ensures q1 + 1 <= v0 * 2048 && v0 <= 2045
{
    let r0 = 523520 % d9;
    assert 523520 == v0 * d9 + r0 && 0 <= r0 && r0 < d9 && v0 >= 0 by {};
    if v0 > 2045 {
        mul_le_nn(2046, v0, 256, d9);
        assert false by {};
    }
    if v0 < 1022 {
        mul_le_nn(v0, 1021, d9, 511);
        assert false by {};
    }
    assert 1022 <= v0 && v0 <= 2045 && v0 * d9 <= 523520 by {};
    mul_le_nn(v0, v0, d40, (d9 + 1) * 2147483648);
    assert v0 * ((d9 + 1) * 2147483648) == (v0 * d9 + v0) * 2147483648 && v0 * d40 <= 525565 * 2147483648 by {};
    mul_le_nn(v0, v0, v0 * d40, 525565 * 2147483648);
    mul_assoc(v0, v0, d40);
    assert v0 * v0 * d40 <= v0 * (525565 * 2147483648) && 525565 * 2147483648 < 1099511627776 * 1027 by {};
    assert q1 <= v0 * 1027 && q1 + 1 <= v0 * 2048 by {};
}

lemma u64_shl31_mod(v: u64)
    requires v < 17179869184
    ensures ((v << 31) as int - v as int * 2147483648) % b64() == 0
{
    let q = v >> 33;
    assert (v << 31) as int + q as int * b64() == v as int * 2147483648 by {};
    assert (v << 31) as int - v as int * 2147483648 == -(q as int) * b64() by {};
}

const fn recip_v1(d: u64, d9: usize, d40: u64, v0: u64) u64
    requires d >= 9223372036854775808 && d9 == (d >> 55) as usize && d40 == (d >> 24) + 1
    requires v0 as int == (524288 - 768) / d9 as int
    ensures |v1| 1048569 <= v1 && v1 <= 2097151
    ensures |v1| 1152913533147545600 <= v1 as int * d40 as int && v1 as int * d40 as int < 1152921504606846976
{
    assert v0 as int <= 2045 && d40 as int <= 1099511627776 && d40 as int <= (d9 as int + 1) * 2147483648 by {};
    mul_le_nn(v0 as int, 2045, v0 as int, 2045);
    let vv = v0 * v0;
    mul_le_nn(vv as int, 4182025, d40 as int, 1099511627776);
    let q1 = vv * d40 >> 40;
    recip_v1_no_underflow(d9 as int, d40 as int, v0 as int, q1 as int);
    assert (v0 << 11) as int == v0 as int * 2048 by {};
    let v1 = (v0 << 11) - q1 - 1;
    recip_step1(d as int, d9 as int, d40 as int, v0 as int, v1 as int);
    return v1;
}

const fn recip_v2(d40: u64, v1: u64) u64
    requires 549755813888 < d40 && d40 <= 1099511627776
    requires 1048569 <= v1 && v1 <= 2097151
    requires 1152913533147545600 <= v1 as int * d40 as int && v1 as int * d40 as int < 1152921504606846976
    ensures |v2| 8589934591 <= v2 && v2 < 17179869184
    ensures |v2| 9444732965287290427392 - d40 as int <= v2 as int * d40 as int
    ensures |v2| v2 as int * d40 as int <= 9444732965739290427392
{
    let rem1 = (1u64 << 60) - v1 * d40;
    mul_le_nn(v1 as int, 2097151, rem1 as int, 7971459301376);
    let v2 = (v1 << 13) + (v1 * rem1 >> 47);
    recip_step2(d40 as int, v1 as int, v2 as int);
    return v2;
}

lemma recip_adjust_ok(d: int, v3: int, lo: int, hi: int, inc: bool)
    requires 9223372036854775808 <= d && d < b64()
    requires 0 <= v3 && v3 < b64() - 1
    requires (v3 + b64()) * d < b128() && b128() - d < (v3 + b64() + 1) * d
    requires 0 <= lo && lo < b64() && 0 <= hi && hi < b64()
    requires lo + hi * b64() == (v3 + 1) * d
    requires inc == d + hi < b64()
    ensures (if inc {
        v3 + 1
    } else {
        v3
    } + b64()) * d < b128()
    ensures b128() <= (if inc {
        v3 + 1
    } else {
        v3
    } + b64() + 1) * d
{
    assert (v3 + 1 + b64()) * d == lo + (hi + d) * b64() by {};
    if inc {
        assert hi + d <= b64() - 1 by {};
        assert lo + (hi + d) * b64() < b128() by {};
        assert (v3 + 2 + b64()) * d == (v3 + 1 + b64()) * d + d by {};
        assert b128() <= (v3 + 2 + b64()) * d by {};
    } else {
        assert hi + d >= b64() by {};
        assert b128() <= lo + (hi + d) * b64() by {};
    }
}

fn recip_final(d: u64, v3: u64) u64
    requires d >= 9223372036854775808
    requires (v3 as int + b64()) * d as int < b128()
    requires b128() - d as int < (v3 as int + b64() + 1) * d as int
    ensures |v| recip_ok(d, v)
{
    let mut res = v3;
    if res != 0xFFFFFFFFFFFFFFFF {
        let mut hi: u64 = 0;
        let lo = mul_wide(res + 1, d, &mut hi);
        let inc = d.wrapping_add(hi) >= d;
        assert inc == d as int + hi as int < b64() by {};
        recip_adjust_ok(d as int, res as int, lo as int, hi as int, inc);
        if inc {
            res += 1;
        }
    } else {
        assert (res as int + b64() + 1) * d as int == 2 * b64() * d as int by {};
        assert b128() <= 2 * b64() * d as int by {};
    }
    return res;
}

fn recip_v3(d: u64, d0: u64, d40: u64, d63: u64, v2: u64) u64
    requires d >= 9223372036854775808 && d0 as int == d as int % 2 && d40 as int == d as int / 16777216 + 1 && d63 as int == d as int / 2 + d0 as int
    requires 8589934591 <= v2 && v2 < 17179869184
    requires 9444732965287290427392 - d40 as int <= v2 as int * d40 as int
    requires v2 as int * d40 as int <= 9444732965739290427392
    ensures |v3| (v3 as int + b64()) * d as int < b128()
    ensures |v3| b128() - d as int < (v3 as int + b64() + 1) * d as int
{
    let half = if d0 != 0 {
        v2 >> 1
    } else {
        0u64
    };
    let prod = v2.wrapping_mul(d63);
    let e = half.wrapping_sub(prod);
    wrap_sub_mul_b64(half as int, v2 as int, d63 as int, prod as int, e as int);
    recip_step3a(d as int, d0 as int, d40 as int, d63 as int, v2 as int, half as int, e as int);
    let mut p_hi: u64 = 0;
    let _ = mul_wide(v2, e, &mut p_hi);
    let p_hi_v = p_hi;
    let v2s = v2 << 31;
    let v3 = v2s.wrapping_add(p_hi_v >> 1);
    u64_shl31_mod(v2);
    u64_bit0_split(p_hi_v);
    wrap_add_b64(v2s as int, v2 as int * 2147483648, (p_hi_v >> 1) as int, v3 as int);
    recip_step3b(
        d as int,
        v2 as int,
        e as int,
        if d0 != 0 {
            v2 as int % 2
        } else {
            0
        },
        p_hi_v as int,
        v3 as int,
    );
    return v3;
}

// The reciprocal of a normalized limb d (its top bit set): floor((2^128 - 1) / d) - 2^64, for
// `div2by1_pre` (Moller and Granlund, "Improved division by invariant integers", IEEE TC 2011, Algorithm 2).
fn reciprocal(d: u64) u64
    requires d >= 9223372036854775808
    ensures |v| recip_ok(d, v)
{
    let d0 = d & 1;
    let d9 = (d >> 55) as usize;
    let d40 = (d >> 24) + 1;
    let d63 = (d >> 1) + d0;
    let v0 = recip_table_get(d9 - 256);
    let v1 = recip_v1(d, d9, d40, v0);
    let v2 = recip_v2(d40, v1);
    let v3 = recip_v3(d, d0, d40, d63, v2);
    return recip_final(d, v3);
}

lemma mul_eq_r(x: int, y: int, z: int)
    requires x == y
    ensures x * z == y * z && z * x == z * y
{}

lemma mul_assoc(a: int, b: int, c: int)
    ensures a * b * c == a * (b * c)
{}

lemma mul_comm(a: int, b: int)
    ensures a * b == b * a
{}

lemma sq_pred_lt(p: int)
    requires p >= 1
    ensures (p - 1) * (p - 1) < p * p
{}

lemma shr_compl_zero(x: u64, s: u64)
    requires 1 <= s && s < 64 && x << s >> s == x
    ensures x >> 64 - s == 0u64
{}

lemma bor_ge_left(a: u64, b: u64)
    ensures (a | b) >= a
{}

lemma zero_band(m: u64)
    ensures (0u64 & m) == 0u64
{}

lemma zero_shl(s: u64)
    requires s < 64
    ensures 0u64 << s == 0u64
{}

lemma u64_bor_zero(a: u64)
    ensures (a | 0u64) == a
{}

lemma shl_zero(a: u64)
    ensures a << 0u64 == a
{}

lemma shr_zero(a: u64)
    ensures a >> 0u64 == a
{}

lemma shr_le(a: u64, s: u64)
    requires s < 64
    ensures a >> s <= a
{}

lemma band_le_right(a: u64, b: u64)
    ensures (a & b) <= b
{}

lemma nlimbs_split(b: usize)
    requires b >= 1 && b <= isize::MAX as usize
    ensures b % 64 == 0 ==> b / 64 + (b % 64 + 63) / 64 == b / 64
    ensures b % 64 != 0 ==> b / 64 + (b % 64 + 63) / 64 == b / 64 + 1
{}

lemma u64_div_props(a: u64, d: u64)
    requires d >= 1
    ensures a / d <= a && a % d < d && (a / d) as int * d as int + (a % d) as int == a as int
{}

lemma div64_mul_exact(x: usize)
    requires x % 64 == 0
    ensures 64 * (x / 64) as int == x as int
{}

lemma sub_mul_r(a: int, b: int, c: int)
    ensures (a - b) * c == a * c - b * c
{}

lemma mul_swap2(a: int, b: int, c: int, d: int)
    ensures a * b * (c * d) == a * c * (b * d)
{}

lemma div2by1_rem_ident(u1: int, u0: int, d: int, v: int, qm: int, s0: int)
    requires qm * b64() + s0 == (v + b64()) * u1 + u0
    ensures (u1 * b64() + u0 - (qm + 1) * d) * b64() == u1 * (b128() - (v + b64()) * d) + u0 * (b64() - d) - d * (b64() - s0)
{
    let q = qm + 1;
    let a = q * b64();
    let b = (v + b64()) * u1 + u0 + (b64() - s0);
    assert a == b by {};
    mul_eq_r(a, b, d);
    assert q * d * b64() == a * d by {};
    assert b * d == (v + b64()) * d * u1 + u0 * d + d * (b64() - s0) by {};
}

lemma mul_lt_cancel(d: int, a: int, b: int)
    requires d > 0 && d * a < d * b
    ensures a < b
{
    if a >= b {
        mul_le_nn(d, d, b, a);
    }
}

lemma div2by1_bounds_lo(u1: int, u0: int, d: int, v: int, qm: int, s0: int)
    requires 0 <= u1 && u1 < d && 0 <= u0 && u0 < b64() && 9223372036854775808 <= d && d < b64()
    requires 0 <= v && v < b64() && (v + b64()) * d < b128() && b128() <= (v + b64() + 1) * d
    requires 0 <= s0 && s0 < b64() && qm * b64() + s0 == (v + b64()) * u1 + u0
    ensures 0 <= qm && qm < b64()
    ensures -d <= u1 * b64() + u0 - (qm + 1) * d
    ensures u1 * b64() + u0 - (qm + 1) * d < 0 ==> u1 * b64() + u0 - (qm + 1) * d + b64() > s0
{
    let r = u1 * b64() + u0 - (qm + 1) * d;
    let k = b128() - (v + b64()) * d;
    div2by1_rem_ident(u1, u0, d, v, qm, s0);
    assert 1 <= k && k <= d by {};
    mul_le_nn(0, u1, 1, k);
    mul_le_nn(0, u0, 1, b64() - d);
    mul_le_nn(v + b64(), v + b64(), u1, d - 1);
    assert (v + b64()) * (d - 1) == (v + b64()) * d - (v + b64()) by {};
    assert qm * b64() + s0 < b128() by {};
    mul_le_nn(d, b64() - 1, b64() - s0, b64() - s0);
    mul_le_nn(d, d, b64() - s0, b64());
    assert r * b64() >= -d * (b64() - s0) by {};
    assert -d * (b64() - s0) > -(b64() - s0) * b64() by {};
    assert r * b64() >= -d * b64() by {};
}

lemma div2by1_bounds_hi(u1: int, u0: int, d: int, v: int, qm: int, s0: int)
    requires 0 <= u1 && u1 < d && 0 <= u0 && u0 < b64() && 9223372036854775808 <= d && d < b64()
    requires 0 <= v && v < b64() && (v + b64()) * d < b128() && b128() <= (v + b64() + 1) * d
    requires 0 <= s0 && s0 < b64() && qm * b64() + s0 == (v + b64()) * u1 + u0
    ensures u1 * b64() + u0 - (qm + 1) * d < 2 * d
    ensures u1 * b64() + u0 - (qm + 1) * d < b64()
    ensures u1 * b64() + u0 - (qm + 1) * d >= b64() - d ==> u1 * b64() + u0 - (qm + 1) * d < s0
{
    let r = u1 * b64() + u0 - (qm + 1) * d;
    let k = b128() - (v + b64()) * d;
    let dd = b64() - d;
    div2by1_rem_ident(u1, u0, d, v, qm, s0);
    assert 1 <= k && k <= d by {};
    mul_le_nn(u1, d - 1, k, d);
    mul_le_nn(u0, b64() - 1, dd, dd);
    assert (d - 1) * d + (b64() - 1) * dd - d * (b64() - s0) == dd * dd - b64() + d * s0 by {};
    assert r * b64() <= dd * dd - b64() + d * s0 by {};
    mul_le_nn(dd, d, dd, d);
    mul_le_nn(dd, dd, dd, b64() - 1);
    mul_le_nn(d, d, s0, b64() - 1);
    assert r * b64() < 2 * d * b64() by {};
    assert dd * (b64() - 1) + d * (b64() - 1) == b64() * (b64() - 1) && dd * dd + d * (b64() - 1) < b128() by {};
    assert r * b64() < b128() by {};
    if r >= dd {
        mul_le_nn(r - dd, r - dd, d, b64());
        assert d * r == d * dd + d * (r - dd) by {};
        assert b64() * r - dd * dd == d * dd + b64() * (r - dd) by {};
        assert d * r <= d * s0 - b64() by {};
        mul_lt_cancel(d, r, s0);
    }
}

lemma mod_b64_recover(rem: int, r_true: int, d: int)
    requires 0 <= rem && rem < b64() && 0 < d && d < b64() && -d <= r_true && r_true < b64()
    requires (rem - r_true) % b64() == 0
    ensures r_true < 0 ==> rem == r_true + b64()
    ensures r_true >= 0 ==> rem == r_true
{
    let k = (rem - r_true) / b64();
    assert rem - r_true == k * b64() by {};
    assert -b64() < rem - r_true && rem - r_true < 2 * b64() by {};
}

// (u1 : u0) / d for a normalized d and u1 < d, by the reciprocal `v` of d: one full and one low
// multiplication and at most two corrections (Moller and Granlund, Algorithm 4); the remainder through `r`.
fn div2by1_pre(u1: u64, u0: u64, d: u64, v: u64, r: &mut u64) u64
    requires u1 < d && recip_ok(d, v)
    ensures |q| *r < d && q as int * d as int + (*r) as int == u1 as int * b64() + u0 as int
{
    let mut q1: u64 = 0;
    let q0 = mul_wide(v, u1, &mut q1);
    let s0 = q0.wrapping_add(u0);
    let c = (s0 < q0) as u64;
    let qm_lo = q1.wrapping_add(u1).wrapping_add(c);
    ghost let qm = q1 as int + u1 as int + c as int;
    div2by1_bounds_lo(u1 as int, u0 as int, d as int, v as int, qm, s0 as int);
    div2by1_bounds_hi(u1 as int, u0 as int, d as int, v as int, qm, s0 as int);
    assert qm_lo as int == qm by {};
    ghost let q_true = qm + 1;
    q1 = qm_lo.wrapping_add(1);
    let p_lo = q1.wrapping_mul(d);
    let mut rem = u0.wrapping_sub(p_lo);
    ghost let r_true = u1 as int * b64() + u0 as int - q_true * d as int;
    assert (q1 as int - q_true) % b64() == 0 by {};
    assert (p_lo as int - q_true * d as int) % b64() == 0 by {};
    assert (rem as int - r_true) % b64() == 0 by {};
    mod_b64_recover(rem as int, r_true, d as int);
    mul_le_nn(u1 as int + 1, d as int, b64(), b64());
    assert u1 as int * b64() + u0 as int < d as int * b64() by {};
    if rem > s0 {
        assert r_true < b64() - d as int by {};
        assert rem as int == r_true + b64() || rem as int == r_true by {};
        q1 = q1.wrapping_sub(1);
        assert q1 as int == q_true - 1 by {};
        rem = rem.wrapping_add(d);
        assert rem as int == r_true + d as int by {};
    } else {
        assert r_true >= 0 && rem as int == r_true by {};
        assert q_true * d as int <= u1 as int * b64() + u0 as int by {};
        mul_lt_cancel(d as int, q_true, b64());
        assert q1 as int == q_true by {};
    }
    if unlikely(rem >= d) {
        assert q1 as int * d as int + rem as int == u1 as int * b64() + u0 as int by {};
        assert (q1 as int + 1) * d as int <= u1 as int * b64() + u0 as int by {};
        mul_le_nn(u1 as int + 1, d as int, b64(), b64());
        mul_lt_cancel(d as int, q1 as int + 1, b64());
        q1 = q1 + 1;
        rem = rem - d;
    }
    *r = rem;
    return q1;
}

const fn use_i128() bool {
    return unsafe sc_has_i128() != 0;
}

// The 8 bytes of `x` in reverse order: halves swapped, then quarters, then bytes.
const fn bswap64(x: u64) u64 {
    let mut v = x << 32 | x >> 32;
    v = (v & 0x0000FFFF0000FFFF) << 16 | v >> 16 & 0x0000FFFF0000FFFF;
    return (v & 0x00FF00FF00FF00FF) << 8 | v >> 8 & 0x00FF00FF00FF00FF;
}

// The 64 bits of `x` in reverse order: bytes reversed, then nibbles, pairs and bits within each.
const fn rev64(x: u64) u64 {
    let mut v = bswap64(x);
    v = (v & 0x0F0F0F0F0F0F0F0F) << 4 | v >> 4 & 0x0F0F0F0F0F0F0F0F;
    v = (v & 0x3333333333333333) << 2 | v >> 2 & 0x3333333333333333;
    return (v & 0x5555555555555555) << 1 | v >> 1 & 0x5555555555555555;
}

// Overflow in the `UInt` and `Int` operators (runtime primitives): the built-in trap with message `msg`, or a
// return when the build wraps, and the operator then yields the wrapped value. A zero divisor and MIN / -1 trap
// in every profile, as the built-in `/` and `%` do.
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

// IntBits: the representation both signedness wrappers share.

// The limb vector itself. Everything whose meaning does not depend on signedness lives here, so `UInt`
// and `Int` share one implementation of it rather than one converting into the other at every call.
struct IntBits<const BITS: usize> {
    limbs: [u64; (BITS + 63) / 64],
}

spec fn base64(k: int) int
    requires k >= 0
    decreases k
{
    if k == 0 {
        return 1;
    }
    return b64() * base64(k - 1);
}

lemma base64_pos(k: int)
    requires k >= 0
    ensures base64(k) >= 1
    decreases k
{
    if k > 0 {
        base64_pos(k - 1);
    }
}

lemma base64_add(a: int, b: int)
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

lemma pow2_pos(e: int)
    requires e >= 0
    ensures pow_int(2, e) >= 1
    decreases e
{
    if e > 0 {
        pow2_pos(e - 1);
    }
}

lemma pow2_add(a: int, b: int)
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

lemma pow2_1()
    ensures pow_int(2, 0) == 1 && pow_int(2, 1) == 2
{
    assert pow_int(2, 0) == 1 by {};
    assert pow_int(2, 1) == 2 * pow_int(2, 0) by {};
}

lemma pow2_64()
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

lemma pow2_mono(a: int, b: int)
    requires 0 <= a && a <= b
    ensures pow_int(2, a) <= pow_int(2, b)
    decreases b - a
{
    if a < b {
        pow2_mono(a, b - 1);
        pow2_pos(b - 1);
    }
}

lemma base64_eq_pow2(k: int)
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

lemma shl1_eq_pow2(k: u64)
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

lemma u64_shr_eq_one(x: u64, e: u64)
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

lemma div_mod_unique(x: int, d: int, q: int, r: int)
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

lemma u64_bit0_split(v: u64)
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

lemma add_limb0_ident(a: u64, b: u64)
    ensures (a.wrapping_add(b) < a) as u64 <= 1
    ensures a.wrapping_add(b) as int + ((a.wrapping_add(b) < a) as u64) as int * b64() == a as int + b as int
{}

lemma sub_limb0_ident(a: u64, b: u64)
    ensures (a < b) as u64 <= 1
    ensures a.wrapping_sub(b) as int - ((a < b) as u64) as int * b64() == a as int - b as int
{}

lemma mask_pow2_mod(v: u64, k: u64)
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

lemma or_zero_iff(a: u64, b: u64)
    ensures (a | b) == 0u64 == (a == 0u64 && b == 0u64)
{}

lemma xor_zero_iff(a: u64, b: u64)
    ensures (a ^ b) == 0u64 == (a == b)
{}

lemma width_pow2_split(bits: int)
    requires bits >= 1
    ensures bits % 64 == 0 ==> pow_int(2, bits) == base64(bits / 64)
    ensures bits % 64 != 0 ==> pow_int(2, bits) == base64(bits / 64) * pow_int(2, bits % 64)
{
    base64_eq_pow2(bits / 64);
    if bits % 64 != 0 {
        pow2_add(64 * (bits / 64), bits % 64);
    }
}

lemma clz_norm_pow2(d: u64, s: u64)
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
const fn norm_u64(x: u64) (u64, u64)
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

lemma wadd_carry_eq(x: u64, y: u64, s: u64)
    requires s == x.wrapping_add(y)
    ensures s as int + (s < x) as int * b64() == x as int + y as int
{
    if x as int + y as int < b64() {
        assert s as int == x as int + y as int && !(s < x) by {};
    } else {
        assert s as int == x as int + y as int - b64() && s < x by {};
    }
}

lemma wsub_borrow_eq(x: u64, y: u64, d: u64)
    requires d == x.wrapping_sub(y)
    ensures d as int + y as int == x as int + (x < y) as int * b64()
{
    if x >= y {
        assert d as int == x as int - y as int && !(x < y) by {};
    } else {
        assert d as int == x as int - y as int + b64() && x < y by {};
    }
}

lemma add_limb_ident(a: u64, b: u64, cin: u64)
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

lemma sub_top_limb_mask(a: u64, b: u64, bin: u64, k: u64, d2: u64, borrow: u64)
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

lemma u64_shl0(a: u64)
    ensures a << 0u64 == a
{}

lemma u64_shr0(a: u64)
    ensures a >> 0u64 == a
{}

lemma u64_or0(a: u64)
    ensures (a | 0u64) == a
{}

lemma u64_as_i64_split(u: u64)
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

lemma shl_u64_split(v: u64, s: u64)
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

lemma or_shl_add(v: u64, s: u64, x: u64)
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

lemma shr_wrap_not(x: u64, s: u64)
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

lemma shl_wrap_not(x: u64, s: u64)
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

lemma bit_ops_lt_pow2(a: u64, b: u64, k: u64)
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

lemma shr_top_lt_pow2(v: u64, k: u64)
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

lemma limbs_val_all_eq<const BITS: usize>(a: &IntBits<BITS>, b: &IntBits<BITS>, k: usize)
    requires k <= IntBits::<BITS>::nlimbs()
    requires forall i in 0..k { a.limbs[i] == b.limbs[i] }
    ensures a.limbs_val(k) == b.limbs_val(k)
    decreases k
{
    if k > 0 {
        limbs_val_all_eq::<BITS>(a, b, k - 1);
    }
}

lemma i64_ashr_split(hi: i64, s: u64)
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

lemma pow2_le_base64_nlimbs(bits: usize, n: usize)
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
const fn set_arr<const N: usize>(a: &mut [u64; N], idx: usize, v: u64)
    requires idx < N
    ensures a[idx] == v && forall j in 0..N { j == idx || a[j] == old(*a)[j] }
{
    unsafe a[idx] = v;
}

lemma uval_bounds_combine(lo: int, hi: int, b: int, p: int)
    requires 0 <= lo && lo < b && 0 <= hi && hi < p && b >= 1 && p >= 1
    ensures 0 <= lo + hi * b && lo + hi * b < b * p
{
    mul_le_nn(hi, p - 1, b, b);
    mul_comm(b, p);
    assert (p - 1) * b == p * b - b by {};
}

lemma add_carry_split(a: int, b: int, r: int, c: u64, p: int)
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

lemma sub_borrow_split(a: int, b: int, r: int, k: u64, p: int)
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

lemma add_step_limb(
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

lemma sub_step_limb(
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

lemma base64_small()
    ensures base64(0) == 1 && base64(1) == b64() && base64(2) == b128()
{
    assert base64(0) == 1 by {};
    assert base64(1) == b64() * base64(0) by {};
    assert base64(2) == b64() * base64(1) by {};
}

lemma base64_small4()
    ensures base64(0) == 1 && base64(1) == b64() && base64(2) == b128() && base64(3) == b192()
{
    base64_small();
    assert base64(3) == b64() * base64(2) by {};
}

lemma sub_limb_ident(a: u64, b: u64, bin: u64)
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

extend<const BITS: usize> IntBits<BITS> {
    spec fn valid(self: &IntBits<BITS>) bool {
        return BITS >= 1 && BITS <= isize::MAX as usize && (BITS % 64 == 0 || self.limbs[BITS / 64] as int < pow_int(
            2,
            (BITS % 64) as int,
        ));
    }

    spec fn limbs_val(self: &IntBits<BITS>, k: usize) int
        decreases k
    {
        if k == 0 || k > BITS / 64 + (BITS % 64 + 63) / 64 {
            return 0;
        }
        return self.limbs_val(k - 1) + self.limbs[k - 1] as int * base64((k - 1) as int);
    }

    lemma limbs_val_step(self: &IntBits<BITS>, i: usize)
        requires i < BITS / 64 + (BITS % 64 + 63) / 64
        ensures self.limbs_val(i + 1) == self.limbs_val(i) + self.limbs[i] as int * base64(i as int)
    {}

    lemma limbs_val_1(self: &IntBits<BITS>)
        requires BITS >= 1
        ensures self.limbs_val(1) == self.limbs[0] as int
    {
        self.limbs_val_step(0);
        assert base64(0) == 1 && self.limbs_val(0) == 0 by {};
        mul_eq_r(base64(0), 1, self.limbs[0] as int);
    }

    lemma limbs_val_hi_0(self: &IntBits<BITS>)
        ensures self.limbs_val_hi(0) == self.uval()
    {
        self.limbs_val_split(0);
        assert base64(0) == 1 && self.limbs_val(0) == 0 by {};
        mul_eq_r(base64(0), 1, self.limbs_val_hi(0));
    }

    lemma limb0_lt_pow2(self: &IntBits<BITS>)
        requires self.valid() && BITS < 64
        ensures BITS / 64 == 0 && BITS % 64 == BITS && BITS % 64 != 0 && self.limbs[0] as int < pow_int(
            2,
            (BITS % 64) as int,
        )
    {
        assert BITS / 64 == 0 && BITS % 64 == BITS && BITS % 64 != 0 by {};
    }

    spec fn uval(self: &IntBits<BITS>) int {
        return self.limbs_val(IntBits::<BITS>::nlimbs());
    }

    spec fn sval(self: &IntBits<BITS>) int {
        return if BITS >= 1 && self.uval() >= pow_int(2, BITS as int - 1) {
            self.uval() - pow_int(2, BITS as int)
        } else {
            self.uval()
        };
    }

    lemma limbs_val_bounds(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        ensures 0 <= self.limbs_val(k) && self.limbs_val(k) < base64(k as int)
        decreases k
    {
        if k > 0 {
            self.limbs_val_bounds(k - 1);
            base64_pos((k - 1) as int);
            assert self.limbs[k - 1] as int <= b64() - 1 by {};
            mul_le_nn(self.limbs[k - 1] as int, b64() - 1, base64((k - 1) as int), base64((k - 1) as int));
        }
    }

    lemma uval_bounds(self: &IntBits<BITS>)
        requires self.valid()
        ensures 0 <= self.uval() && self.uval() < pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);
        if BITS % 64 == 0 {
            self.limbs_val_bounds(n);
            assert n as int == BITS as int / 64 && base64(n as int) == pow_int(2, BITS as int) by {};
        } else {
            self.limbs_val_bounds(n - 1);
            self.limbs_val_step(n - 1);
            let b = base64((n - 1) as int);
            let p = pow_int(2, BITS as int % 64);
            base64_pos((n - 1) as int);
            pow2_pos(BITS as int % 64);
            self.valid_top();
            assert n - 1 == BITS / 64 && (n - 1) as int == BITS as int / 64 && (BITS % 64) as int == BITS as int % 64 by {};
            uval_bounds_combine(self.limbs_val(n - 1), self.limbs[n - 1] as int, b, p);
        }
    }

    lemma limbs_val_zero_range(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        requires forall i in 0..k { self.limbs[i] == 0 }
        ensures self.limbs_val(k) == 0
        decreases k
    {
        if k > 0 {
            self.limbs_val_zero_range(k - 1);
        }
    }

    lemma limbs_val_tail_zero(self: &IntBits<BITS>, lo: usize, hi: usize)
        requires lo <= hi && hi <= IntBits::<BITS>::nlimbs()
        requires forall i in lo..hi { self.limbs[i] == 0 }
        ensures self.limbs_val(hi) == self.limbs_val(lo)
        decreases hi - lo
    {
        if hi > lo {
            self.limbs_val_tail_zero(lo, hi - 1);
        }
    }

    lemma limbs_val_2(self: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 2
        ensures self.uval() == self.limbs[0] as int + self.limbs[1] as int * b64()
    {
        self.limbs_val_step(0);
        self.limbs_val_step(1);
        assert self.limbs_val(0) == 0 && base64(0) == 1 && base64(1) == b64() by {};
    }

    lemma limbs_val_4(self: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 4
        ensures self.uval() == self.limbs[0] as int + self.limbs[1] as int * b64() + self.limbs[2] as int * b128() + self.limbs[3] as int * b192()
    {
        self.limbs_val_step(0);
        self.limbs_val_step(1);
        self.limbs_val_step(2);
        self.limbs_val_step(3);
        base64_small4();
        assert self.limbs_val(0) == 0 by {};
        mul_eq_r(base64(0), 1, self.limbs[0] as int);
        mul_eq_r(base64(1), b64(), self.limbs[1] as int);
        mul_eq_r(base64(2), b128(), self.limbs[2] as int);
        mul_eq_r(base64(3), b192(), self.limbs[3] as int);
        mul_comm(self.limbs[0] as int, base64(0));
        mul_comm(self.limbs[1] as int, base64(1));
        mul_comm(self.limbs[2] as int, base64(2));
        mul_comm(self.limbs[3] as int, base64(3));
        mul_comm(self.limbs[1] as int, b64());
        mul_comm(self.limbs[2] as int, b128());
        mul_comm(self.limbs[3] as int, b192());
    }

    lemma valid_top(self: &IntBits<BITS>)
        requires self.valid() && BITS % 64 != 0
        ensures self.limbs[BITS / 64] as int < pow_int(2, (BITS % 64) as int)
    {}

    lemma limbs_val_unchanged(self: &IntBits<BITS>, other: &IntBits<BITS>, k: usize, idx: usize)
        requires k <= idx && idx < IntBits::<BITS>::nlimbs()
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == idx || self.limbs[j] == other.limbs[j] }
        ensures self.limbs_val(k) == other.limbs_val(k)
        decreases k
    {
        if k > 0 {
            self.limbs_val_unchanged(other, k - 1, idx);
        }
    }

    lemma limbs_val_update_rec(self: &IntBits<BITS>, prev: &IntBits<BITS>, idx: usize, k: usize)
        requires idx < IntBits::<BITS>::nlimbs() && k <= IntBits::<BITS>::nlimbs()
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == idx || self.limbs[j] == prev.limbs[j] }
        ensures k <= idx ==> self.limbs_val(k) == prev.limbs_val(k)
        ensures k > idx ==> self.limbs_val(k) == prev.limbs_val(k) + (self.limbs[idx] as int - prev.limbs[idx] as int) * base64(
            idx as int,
        )
        decreases k
    {
        if k > 0 {
            self.limbs_val_update_rec(prev, idx, k - 1);
            self.limbs_val_step(k - 1);
            prev.limbs_val_step(k - 1);
            if k - 1 == idx {
                assert (self.limbs[idx] as int - prev.limbs[idx] as int) * base64(idx as int) == self.limbs[idx] as int * base64(
                    idx as int,
                ) - prev.limbs[idx] as int * base64(idx as int) by {};
            }
        }
    }

    lemma limbs_val_update(self: &IntBits<BITS>, prev: &IntBits<BITS>, idx: usize)
        requires idx < IntBits::<BITS>::nlimbs()
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == idx || self.limbs[j] == prev.limbs[j] }
        ensures self.uval() == prev.uval() + (self.limbs[idx] as int - prev.limbs[idx] as int) * base64(idx as int)
    {
        self.limbs_val_update_rec(prev, idx, IntBits::<BITS>::nlimbs());
    }

    lemma limbs_val_eq_uval_limb_zero(self: &IntBits<BITS>, idx: usize)
        requires idx < IntBits::<BITS>::nlimbs() && self.uval() == self.limbs_val(idx)
        ensures self.limbs[idx] == 0
    {
        self.limbs_val_split(idx + 1);
        self.limbs_val_step(idx);
        self.limbs_val_hi_nonneg(idx + 1);
        base64_pos(idx as int);
        base64_pos((idx + 1) as int);
        mul_le_nn(0, self.limbs_val_hi(idx + 1), 0, base64((idx + 1) as int));
        if self.limbs[idx] != 0 {
            mul_le_nn(1, self.limbs[idx] as int, 1, base64(idx as int));
        }
    }

    lemma limbs_val_is_zero_iff(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        ensures self.limbs_val(k) == 0 == forall i in 0..k { self.limbs[i] == 0 }
        decreases k
    {
        if k > 0 {
            self.limbs_val_bounds(k - 1);
            base64_pos((k - 1) as int);
            self.limbs_val_is_zero_iff(k - 1);
            if self.limbs[k - 1] != 0 {
                mul_le_nn(1, self.limbs[k - 1] as int, 1, base64((k - 1) as int));
            }
        }
    }

    lemma limbs_val_cmp_at(self: &IntBits<BITS>, other: &IntBits<BITS>, idx: usize, n: usize)
        requires idx < n && n <= IntBits::<BITS>::nlimbs()
        requires forall j in idx + 1..n { self.limbs[j] == other.limbs[j] }
        requires self.limbs[idx] < other.limbs[idx]
        ensures self.limbs_val(n) < other.limbs_val(n)
        decreases n - idx
    {
        if n == idx + 1 {
            self.limbs_val_bounds(idx);
            other.limbs_val_bounds(idx);
            base64_pos(idx as int);
            mul_le_nn(self.limbs[idx] as int + 1, other.limbs[idx] as int, base64(idx as int), base64(idx as int));
        } else {
            self.limbs_val_cmp_at(other, idx, n - 1);
        }
    }

    // Limbs are reached through these two, which are the only places the raw array is touched: the index
    // is checked at every entry point, and `set` masks the top limb, so bits past the width do not
    // exist: the invariant every operation relies on, kept in one place.

    const fn nlimbs() usize
        ensures |r| r == BITS / 64 + (BITS % 64 + 63) / 64 && r as int == (BITS as int + 63) / 64 && (BITS >= 1 ==> r >= 1)
    {
        // `(BITS + 63) / 64` without the overflow of the sum.
        return BITS / 64 + (BITS % 64 + 63) / 64;
    }

    // The live bits of the top limb: all of them when the width is a whole number of limbs.
    const fn top_mask() u64
        ensures |r| BITS % 64 == 0 ==> r == 0xFFFFFFFFFFFFFFFF
        ensures |r| BITS % 64 != 0 ==> r == (1u64 << (BITS % 64) as u64) - 1 && r as int == pow_int(
            2,
            (BITS % 64) as int,
        ) - 1
    {
        if BITS % 64 == 0 {
            return 0xFFFFFFFFFFFFFFFF;
        }
        shl1_eq_pow2((BITS % 64) as u64);
        return (1u64 << (BITS % 64) as u64) - 1;
    }

    @inline
    const fn get(self: &IntBits<BITS>, i: usize) u64
        ensures |r| i < IntBits::<BITS>::nlimbs() && r == self.limbs[i] || i >= IntBits::<BITS>::nlimbs() && r == 0
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if i >= n {
            // Reading past the top limb yields the zero extension, which is what callers mean.
            return 0;
        }
        return unsafe self.limbs[i];
    }

    @trusted
    lemma bits_width_ok()
        ensures BITS >= 1 && BITS <= isize::MAX as usize;

    @always_inline
    const fn set_limb_raw(self: &mut IntBits<BITS>, idx: usize, v: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize && idx < IntBits::<BITS>::nlimbs()
        ensures self.limbs[idx] == v && forall j in 0..IntBits::<BITS>::nlimbs() {
            j == idx || self.limbs[j] == old(self.limbs)[j]
        }
    {
        unsafe self.limbs[idx] = v;
    }

    @always_inline
    const fn set_limbs_2(self: &mut IntBits<BITS>, lo: u64, hi: u64)
        requires BITS >= 128 && BITS <= isize::MAX as usize
        ensures self.limbs[0] == lo && unsafe self.limbs[1] == hi
        ensures forall j in 2..IntBits::<BITS>::nlimbs() { self.limbs[j] == old(self.limbs)[j] }
        ensures old(self.valid()) ==> self.valid()
    {
        unsafe self.limbs[0] = lo;
        unsafe self.limbs[1] = hi;
        assert old(self.valid()) ==> self.valid() by {
            if BITS % 64 != 0 {
                assert BITS / 64 >= 2 && BITS / 64 < IntBits::<BITS>::nlimbs() by {};
            }
        };
    }

    @inline
    const fn set(self: &mut IntBits<BITS>, i: usize, v: u64)
        ensures i < IntBits::<BITS>::nlimbs() ==> self.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            v & IntBits::<BITS>::top_mask()
        } else {
            v
        }
        ensures forall j in 0..IntBits::<BITS>::nlimbs() { j == i || self.limbs[j] == old(self.limbs)[j] }
        ensures old(self.valid()) ==> self.valid()
    {
        if BITS % 64 == 0 {
            if i < BITS / 64 {
                unsafe self.limbs[i] = v;
            }
            return;
        }
        let n = BITS / 64 + 1;
        if i < n {
            unsafe self.limbs[i] = if i + 1 == n {
                v & IntBits::<BITS>::top_mask()
            } else {
                v
            };
            assert old(self.valid()) ==> self.valid() by {
                if i + 1 == n {
                    let k = (BITS % 64) as u64;
                    mask_pow2_mod(v, k);
                }
            };
        }
    }

    @trusted
    lemma zero_struct_ok(self: &IntBits<BITS>)
        ensures BITS >= 1 && BITS <= isize::MAX as usize && forall i in 0..IntBits::<BITS>::nlimbs() {
            self.limbs[i] == 0
        };

    const fn zero() IntBits<BITS>
        ensures |r| r.valid() && r.uval() == 0 && forall i in 0..IntBits::<BITS>::nlimbs() { r.limbs[i] == 0 }
    {
        static_assert(BITS >= 1, "an integer width must be positive");
        let r = IntBits::<BITS> {};
        assert r.valid() && r.uval() == 0 && forall i in 0..IntBits::<BITS>::nlimbs() { r.limbs[i] == 0 } by {
            r.zero_struct_ok();
            if BITS % 64 != 0 {
                pow2_pos((BITS % 64) as int);
            }
            r.limbs_val_zero_range(IntBits::<BITS>::nlimbs());
        };
        return r;
    }

    lemma tail_zero_after_set0(self: &IntBits<BITS>, prev: &IntBits<BITS>)
        requires BITS >= 1 && BITS <= isize::MAX as usize
        requires forall i in 0..IntBits::<BITS>::nlimbs() { prev.limbs[i] == 0 }
        requires forall i in 1..IntBits::<BITS>::nlimbs() { self.limbs[i] == prev.limbs[i] }
        ensures forall i in 1..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {}

    lemma one_ok(self: &IntBits<BITS>, prev: &IntBits<BITS>)
        requires BITS >= 1 && BITS <= isize::MAX as usize && self.limbs[0] == 1
        requires forall i in 0..IntBits::<BITS>::nlimbs() { prev.limbs[i] == 0 }
        requires forall i in 1..IntBits::<BITS>::nlimbs() { self.limbs[i] == prev.limbs[i] }
        ensures self.valid() && self.uval() == 1
    {
        let n = IntBits::<BITS>::nlimbs();
        nlimbs_split(BITS);
        self.tail_zero_after_set0(prev);
        if BITS % 64 != 0 {
            pow2_1();
            pow2_mono(1, (BITS % 64) as int);
            if BITS < 64 {
                assert BITS / 64 == 0 && self.limbs[BITS / 64] == 1 && self.limbs[BITS / 64] as int < pow_int(
                    2,
                    (BITS % 64) as int,
                ) by {};
            } else {
                assert BITS / 64 >= 1 && BITS / 64 < n && self.limbs[BITS / 64] == 0 by {};
            }
        }
        self.limbs_val_tail_zero(1, n);
        self.limbs_val_step(0);
        assert base64(0) == 1 && self.limbs_val(0) == 0 && self.limbs_val(1) == 1 by {};
    }

    const fn from_u64(v: u64) IntBits<BITS>
        ensures |r| r.valid()
        ensures |r| r.limbs[0] == if BITS < 64 {
            v & IntBits::<BITS>::top_mask()
        } else {
            v
        }
        ensures |r| forall i in 1..IntBits::<BITS>::nlimbs() { r.limbs[i] == 0 }
        ensures |r| r.uval() == if BITS < 64 {
            v as int % pow_int(2, BITS as int)
        } else {
            v as int
        }
    {
        static_assert(BITS >= 1, "an integer width must be positive");
        let n = IntBits::<BITS>::nlimbs();
        let mut r = IntBits::<BITS>::zero();
        ghost let r0 = r;
        assert BITS >= 1 && BITS <= isize::MAX as usize by {
            IntBits::<BITS>::bits_width_ok();
        };
        if BITS < 64 {
            let k = BITS as u64;
            pow2_pos(k as int);
            mask_pow2_mod(v, k);
            r.set_limb_raw(0, v & IntBits::<BITS>::top_mask());
            r.tail_zero_after_set0(&r0);
            assert BITS / 64 == 0 && BITS % 64 == BITS && IntBits::<BITS>::top_mask() == (1u64 << k) - 1 by {};
            assert r.limbs[0] == (v & (1u64 << k) - 1) by {};

            assert r.limbs[0] as int == v as int % pow_int(2, BITS as int) && r.limbs[0] as int < pow_int(
                2,
                BITS as int,
            ) by {};
            assert r.limbs[BITS / 64] == r.limbs[0] && (BITS % 64) as int == BITS as int by {};
            assert pow_int(2, (BITS % 64) as int) == pow_int(2, BITS as int) by {};
        } else {
            r.set_limb_raw(0, v);
            r.tail_zero_after_set0(&r0);
            if BITS % 64 != 0 {
                pow2_pos((BITS % 64) as int);
                assert BITS / 64 >= 1 && BITS / 64 < n && r.limbs[BITS / 64] == 0 by {};
            }
        }
        r.limbs_val_tail_zero(1, n);
        r.limbs_val_step(0);
        assert r.limbs_val(0) == 0 && base64(0) == 1 by {};
        return r;
    }

    lemma all_zero_4(self: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 4
        requires self.limbs[0] == 0 && self.limbs[1] == 0 && self.limbs[2] == 0 && self.limbs[3] == 0
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        for i in 0..4usize
            invariant 0 <= i && i <= 4
            invariant forall j in 0..i { self.limbs[j] == 0 }
        {
            if i == 0 {
                assert self.limbs[i] == 0 by {};
            } else if i == 1 {
                assert self.limbs[i] == 0 by {};
            } else if i == 2 {
                assert self.limbs[i] == 0 by {};
            } else {
                assert i == 3 && self.limbs[i] == 0 by {};
            }
        }
    }

    lemma all_zero_9(self: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 9
        requires self.limbs[0] == 0 && self.limbs[1] == 0 && self.limbs[2] == 0 && self.limbs[3] == 0 && self.limbs[4] == 0
        requires self.limbs[5] == 0 && self.limbs[6] == 0 && self.limbs[7] == 0 && self.limbs[8] == 0
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        for i in 0..9usize
            invariant 0 <= i && i <= 9
            invariant forall j in 0..i { self.limbs[j] == 0 }
        {
            if i == 0 {
                assert self.limbs[i] == 0 by {};
            } else if i == 1 {
                assert self.limbs[i] == 0 by {};
            } else if i == 2 {
                assert self.limbs[i] == 0 by {};
            } else if i == 3 {
                assert self.limbs[i] == 0 by {};
            } else if i == 4 {
                assert self.limbs[i] == 0 by {};
            } else if i == 5 {
                assert self.limbs[i] == 0 by {};
            } else if i == 6 {
                assert self.limbs[i] == 0 by {};
            } else if i == 7 {
                assert self.limbs[i] == 0 by {};
            } else {
                assert i == 8 && self.limbs[i] == 0 by {};
            }
        }
    }

    lemma any_nonzero_not_all_zero(self: &IntBits<BITS>, idx: usize)
        requires idx < IntBits::<BITS>::nlimbs() && self.limbs[idx] != 0
        ensures !forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {}

    lemma is_zero_4_ok(self: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 4
        requires all == (self.limbs[0] | self.limbs[1] | self.limbs[2] | self.limbs[3])
        ensures all == 0 == (self.uval() == 0)
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        self.limbs_val_is_zero_iff(4);
        assert self.uval() == self.limbs_val(4) by {};
        let a01 = self.limbs[0] | self.limbs[1];
        let a012 = a01 | self.limbs[2];
        or_zero_iff(self.limbs[0], self.limbs[1]);
        or_zero_iff(a01, self.limbs[2]);
        or_zero_iff(a012, self.limbs[3]);
        if all == 0 {
            self.all_zero_4();
        } else if self.limbs[0] != 0 {
            self.any_nonzero_not_all_zero(0);
        } else if self.limbs[1] != 0 {
            self.any_nonzero_not_all_zero(1);
        } else if self.limbs[2] != 0 {
            self.any_nonzero_not_all_zero(2);
        } else {
            self.any_nonzero_not_all_zero(3);
        }
    }

    lemma is_zero_9_ok(self: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 9
        requires all == (self.limbs[0] | self.limbs[1] | (self.limbs[2] | self.limbs[3]) | (self.limbs[4] | self.limbs[5] | (self.limbs[6] | self.limbs[7])) | self.limbs[8])
        ensures all == 0 == (self.uval() == 0)
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        self.limbs_val_is_zero_iff(9);
        assert self.uval() == self.limbs_val(9) by {};
        let a01 = self.limbs[0] | self.limbs[1];
        let a23 = self.limbs[2] | self.limbs[3];
        let a45 = self.limbs[4] | self.limbs[5];
        let a67 = self.limbs[6] | self.limbs[7];
        let a03 = a01 | a23;
        let a47 = a45 | a67;
        let a07 = a03 | a47;
        or_zero_iff(self.limbs[0], self.limbs[1]);
        or_zero_iff(self.limbs[2], self.limbs[3]);
        or_zero_iff(self.limbs[4], self.limbs[5]);
        or_zero_iff(self.limbs[6], self.limbs[7]);
        or_zero_iff(a01, a23);
        or_zero_iff(a45, a67);
        or_zero_iff(a03, a47);
        or_zero_iff(a07, self.limbs[8]);
        if all == 0 {
            self.all_zero_9();
        } else if self.limbs[0] != 0 {
            self.any_nonzero_not_all_zero(0);
        } else if self.limbs[1] != 0 {
            self.any_nonzero_not_all_zero(1);
        } else if self.limbs[2] != 0 {
            self.any_nonzero_not_all_zero(2);
        } else if self.limbs[3] != 0 {
            self.any_nonzero_not_all_zero(3);
        } else if self.limbs[4] != 0 {
            self.any_nonzero_not_all_zero(4);
        } else if self.limbs[5] != 0 {
            self.any_nonzero_not_all_zero(5);
        } else if self.limbs[6] != 0 {
            self.any_nonzero_not_all_zero(6);
        } else if self.limbs[7] != 0 {
            self.any_nonzero_not_all_zero(7);
        } else {
            self.any_nonzero_not_all_zero(8);
        }
    }

    const fn is_zero(self: &IntBits<BITS>) bool
        ensures |r| r == (self.uval() == 0)
        ensures |r| r == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if n == 4 {
            let all = unsafe self.limbs[0] | unsafe self.limbs[1] | unsafe self.limbs[2] | unsafe self.limbs[3];

            assert all == 0 == (self.uval() == 0) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == 0
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.is_zero_4_ok(all);
            };
            return all == 0;
        }
        if n == 9 {
            let a01 = unsafe self.limbs[0] | unsafe self.limbs[1];
            let a23 = unsafe self.limbs[2] | unsafe self.limbs[3];
            let a45 = unsafe self.limbs[4] | unsafe self.limbs[5];
            let a67 = unsafe self.limbs[6] | unsafe self.limbs[7];
            let all = a01 | a23 | (a45 | a67) | unsafe self.limbs[8];

            assert all == 0 == (self.uval() == 0) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == 0
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.is_zero_9_ok(all);
            };
            return all == 0;
        }
        for i in 0..n
            invariant forall j in 0..i { self.limbs[j] == 0 }
        {
            if unsafe self.limbs[i] != 0 {
                assert self.uval() != 0 by {
                    IntBits::<BITS>::bits_width_ok();
                    nlimbs_split(BITS);
                    self.limbs_val_is_zero_iff(n);
                };
                return false;
            }
        }
        assert self.uval() == 0 by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
            self.limbs_val_is_zero_iff(n);
        };
        return true;
    }

    // Bit `i` counted from the least significant, 0 past the top.
    const fn bit(self: &IntBits<BITS>, i: usize) u64
        ensures |r| r <= 1 && (i >= BITS ==> r == 0)
        ensures |r| i < BITS ==> r == (self.limbs[i / 64] >> (i % 64) as u64 & 1u64)
    {
        if i >= BITS {
            return 0;
        }
        return unsafe self.limbs[i / 64] >> (i % 64) as u64 & 1u64;
    }

    const fn set_bit(self: &mut IntBits<BITS>, i: usize, on: bool)
        ensures i < BITS ==> self.bit(i) == if on {
            1u64
        } else {
            0u64
        }
        ensures forall j in 0..IntBits::<BITS>::nlimbs() { j == i / 64 || self.limbs[j] == old(self.limbs)[j] }
        ensures old(self.valid()) ==> self.valid()
    {
        if i >= BITS {
            return;
        }
        let mask = 1u64 << (i % 64) as u64;
        let cur = self.get(i / 64);
        if on {
            self.set(i / 64, cur | mask);
        } else {
            self.set(i / 64, cur & ~mask);
        }
    }

    // The limbs up to the highest nonzero one: 0 for zero. Multiplication and division run over these
    // only, so a short value costs what its size does, not what the width does.
    const fn len(self: &IntBits<BITS>) usize
        ensures |r| r <= IntBits::<BITS>::nlimbs()
        ensures |r| r == 0 == (self.uval() == 0)
        ensures |r| r > 0 ==> self.limbs[r - 1] != 0
        ensures |r| forall i in r..IntBits::<BITS>::nlimbs() { self.limbs[i] == 0 }
        ensures |r| self.limbs_val(r) == self.uval()
    {
        let nl = BITS / 64 + (BITS % 64 + 63) / 64;
        let mut n = nl;
        while n > 0 && unsafe self.limbs[n - 1] == 0
            invariant n <= nl && forall i in n..nl { self.limbs[i] == 0 }
        {
            n = n - 1;
        }
        assert self.limbs_val(n) == self.uval() && n == 0 == (self.uval() == 0) by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
            self.limbs_val_tail_zero(n, nl);
            self.limbs_val_is_zero_iff(nl);
        };
        return n;
    }

    lemma top_bit_bounds(self: &IntBits<BITS>, i: usize, l: u64, bit_in_limb: usize)
        requires self.valid() && i < IntBits::<BITS>::nlimbs() && l == self.limbs[i] && l != 0
        requires forall j in i + 1..IntBits::<BITS>::nlimbs() { self.limbs[j] == 0 }
        requires bit_in_limb < 64 && pow_int(2, bit_in_limb as int) <= l as int && l as int < pow_int(
            2,
            bit_in_limb as int + 1,
        )
        ensures i * 64 + bit_in_limb < BITS
        ensures pow_int(2, (i * 64 + bit_in_limb) as int) <= self.uval()
        ensures self.uval() < pow_int(2, (i * 64 + bit_in_limb) as int + 1)
        ensures self.uval() > 0
    {
        let n = IntBits::<BITS>::nlimbs();
        nlimbs_split(BITS);
        if i + 1 == n && BITS % 64 != 0 {
            self.valid_top();
            if bit_in_limb >= BITS % 64 {
                pow2_mono((BITS % 64) as int, bit_in_limb as int);
                assert false by {};
            }
        }
        let res = i * 64 + bit_in_limb;
        self.limbs_val_tail_zero(i + 1, n);
        self.limbs_val_step(i);
        self.limbs_val_bounds(i);
        pow2_pos(bit_in_limb as int);
        pow2_pos(res as int);
        base64_eq_pow2(i as int);
        base64_pos(i as int);
        pow2_add(64 * i as int, bit_in_limb as int);
        pow2_add(64 * i as int, bit_in_limb as int + 1);
        mul_eq_r(base64(i as int), pow_int(2, 64 * i as int), pow_int(2, bit_in_limb as int));
        mul_eq_r(base64(i as int), pow_int(2, 64 * i as int), pow_int(2, bit_in_limb as int + 1));
        assert pow_int(2, res as int) == pow_int(2, bit_in_limb as int) * base64(i as int) by {};
        assert pow_int(2, res as int + 1) == pow_int(2, bit_in_limb as int + 1) * base64(i as int) by {};
        mul_le_nn(pow_int(2, bit_in_limb as int), l as int, base64(i as int), base64(i as int));
        mul_le_nn(l as int + 1, pow_int(2, bit_in_limb as int + 1), base64(i as int), base64(i as int));
    }

    // Index of the highest set bit, or -1 for zero. Drives division's iteration count.
    const fn top_bit(self: &IntBits<BITS>) i64
        requires self.valid()
        ensures |r| self.uval() == 0 ==> r == -1
        ensures |r| self.uval() > 0 ==> 0 <= r && r as int < BITS as int && pow_int(2, r as int) <= self.uval() && self.uval() < pow_int(
            2,
            r as int + 1,
        )
    {
        let n = IntBits::<BITS>::nlimbs();
        self.limbs_val_is_zero_iff(n);
        let mut i = n;
        while i > 0
            invariant i <= n && forall j in i..n { self.limbs[j] == 0 }
        {
            i = i - 1;
            let l = unsafe self.limbs[i];
            if l != 0 {
                let bit_in_limb = 63 - l.leading_zeros();
                u64_shr_eq_one(l, bit_in_limb as u64);
                self.top_bit_bounds(i, l, bit_in_limb);
                let res = i * 64 + bit_in_limb;
                return res as i64;
            }
        }
        assert self.uval() == 0 by {};
        return -1;
    }

    // Identical at the bit level for both signednesses, which is the whole reason this type exists.
    // `carry` reports the carry OUT of the top limb: an unsigned overflow, and what signed overflow
    // detection is derived from.

    lemma add_limb_pair(self: &IntBits<BITS>, other: &IntBits<BITS>, r: &IntBits<BITS>, i: usize, cin: u64, cout: u64)
        requires i < IntBits::<BITS>::nlimbs() && cin <= 1 && cout <= 1
        requires r.limbs_val(i) + cin as int * base64(i as int) == self.limbs_val(i) + other.limbs_val(i)
        requires r.limbs[i] as int + cout as int * b64() == self.limbs[i] as int + other.limbs[i] as int + cin as int
        ensures r.limbs_val(i + 1) + cout as int * base64((i + 1) as int) == self.limbs_val(i + 1) + other.limbs_val(
            i + 1,
        )
    {
        r.limbs_val_step(i);
        self.limbs_val_step(i);
        other.limbs_val_step(i);
        assert base64(i as int + 1) == b64() * base64(i as int) by {};
        add_step_limb(
            self.limbs_val(i),
            other.limbs_val(i),
            r.limbs_val(i),
            self.limbs[i],
            other.limbs[i],
            r.limbs[i],
            cin,
            cout,
            base64(i as int),
            base64(i as int + 1),
        );
    }

    lemma sub_limb_pair(self: &IntBits<BITS>, other: &IntBits<BITS>, r: &IntBits<BITS>, i: usize, bin: u64, bout: u64)
        requires i < IntBits::<BITS>::nlimbs() && bin <= 1 && bout <= 1
        requires r.limbs_val(i) - bin as int * base64(i as int) == self.limbs_val(i) - other.limbs_val(i)
        requires r.limbs[i] as int - bout as int * b64() == self.limbs[i] as int - other.limbs[i] as int - bin as int
        ensures r.limbs_val(i + 1) - bout as int * base64((i + 1) as int) == self.limbs_val(i + 1) - other.limbs_val(
            i + 1,
        )
    {
        r.limbs_val_step(i);
        self.limbs_val_step(i);
        other.limbs_val_step(i);
        assert base64(i as int + 1) == b64() * base64(i as int) by {};
        sub_step_limb(
            self.limbs_val(i),
            other.limbs_val(i),
            r.limbs_val(i),
            self.limbs[i],
            other.limbs[i],
            r.limbs[i],
            bin,
            bout,
            base64(i as int),
            base64(i as int + 1),
        );
    }

    lemma add_256_ok(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        c0: u64,
        t1: u64,
        c1: u64,
        t2: u64,
        c2: u64,
        t3: u64,
        c3: u64,
    )
        requires BITS == 256
        requires r.limbs[0] == self.limbs[0].wrapping_add(other.limbs[0]) && c0 == (r.limbs[0] < self.limbs[0]) as u64
        requires t1 == self.limbs[1].wrapping_add(other.limbs[1]) && r.limbs[1] == t1.wrapping_add(c0) && c1 == ((t1 < self.limbs[1]) as u64 | (r.limbs[1] < t1) as u64)
        requires t2 == self.limbs[2].wrapping_add(other.limbs[2]) && r.limbs[2] == t2.wrapping_add(c1) && c2 == ((t2 < self.limbs[2]) as u64 | (r.limbs[2] < t2) as u64)
        requires t3 == self.limbs[3].wrapping_add(other.limbs[3]) && r.limbs[3] == t3.wrapping_add(c2) && c3 == ((t3 < self.limbs[3]) as u64 | (r.limbs[3] < t3) as u64)
        ensures r.valid() && c3 <= 1
        ensures r.uval() + c3 as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures c3 == 0 ==> r.uval() == self.uval() + other.uval()
        ensures c3 == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        assert IntBits::<BITS>::nlimbs() == 4 && r.limbs_val(0) == 0 && self.limbs_val(0) == 0 && other.limbs_val(0) == 0 by {};
        add_limb0_ident(self.limbs[0], other.limbs[0]);
        self.add_limb_pair(other, r, 0, 0, c0);
        add_limb_ident(self.limbs[1], other.limbs[1], c0);
        self.add_limb_pair(other, r, 1, c0, c1);
        add_limb_ident(self.limbs[2], other.limbs[2], c1);
        self.add_limb_pair(other, r, 2, c1, c2);
        add_limb_ident(self.limbs[3], other.limbs[3], c2);
        self.add_limb_pair(other, r, 3, c2, c3);
        self.add_finish_even(other, r, 4, c3);
        add_carry_split(self.uval(), other.uval(), r.uval(), c3, pow_int(2, BITS as int));
    }

    lemma add_top_step(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        i: usize,
        cin: u64,
        s2: u64,
        top_c: u64,
    )
        requires self.valid() && other.valid() && r.valid() && BITS % 64 != 0 && i < IntBits::<BITS>::nlimbs() && i + 1 == IntBits::<
            BITS
        >::nlimbs() && cin <= 1
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        requires prev_r.limbs_val(i) + cin as int * base64(i as int) == self.limbs_val(i) + other.limbs_val(i)
        requires s2 as int == self.limbs[i] as int + other.limbs[i] as int + cin as int || s2 as int + b64() == self.limbs[i] as int + other.limbs[i] as int + cin as int
        requires r.limbs[i] as int + top_c as int * pow_int(2, (BITS % 64) as int) == s2 as int
        ensures top_c <= 1 && r.uval() + top_c as int * pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let k = (BITS % 64) as u64;
        let a = self.limbs[i];
        let b = other.limbs[i];
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);
        self.valid_top();
        other.valid_top();
        pow2_64();
        pow2_1();
        pow2_add(63, 1);
        pow2_pos(k as int);
        pow2_mono(k as int, 63);
        assert i == BITS / 64 && pow_int(2, 64) == pow_int(2, 63) * 2 && pow_int(2, k as int) <= 9223372036854775808 by {};
        let top_val = r.limbs[i];
        assert a as int < pow_int(2, k as int) && b as int < pow_int(2, k as int) by {};
        assert s2 as int == a as int + b as int + cin as int by {};
        let pk = pow_int(2, k as int);
        assert s2 as int < 2 * pk by {};
        assert top_val as int + top_c as int * pk == s2 as int by {};
        if top_c >= 2 {
            mul_le_nn(2, top_c as int, pk, pk);
            assert false by {};
        }
        assert top_c <= 1 by {};
        r.limbs_val_unchanged(prev_r, i, i);
        r.limbs_val_step(i);
        self.limbs_val_step(i);
        other.limbs_val_step(i);
        let bi = base64(i as int);

        assert bi == base64(BITS as int / 64) && pk == pow_int(2, BITS as int % 64) && bi * pk == pow_int(
            2,
            BITS as int,
        ) by {};
        mul_eq_r(top_val as int + top_c as int * pk, a as int + b as int + cin as int, bi);
        assert top_c as int * pk * bi == top_c as int * (bi * pk) by {};
        mul_eq_r(bi * pk, pow_int(2, BITS as int), top_c as int);
        assert r.limbs_val(i + 1) == r.uval() && self.limbs_val(i + 1) == self.uval() && other.limbs_val(i + 1) == other.uval() by {};
    }

    lemma sub_top_step(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        i: usize,
        bin: u64,
        d2: u64,
        borrow: u64,
    )
        requires self.valid() && other.valid() && r.valid() && BITS % 64 != 0 && i < IntBits::<BITS>::nlimbs() && i + 1 == IntBits::<
            BITS
        >::nlimbs() && bin <= 1 && borrow <= 1
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        requires prev_r.limbs_val(i) - bin as int * base64(i as int) == self.limbs_val(i) - other.limbs_val(i)
        requires d2 as int - borrow as int * b64() == self.limbs[i] as int - other.limbs[i] as int - bin as int
        requires r.limbs[i] == (d2 & IntBits::<BITS>::top_mask())
        ensures r.uval() - borrow as int * pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let k = (BITS % 64) as u64;
        let a = self.limbs[i];
        let b = other.limbs[i];
        nlimbs_split(BITS);
        assert i == BITS / 64 && IntBits::<BITS>::top_mask() == (1u64 << k) - 1 by {};
        width_pow2_split(BITS as int);
        self.valid_top();
        other.valid_top();
        sub_top_limb_mask(a, b, bin, k, d2, borrow);
        let top_val = r.limbs[i];
        assert top_val == (d2 & (1u64 << k) - 1) by {};
        r.limbs_val_unchanged(prev_r, i, i);
        r.limbs_val_step(i);
        self.limbs_val_step(i);
        other.limbs_val_step(i);
        let bi = base64(i as int);
        let pk = pow_int(2, k as int);

        assert bi == base64(BITS as int / 64) && pk == pow_int(2, BITS as int % 64) && bi * pk == pow_int(
            2,
            BITS as int,
        ) by {};
        mul_eq_r(top_val as int - borrow as int * pk, a as int - b as int - bin as int, bi);
        assert borrow as int * pk * bi == borrow as int * (bi * pk) by {};
        mul_eq_r(bi * pk, pow_int(2, BITS as int), borrow as int);
        assert r.limbs_val(i + 1) == r.uval() && self.limbs_val(i + 1) == self.uval() && other.limbs_val(i + 1) == other.uval() by {};
    }

    lemma add_finish_even(self: &IntBits<BITS>, other: &IntBits<BITS>, r: &IntBits<BITS>, n: usize, carry: u64)
        requires BITS % 64 == 0 && n == BITS / 64 + (BITS % 64 + 63) / 64 && carry <= 1
        requires r.limbs_val(n) + carry as int * base64(n as int) == self.limbs_val(n) + other.limbs_val(n)
        ensures r.valid() && r.uval() + carry as int * pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);

        assert n == IntBits::<BITS>::nlimbs() && n as int == BITS as int / 64 && base64(n as int) == pow_int(
            2,
            BITS as int,
        ) by {};
        mul_eq_r(base64(n as int), pow_int(2, BITS as int), carry as int);
        mul_comm(carry as int, base64(n as int));
        mul_comm(carry as int, pow_int(2, BITS as int));
        assert r.uval() == r.limbs_val(n) && self.uval() == self.limbs_val(n) && other.uval() == other.limbs_val(n) by {};
    }

    lemma sub_finish_even(self: &IntBits<BITS>, other: &IntBits<BITS>, r: &IntBits<BITS>, n: usize, borrow: u64)
        requires BITS % 64 == 0 && n == BITS / 64 + (BITS % 64 + 63) / 64 && borrow <= 1
        requires r.limbs_val(n) - borrow as int * base64(n as int) == self.limbs_val(n) - other.limbs_val(n)
        ensures r.valid() && r.uval() - borrow as int * pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);

        assert n == IntBits::<BITS>::nlimbs() && n as int == BITS as int / 64 && base64(n as int) == pow_int(
            2,
            BITS as int,
        ) by {};
        mul_eq_r(base64(n as int), pow_int(2, BITS as int), borrow as int);
        mul_comm(borrow as int, base64(n as int));
        mul_comm(borrow as int, pow_int(2, BITS as int));
        assert r.uval() == r.limbs_val(n) && self.uval() == self.limbs_val(n) && other.uval() == other.limbs_val(n) by {};
    }

    @inline
    fn add_carry_128(self: &IntBits<BITS>, other: &IntBits<BITS>, carry_out: *mut u64) IntBits<BITS>
        requires BITS == 128 && self.valid() && other.valid() && carry_out != null
        ensures |r| r.valid() && unsafe *carry_out <= 1
        ensures |r| r.uval() + (unsafe *carry_out) as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 0 ==> r.uval() == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let mut lo: u64 = 0;
        let mut hi: u64 = 0;
        let mut c: u64 = 0;
        unsafe sc_i128_add(
            unsafe self.limbs[0],
            unsafe self.limbs[1],
            unsafe other.limbs[0],
            unsafe other.limbs[1],
            &mut lo,
            &mut hi,
            &mut c,
        );
        let mut r = IntBits::<BITS>::zero();
        unsafe r.limbs[0] = lo;
        unsafe r.limbs[1] = hi;

        assert r.valid() && c <= 1 && r.uval() + c as int * pow_int(2, BITS as int) == self.uval() + other.uval() && (c == 0 ==> r.uval() == self.uval() + other.uval()) && (c == 1 ==> r.uval() + pow_int(
            2,
            BITS as int,
        ) == self.uval() + other.uval()) by {
            r.limbs_val_2();
            self.limbs_val_2();
            other.limbs_val_2();
            base64_small();
            width_pow2_split(128);
            assert pow_int(2, 0) == 1 && BITS as int / 64 == 2 && pow_int(2, BITS as int) == b128() by {};
            mul_eq_r(b128(), pow_int(2, BITS as int), c as int);
            add_carry_split(self.uval(), other.uval(), r.uval(), c, pow_int(2, BITS as int));
        };
        unsafe *carry_out = c;
        return r;
    }

    @inline
    fn add_carry_256(self: &IntBits<BITS>, other: &IntBits<BITS>, carry_out: *mut u64) IntBits<BITS>
        requires BITS == 256 && self.valid() && other.valid() && carry_out != null
        ensures |r| r.valid() && unsafe *carry_out <= 1
        ensures |r| r.uval() + (unsafe *carry_out) as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 0 ==> r.uval() == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let mut r = IntBits::<BITS> {};
        let a0 = unsafe self.limbs[0];
        let b0 = unsafe other.limbs[0];
        let s0 = a0.wrapping_add(b0);
        let c0 = (s0 < a0) as u64;
        unsafe r.limbs[0] = s0;
        let a1 = unsafe self.limbs[1];
        let b1 = unsafe other.limbs[1];
        let t1 = a1.wrapping_add(b1);
        let s1 = t1.wrapping_add(c0);
        let c1 = (t1 < a1) as u64 | (s1 < t1) as u64;
        unsafe r.limbs[1] = s1;
        let a2 = unsafe self.limbs[2];
        let b2 = unsafe other.limbs[2];
        let t2 = a2.wrapping_add(b2);
        let s2 = t2.wrapping_add(c1);
        let c2 = (t2 < a2) as u64 | (s2 < t2) as u64;
        unsafe r.limbs[2] = s2;
        let a3 = unsafe self.limbs[3];
        let b3 = unsafe other.limbs[3];
        let t3 = a3.wrapping_add(b3);
        let s3 = t3.wrapping_add(c2);
        let c3 = (t3 < a3) as u64 | (s3 < t3) as u64;
        unsafe r.limbs[3] = s3;
        self.add_256_ok(other, &r, c0, t1, c1, t2, c2, t3, c3);
        unsafe *carry_out = c3;
        return r;
    }

    @inline
    fn add_carry_loop(self: &IntBits<BITS>, other: &IntBits<BITS>, carry_out: *mut u64) IntBits<BITS>
        requires self.valid() && other.valid() && carry_out != null
        ensures |r| r.valid() && unsafe *carry_out <= 1
        ensures |r| r.uval() + (unsafe *carry_out) as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 0 ==> r.uval() == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        let mut r = IntBits::<BITS>::zero();
        let mut carry: u64 = 0;
        let full = BITS / 64;
        for i in 0..full
            invariant r.valid() && carry <= 1
            invariant r.limbs_val(i) + carry as int * base64(i as int) == self.limbs_val(i) + other.limbs_val(i)
        {
            let a = unsafe self.limbs[i];
            let b = unsafe other.limbs[i];
            let cin = carry;
            let s1 = a.wrapping_add(b); // the sum modulo 2^64: the carry test below reads the lost bit
            let c1 = (s1 < a) as u64;
            let s2 = s1.wrapping_add(cin);
            let c2 = (s2 < s1) as u64;
            ghost let prev_r = r;
            unsafe r.limbs[i] = s2;
            carry = c1 | c2;

            assert r.valid() && carry <= 1 && r.limbs_val(i + 1) + carry as int * base64((i + 1) as int) == self.limbs_val(
                i + 1,
            ) + other.limbs_val(i + 1) by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                add_limb_ident(a, b, cin);
                if BITS % 64 != 0 {
                    assert i < BITS / 64 && i != BITS / 64 && r.limbs[BITS / 64] == prev_r.limbs[BITS / 64] by {};
                }
                r.limbs_val_unchanged(&prev_r, i, i);
                self.add_limb_pair(other, &r, i, cin, carry);
            };
        }
        // For a partial top limb the carry sits INSIDE the u64, one past the width's top bit:
        // both operands are masked, so the sum holds at most one bit there.
        if BITS % 64 != 0 {
            let a = unsafe self.limbs[full];
            let b = unsafe other.limbs[full];
            let cin = carry;
            let s2 = a.wrapping_add(b).wrapping_add(cin);
            ghost let prev_r = r;
            r.set(full, s2);
            carry = s2 >> (BITS % 64) as u64;

            assert r.valid() && carry <= 1 && r.uval() + carry as int * pow_int(2, BITS as int) == self.uval() + other.uval() && (carry == 0 ==> r.uval() == self.uval() + other.uval()) && (carry == 1 ==> r.uval() + pow_int(
                2,
                BITS as int,
            ) == self.uval() + other.uval()) by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                width_pow2_split(BITS as int);
                add_limb_ident(a, b, cin);
                IntBits::<BITS>::top_mask_split(s2, r.limbs[full]);
                self.add_top_step(other, &r, &prev_r, full, cin, s2, carry);
                add_carry_split(self.uval(), other.uval(), r.uval(), carry, pow_int(2, BITS as int));
            };
            unsafe *carry_out = carry;
            return r;
        }

        assert r.valid() && r.uval() + carry as int * pow_int(2, BITS as int) == self.uval() + other.uval() && (carry == 0 ==> r.uval() == self.uval() + other.uval()) && (carry == 1 ==> r.uval() + pow_int(
            2,
            BITS as int,
        ) == self.uval() + other.uval()) by {
            nlimbs_split(BITS);
            self.add_finish_even(other, &r, full, carry);
            add_carry_split(self.uval(), other.uval(), r.uval(), carry, pow_int(2, BITS as int));
        };
        unsafe *carry_out = carry;
        return r;
    }

    fn add_carry(self: &IntBits<BITS>, other: &IntBits<BITS>, carry_out: *mut u64) IntBits<BITS>
        requires self.valid() && other.valid() && carry_out != null
        ensures |r| r.valid() && unsafe *carry_out <= 1
        ensures |r| r.uval() + (unsafe *carry_out) as int * pow_int(2, BITS as int) == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 0 ==> r.uval() == self.uval() + other.uval()
        ensures |r| unsafe *carry_out == 1 ==> r.uval() + pow_int(2, BITS as int) == self.uval() + other.uval()
    {
        if BITS == 128 && use_i128() {
            return self.add_carry_128(other, carry_out);
        }
        if BITS == 256 {
            return self.add_carry_256(other, carry_out);
        }
        return self.add_carry_loop(other, carry_out);
    }

    lemma sub_256_ok(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        k0: u64,
        t1: u64,
        k1: u64,
        t2: u64,
        k2: u64,
        t3: u64,
        k3: u64,
    )
        requires BITS == 256
        requires r.limbs[0] == self.limbs[0].wrapping_sub(other.limbs[0]) && k0 == (self.limbs[0] < other.limbs[0]) as u64
        requires t1 == self.limbs[1].wrapping_sub(other.limbs[1]) && r.limbs[1] == t1.wrapping_sub(k0) && k1 == ((self.limbs[1] < other.limbs[1]) as u64 | (t1 < k0) as u64)
        requires t2 == self.limbs[2].wrapping_sub(other.limbs[2]) && r.limbs[2] == t2.wrapping_sub(k1) && k2 == ((self.limbs[2] < other.limbs[2]) as u64 | (t2 < k1) as u64)
        requires t3 == self.limbs[3].wrapping_sub(other.limbs[3]) && r.limbs[3] == t3.wrapping_sub(k2) && k3 == ((self.limbs[3] < other.limbs[3]) as u64 | (t3 < k2) as u64)
        ensures r.valid() && k3 <= 1
        ensures r.uval() - k3 as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures k3 == 0 ==> r.uval() == self.uval() - other.uval()
        ensures k3 == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        assert IntBits::<BITS>::nlimbs() == 4 && r.limbs_val(0) == 0 && self.limbs_val(0) == 0 && other.limbs_val(0) == 0 by {};
        sub_limb0_ident(self.limbs[0], other.limbs[0]);
        self.sub_limb_pair(other, r, 0, 0, k0);
        sub_limb_ident(self.limbs[1], other.limbs[1], k0);
        self.sub_limb_pair(other, r, 1, k0, k1);
        sub_limb_ident(self.limbs[2], other.limbs[2], k1);
        self.sub_limb_pair(other, r, 2, k1, k2);
        sub_limb_ident(self.limbs[3], other.limbs[3], k2);
        self.sub_limb_pair(other, r, 3, k2, k3);
        self.sub_finish_even(other, r, 4, k3);
        sub_borrow_split(self.uval(), other.uval(), r.uval(), k3, pow_int(2, BITS as int));
    }

    @inline
    fn sub_borrow_128(self: &IntBits<BITS>, other: &IntBits<BITS>, borrow_out: *mut u64) IntBits<BITS>
        requires BITS == 128 && self.valid() && other.valid() && borrow_out != null
        ensures |r| r.valid() && unsafe *borrow_out <= 1
        ensures |r| r.uval() - (unsafe *borrow_out) as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 0 ==> r.uval() == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let mut lo: u64 = 0;
        let mut hi: u64 = 0;
        let mut b: u64 = 0;
        unsafe sc_i128_sub(
            unsafe self.limbs[0],
            unsafe self.limbs[1],
            unsafe other.limbs[0],
            unsafe other.limbs[1],
            &mut lo,
            &mut hi,
            &mut b,
        );
        let mut r = IntBits::<BITS>::zero();
        unsafe r.limbs[0] = lo;
        unsafe r.limbs[1] = hi;

        assert r.valid() && b <= 1 && r.uval() - b as int * pow_int(2, BITS as int) == self.uval() - other.uval() && (b == 0 ==> r.uval() == self.uval() - other.uval()) && (b == 1 ==> r.uval() - pow_int(
            2,
            BITS as int,
        ) == self.uval() - other.uval()) by {
            r.limbs_val_2();
            self.limbs_val_2();
            other.limbs_val_2();
            base64_small();
            width_pow2_split(128);
            assert pow_int(2, 0) == 1 && BITS as int / 64 == 2 && pow_int(2, BITS as int) == b128() by {};
            mul_eq_r(b128(), pow_int(2, BITS as int), b as int);
            sub_borrow_split(self.uval(), other.uval(), r.uval(), b, pow_int(2, BITS as int));
        };
        unsafe *borrow_out = b;
        return r;
    }

    @inline
    fn sub_borrow_256(self: &IntBits<BITS>, other: &IntBits<BITS>, borrow_out: *mut u64) IntBits<BITS>
        requires BITS == 256 && self.valid() && other.valid() && borrow_out != null
        ensures |r| r.valid() && unsafe *borrow_out <= 1
        ensures |r| r.uval() - (unsafe *borrow_out) as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 0 ==> r.uval() == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let mut r = IntBits::<BITS> {};
        let a0 = unsafe self.limbs[0];
        let b0 = unsafe other.limbs[0];
        let d0 = a0.wrapping_sub(b0);
        let k0 = (a0 < b0) as u64;
        unsafe r.limbs[0] = d0;
        let a1 = unsafe self.limbs[1];
        let b1 = unsafe other.limbs[1];
        let t1 = a1.wrapping_sub(b1);
        let d1 = t1.wrapping_sub(k0);
        let k1 = (a1 < b1) as u64 | (t1 < k0) as u64;
        unsafe r.limbs[1] = d1;
        let a2 = unsafe self.limbs[2];
        let b2 = unsafe other.limbs[2];
        let t2 = a2.wrapping_sub(b2);
        let d2 = t2.wrapping_sub(k1);
        let k2 = (a2 < b2) as u64 | (t2 < k1) as u64;
        unsafe r.limbs[2] = d2;
        let a3 = unsafe self.limbs[3];
        let b3 = unsafe other.limbs[3];
        let t3 = a3.wrapping_sub(b3);
        let d3 = t3.wrapping_sub(k2);
        let k3 = (a3 < b3) as u64 | (t3 < k2) as u64;
        unsafe r.limbs[3] = d3;
        self.sub_256_ok(other, &r, k0, t1, k1, t2, k2, t3, k3);
        unsafe *borrow_out = k3;
        return r;
    }

    @inline
    fn sub_borrow_loop(self: &IntBits<BITS>, other: &IntBits<BITS>, borrow_out: *mut u64) IntBits<BITS>
        requires self.valid() && other.valid() && borrow_out != null
        ensures |r| r.valid() && unsafe *borrow_out <= 1
        ensures |r| r.uval() - (unsafe *borrow_out) as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 0 ==> r.uval() == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        let mut r = IntBits::<BITS>::zero();
        let mut borrow: u64 = 0;
        let full = BITS / 64;
        for i in 0..full
            invariant r.valid() && borrow <= 1
            invariant r.limbs_val(i) - borrow as int * base64(i as int) == self.limbs_val(i) - other.limbs_val(i)
        {
            let a = unsafe self.limbs[i];
            let b = unsafe other.limbs[i];
            let bin = borrow;
            let d1 = a.wrapping_sub(b);
            let b1 = (a < b) as u64;
            let d2 = d1.wrapping_sub(bin);
            let b2 = (d1 < bin) as u64;
            borrow = b1 | b2;
            ghost let prev_r = r;
            unsafe r.limbs[i] = d2;

            assert r.valid() && borrow <= 1 && r.limbs_val(i + 1) - borrow as int * base64((i + 1) as int) == self.limbs_val(
                i + 1,
            ) - other.limbs_val(i + 1) by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                sub_limb_ident(a, b, bin);
                if BITS % 64 != 0 {
                    assert i < BITS / 64 && i != BITS / 64 && r.limbs[BITS / 64] == prev_r.limbs[BITS / 64] by {};
                }
                r.limbs_val_unchanged(&prev_r, i, i);
                self.sub_limb_pair(other, &r, i, bin, borrow);
            };
        }
        if BITS % 64 != 0 {
            let a = unsafe self.limbs[full];
            let b = unsafe other.limbs[full];
            let bin = borrow;
            let d1 = a.wrapping_sub(b);
            let b1 = (a < b) as u64;
            let d2 = d1.wrapping_sub(bin);
            let b2 = (d1 < bin) as u64;
            borrow = b1 | b2;
            ghost let prev_r = r;
            r.set(full, d2);

            assert r.valid() && borrow <= 1 && r.uval() - borrow as int * pow_int(2, BITS as int) == self.uval() - other.uval() && (borrow == 0 ==> r.uval() == self.uval() - other.uval()) && (borrow == 1 ==> r.uval() - pow_int(
                2,
                BITS as int,
            ) == self.uval() - other.uval()) by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                width_pow2_split(BITS as int);
                sub_limb_ident(a, b, bin);
                self.sub_top_step(other, &r, &prev_r, full, bin, d2, borrow);
                sub_borrow_split(self.uval(), other.uval(), r.uval(), borrow, pow_int(2, BITS as int));
            };
            unsafe *borrow_out = borrow;
            return r;
        }

        assert r.valid() && r.uval() - borrow as int * pow_int(2, BITS as int) == self.uval() - other.uval() && (borrow == 0 ==> r.uval() == self.uval() - other.uval()) && (borrow == 1 ==> r.uval() - pow_int(
            2,
            BITS as int,
        ) == self.uval() - other.uval()) by {
            nlimbs_split(BITS);
            self.sub_finish_even(other, &r, full, borrow);
            sub_borrow_split(self.uval(), other.uval(), r.uval(), borrow, pow_int(2, BITS as int));
        };
        unsafe *borrow_out = borrow;
        return r;
    }

    fn sub_borrow(self: &IntBits<BITS>, other: &IntBits<BITS>, borrow_out: *mut u64) IntBits<BITS>
        requires self.valid() && other.valid() && borrow_out != null
        ensures |r| r.valid() && unsafe *borrow_out <= 1
        ensures |r| r.uval() - (unsafe *borrow_out) as int * pow_int(2, BITS as int) == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 0 ==> r.uval() == self.uval() - other.uval()
        ensures |r| unsafe *borrow_out == 1 ==> r.uval() - pow_int(2, BITS as int) == self.uval() - other.uval()
    {
        if BITS == 128 && use_i128() {
            return self.sub_borrow_128(other, borrow_out);
        }
        if BITS == 256 {
            return self.sub_borrow_256(other, borrow_out);
        }
        return self.sub_borrow_loop(other, borrow_out);
    }

    // Two's complement negation: `0 - self` (`!self + 1`), one borrow chain. Shared, and the reason signed
    // subtraction needs no code of its own.
    fn negate(self: &IntBits<BITS>) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
        ensures |r| self.uval() == 0 ==> r.uval() == 0
        ensures |r| self.uval() > 0 ==> r.uval() == pow_int(2, BITS as int) - self.uval()
    {
        self.uval_bounds();
        let mut b: u64 = 0;
        let r = IntBits::<BITS>::zero().sub_borrow(self, &mut b);
        r.uval_bounds();
        return r;
    }

    lemma mul_wrap_tail_alg(
        r_u: int,
        p0: int,
        hi_q: int,
        carry: int,
        self_i: int,
        a: int,
        other_m: int,
        other_hi: int,
        other_u: int,
        i: int,
        m: int,
        n: int,
    )
        requires 0 <= i && 0 <= m && i + m == n && 0 <= other_hi && 0 <= carry && 0 <= a
        requires p0 + hi_q * base64(n) == self_i * other_u
        requires other_u == other_m + other_hi * base64(m)
        requires r_u + carry * base64(n) == p0 + a * (other_m * base64(i))
        ensures r_u + (hi_q + carry + a * other_hi) * base64(n) == (self_i + a * base64(i)) * other_u
    {
        let bi = base64(i);
        let bm = base64(m);
        let bn = base64(n);
        base64_add(i, m);
        assert bn == bi * bm && bi * bm == bm * bi by {};
        assert (other_m + other_hi * bm) * bi == other_m * bi + other_hi * bm * bi by {};
        mul_assoc(other_hi, bm, bi);
        mul_eq_r(bm * bi, bn, other_hi);
        mul_eq_r(other_u, other_m + other_hi * bm, bi);
        assert other_u * bi == other_m * bi + other_hi * bn by {};
        mul_eq_r(other_u * bi, other_m * bi + other_hi * bn, a);
        assert a * (other_m * bi + other_hi * bn) == a * (other_m * bi) + a * (other_hi * bn) by {};
        mul_assoc(a, other_hi, bn);
        mul_assoc(a, bi, other_u);
        mul_assoc(a, other_u, bi);
        assert bi * other_u == other_u * bi by {};
        mul_eq_r(bi * other_u, other_u * bi, a);
        assert (self_i + a * bi) * other_u == self_i * other_u + a * bi * other_u by {};
        assert (hi_q + carry + a * other_hi) * bn == hi_q * bn + carry * bn + a * other_hi * bn by {};
    }

    lemma mul_wrap_128_ok(self: &IntBits<BITS>, other: &IntBits<BITS>, r: &IntBits<BITS>, hl: u64, hh: u64)
        requires BITS == 128 && self.valid() && other.valid() && r.valid()
        requires r.limbs[0] as int + r.limbs[1] as int * b64() + hl as int * b128() + hh as int * b192() == (self.limbs[0] as int + self.limbs[1] as int * b64()) * (other.limbs[0] as int + other.limbs[1] as int * b64())
        ensures r.uval() == self.uval() * other.uval() % pow_int(2, 128)
        ensures (hl != 0 || hh != 0) == self.uval() * other.uval() >= pow_int(2, 128)
    {
        r.limbs_val_2();
        self.limbs_val_2();
        other.limbs_val_2();
        r.uval_bounds();
        base64_small4();
        width_pow2_split(128);
        assert pow_int(2, 0) == 1 && base64(2) == pow_int(2, 128) && base64(3) == b64() * base64(2) by {};
        let sa = self.limbs[0] as int + self.limbs[1] as int * b64();
        let sb = other.limbs[0] as int + other.limbs[1] as int * b64();
        mul_eq_r(self.uval(), sa, sb);
        mul_eq_r(other.uval(), sb, self.uval());
        assert self.uval() * other.uval() == sa * sb by {};
        let q = hl as int + hh as int * b64();
        mul_assoc(hh as int, b64(), b128());
        mul_eq_r(b64() * b128(), b192(), hh as int);
        assert q * b128() == hl as int * b128() + hh as int * b192() by {};
        mul_eq_r(b128(), pow_int(2, 128), q);
        assert self.uval() * other.uval() == q * pow_int(2, 128) + r.uval() by {};
        div_mod_unique(self.uval() * other.uval(), pow_int(2, 128), q, r.uval());
        if q > 0 {
            mul_le_nn(1, q, pow_int(2, 128), pow_int(2, 128));
        }
    }

    lemma mul_wrap_1limb_ok(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        na: usize,
        nb: usize,
        r: &IntBits<BITS>,
        lo: u64,
        hi: u64,
    )
        requires BITS >= 128 && self.valid() && other.valid() && r.valid()
        requires na <= 1 && nb <= 1 && self.uval() == self.limbs_val(na) && other.uval() == other.limbs_val(nb)
        requires lo as int + hi as int * b64() == self.limbs[0] as int * other.limbs[0] as int
        requires r.limbs[0] == lo && r.limbs[1] == hi && forall k in 2..IntBits::<BITS>::nlimbs() { r.limbs[k] == 0 }
        ensures r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int) && self.uval() * other.uval() < pow_int(
            2,
            BITS as int,
        )
    {
        base64_small();
        let n = IntBits::<BITS>::nlimbs();
        assert self.limbs_val(0) == 0 && other.limbs_val(0) == 0 && n >= 2 by {};
        if na == 0 {
            self.uval_ge_limb(0);
        } else {
            self.limbs_val_step(0);
        }
        if nb == 0 {
            other.uval_ge_limb(0);
        } else {
            other.limbs_val_step(0);
        }
        assert self.uval() == self.limbs[0] as int && other.uval() == other.limbs[0] as int by {};
        r.limbs_val_tail_zero(2, n);
        r.limbs_val_step(1);
        r.limbs_val_step(0);
        mul_eq_r(base64(0), 1, lo as int);
        mul_eq_r(base64(1), b64(), hi as int);
        assert r.uval() == lo as int + hi as int * b64() && r.uval() == self.uval() * other.uval() by {};
        width_pow2_split(128);
        pow2_mono(128, BITS as int);
        pow2_pos(BITS as int);
        assert pow_int(2, 0) == 1 && base64(2) == pow_int(2, 128) && r.uval() < base64(2) by {};
        div_mod_unique(self.uval() * other.uval(), pow_int(2, BITS as int), 0, r.uval());
    }

    lemma mul_wrap_carry_slot_zero(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        hi_q: int,
        i: usize,
        nb: usize,
    )
        requires self.valid() && other.valid() && hi_q >= 0 && i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs() && i + nb < IntBits::<
            BITS
        >::nlimbs()
        requires other.uval() == other.limbs_val(nb)
        requires r.uval() + hi_q * base64(IntBits::<BITS>::nlimbs() as int) == self.limbs_val(i) * other.uval()
        ensures r.limbs[i + nb] == 0
    {
        let n = IntBits::<BITS>::nlimbs();
        self.limbs_val_bounds(i);
        other.limbs_val_bounds(nb);
        base64_pos(i as int);
        base64_pos(nb as int);
        base64_add(i as int, nb as int);
        mul_le_nn(self.limbs_val(i), base64(i as int) - 1, other.uval(), base64(nb as int) - 1);
        let d = n - (i + nb);
        base64_add((i + nb) as int, d as int);
        base64_pos((i + nb) as int);
        base64_pos(d as int);
        mul_le_nn(base64((i + nb) as int), base64((i + nb) as int), 1, base64(d as int));
        r.uval_ge_limb(i + nb);
        r.limbs_val_bounds(n);
        if hi_q > 0 {
            mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
        }
        if r.limbs[i + nb] != 0 {
            mul_le_nn(1, r.limbs[i + nb] as int, base64((i + nb) as int), base64((i + nb) as int));
        }
    }

    lemma mul_wrap_row_tail(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &IntBits<BITS>,
        p0: int,
        prev_hi_q: int,
        carry: u64,
        i: usize,
        m: usize,
        na: usize,
        nb: usize,
        small: bool,
        over_in: bool,
    )
        requires self.valid() && other.valid() && prev_hi_q >= 0 && i < na && na <= IntBits::<BITS>::nlimbs() && nb <= IntBits::<
            BITS
        >::nlimbs()
        requires m <= nb && i + m == IntBits::<BITS>::nlimbs() && self.limbs[i] != 0
        requires other.uval() == other.limbs_val(nb)
        requires p0 + prev_hi_q * base64(IntBits::<BITS>::nlimbs() as int) == self.limbs_val(i) * other.uval()
        requires r.uval() + carry as int * base64((i + m) as int) == p0 + self.limbs[i] as int * (other.limbs_val(m) * base64(
            i as int,
        ))
        requires over_in ==> self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
        requires prev_hi_q > 0 ==> over_in
        requires small ==> other.uval() > other.limbs_val(IntBits::<BITS>::nlimbs() - i) ==> over_in
        requires !small ==> na + nb - 2 >= IntBits::<BITS>::nlimbs() ==> over_in
        ensures prev_hi_q + carry as int + self.limbs[i] as int * other.limbs_val_hi(m) >= 0
        ensures r.uval() + (prev_hi_q + carry as int + self.limbs[i] as int * other.limbs_val_hi(m)) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.limbs_val(i + 1) * other.uval()
        ensures over_in || carry != 0 ==> self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
        ensures prev_hi_q + carry as int + self.limbs[i] as int * other.limbs_val_hi(m) > 0 ==> over_in || carry != 0
    {
        let n = IntBits::<BITS>::nlimbs();
        let a = self.limbs[i];
        let o_hi = other.limbs_val_hi(m);
        let hi_q = prev_hi_q + carry as int + a as int * o_hi;
        other.limbs_val_split(m);
        other.limbs_val_hi_nonneg(m);
        self.limbs_val_step(i);
        mul_le_nn(0, a as int, 0, o_hi);
        assert (i + m) as int == n as int && base64((i + m) as int) == base64(n as int) by {};
        mul_eq_r(base64((i + m) as int), base64(n as int), carry as int);
        IntBits::<BITS>::mul_wrap_tail_alg(
            r.uval(),
            p0,
            prev_hi_q,
            carry as int,
            self.limbs_val(i),
            a as int,
            other.limbs_val(m),
            o_hi,
            other.uval(),
            i as int,
            m as int,
            n as int,
        );
        mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i) + a as int * base64(i as int), other.uval());
        if carry != 0 {
            r.limbs_val_bounds(n);
            self.limbs_val_bounds(i + 1);
            self.limbs_val_split(i + 1);
            self.limbs_val_hi_nonneg(i + 1);
            base64_pos((i + 1) as int);
            mul_le_nn(0, self.limbs_val_hi(i + 1), 0, base64((i + 1) as int));
            other.uval_bounds();
            mul_le_nn(self.limbs_val(i + 1), self.uval(), other.uval(), other.uval());
            base64_pos(n as int);
            mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
        }
        if o_hi > 0 {
            base64_pos(m as int);
            mul_le_nn(1, o_hi, base64(m as int), base64(m as int));
            if small {
                assert m == n - i && other.uval() > other.limbs_val(n - i) by {};
            } else {
                assert m < nb && na + nb - 2 >= n by {};
            }
        }
    }

    lemma mul_prod_ge_base(self: &IntBits<BITS>, other: &IntBits<BITS>, i: usize, j: usize)
        requires self.valid() && other.valid() && i < IntBits::<BITS>::nlimbs() && j < IntBits::<BITS>::nlimbs()
        requires i + j >= IntBits::<BITS>::nlimbs() && self.limbs[i] != 0 && other.limbs[j] != 0
        ensures self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        self.uval_ge_limb(i);
        other.uval_ge_limb(j);
        base64_pos(i as int);
        base64_pos(j as int);
        base64_add(i as int, j as int);
        mul_le_nn(1, self.limbs[i] as int, base64(i as int), base64(i as int));
        mul_le_nn(1, other.limbs[j] as int, base64(j as int), base64(j as int));
        mul_le_nn(base64(i as int), self.uval(), base64(j as int), other.uval());
        let d = i + j - n;
        base64_add(n as int, d as int);
        base64_pos(n as int);
        base64_pos(d as int);
        mul_le_nn(base64(n as int), base64(n as int), 1, base64(d as int));
    }

    lemma mul_wrap_row_mid(
        r_u: int,
        p0: int,
        hi_q: int,
        self_i: int,
        self_i1: int,
        a: int,
        other_m: int,
        other_u: int,
        i: int,
        n: int,
    )
        requires 0 <= i && self_i1 == self_i + a * base64(i) && other_m == other_u
        requires p0 + hi_q * base64(n) == self_i * other_u
        requires r_u == p0 + a * (other_m * base64(i))
        ensures r_u + hi_q * base64(n) == self_i1 * other_u
    {
        mul_eq_r(other_m, other_u, base64(i));
        mul_eq_r(other_m * base64(i), other_u * base64(i), a);
        mul_assoc(a, base64(i), other_u);
        mul_assoc(a, other_u, base64(i));
        assert other_u * base64(i) == base64(i) * other_u by {};
        mul_eq_r(other_u * base64(i), base64(i) * other_u, a);
        assert (self_i + a * base64(i)) * other_u == self_i * other_u + a * base64(i) * other_u by {};
        mul_eq_r(self_i1, self_i + a * base64(i), other_u);
    }

    lemma limbs_at_unchanged(self: &IntBits<BITS>, prev: &IntBits<BITS>, idx: usize, k: usize)
        requires k < IntBits::<BITS>::nlimbs() && k != idx
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == idx || self.limbs[j] == prev.limbs[j] }
        ensures self.limbs[k] == prev.limbs[k]
    {}

    @always_inline
    fn mul_wrap_row(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &mut IntBits<BITS>,
        a: u64,
        i: usize,
        m: usize,
        nb: usize,
    ) u64
        requires self.valid() && other.valid() && i < IntBits::<BITS>::nlimbs() && m <= nb && nb <= IntBits::<BITS>::nlimbs() && i + m <= IntBits::<
            BITS
        >::nlimbs()
        requires i + m < IntBits::<BITS>::nlimbs() ==> r.limbs[i + m] == 0
        ensures |carry| i + m < IntBits::<BITS>::nlimbs() ==> r.limbs[i + m] == 0
        ensures |carry| r.uval() + carry as int * base64((i + m) as int) == old(r.uval()) + a as int * (other.limbs_val(
            m,
        ) * base64(i as int))
    {
        ghost let p0 = r.uval();
        let n = IntBits::<BITS>::nlimbs();
        let mut carry: u64 = 0;
        for j in 0..m
            invariant 0 <= j && j <= m && m <= nb && i + m <= n && n == IntBits::<BITS>::nlimbs()
            invariant i + m < n ==> r.limbs[i + m] == 0
            invariant r.uval() + carry as int * base64((i + j) as int) == p0 + a as int * (other.limbs_val(j) * base64(
                i as int,
            ))
        {
            let ij = i + j;
            let mut hi: u64 = 0;
            let b = unsafe other.limbs[j];
            let lo = mul_wide(a, b, &mut hi);
            let cur = unsafe r.limbs[ij];
            let s1 = cur.wrapping_add(lo);
            ghost let h0 = hi;
            ghost let c_in = carry;
            IntBits::<BITS>::mul_acc_limb(a, b, cur, c_in, lo, h0, s1, s1.wrapping_add(c_in));
            hi = hi + (s1 < cur) as u64;
            let s2 = s1.wrapping_add(carry);
            hi = hi + (s2 < s1) as u64;
            ghost let prev_r = *r;
            carry = hi;
            r.set_limb_raw(ij, s2);
            if i + m < n {
                r.limbs_at_unchanged(&prev_r, ij, i + m);
            }

            assert r.uval() + carry as int * base64((i + j + 1) as int) == p0 + a as int * (other.limbs_val(j + 1) * base64(
                i as int,
            )) by {
                r.limbs_val_update(&prev_r, ij);
                other.limbs_val_step(j);
                assert ij as int == i as int + j as int && (i + j + 1) as int == i as int + j as int + 1 by {};
                IntBits::<BITS>::mul_row_step_int(
                    prev_r.uval(),
                    cur as int,
                    s2 as int,
                    c_in as int,
                    carry as int,
                    p0,
                    a as int,
                    other.limbs_val(j),
                    b as int,
                    i as int,
                    j as int,
                );
                mul_eq_r(other.limbs_val(j + 1), other.limbs_val(j) + b as int * base64(j as int), base64(i as int));
                mul_eq_r(
                    other.limbs_val(j + 1) * base64(i as int),
                    (other.limbs_val(j) + b as int * base64(j as int)) * base64(i as int),
                    a as int,
                );
            };
        }
        return carry;
    }

    @always_inline
    fn mul_wrap_loop_small(self: &IntBits<BITS>, other: &IntBits<BITS>, out_over: &mut bool) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.uval() == self.uval() * other.uval() % base64(IntBits::<BITS>::nlimbs() as int)
        ensures |r| r.uval() + self.uval() * other.uval() / base64(IntBits::<BITS>::nlimbs() as int) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.uval() * other.uval()
        ensures |r| *out_over == self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        let mut over = false;
        ghost let mut hi_q: int = 0;
        for i in 0..n
            invariant 0 <= i && i <= n && n == IntBits::<BITS>::nlimbs()
            invariant hi_q >= 0
            invariant r.uval() + hi_q * base64(n as int) == self.limbs_val(i) * other.uval()
            invariant over ==> self.uval() * other.uval() >= base64(n as int)
            invariant hi_q > 0 ==> over
        {
            let a = unsafe self.limbs[i];
            if a == 0 {
                assert self.limbs_val(i + 1) == self.limbs_val(i) by {
                    self.limbs_val_step(i);
                };
                continue;
            }
            for j in n - i..n
                invariant n - i <= j && j <= n
                invariant over ==> self.uval() * other.uval() >= base64(n as int)
                invariant hi_q > 0 ==> over
                invariant other.limbs_val(j) > other.limbs_val(n - i) ==> over
            {
                if unsafe other.limbs[j] != 0 {
                    over = true;
                    self.mul_prod_ge_base(other, i, j);
                }
                assert other.limbs_val(j + 1) > other.limbs_val(n - i) ==> over by {
                    other.limbs_val_step(j);
                };
            }
            let m = n - i;
            ghost let p0 = r.uval();
            let carry = self.mul_wrap_row(other, &mut r, a, i, m, n);
            ghost let over_before = over;
            if carry != 0 {
                over = true;
            }
            self.mul_wrap_row_tail(other, &r, p0, hi_q, carry, i, m, n, n, true, over_before);
            ghost hi_q = hi_q + carry as int + a as int * other.limbs_val_hi(m);
        }

        assert r.uval() == self.uval() * other.uval() % base64(n as int) && r.uval() + self.uval() * other.uval() / base64(
            n as int,
        ) * base64(n as int) == self.uval() * other.uval() && over == self.uval() * other.uval() >= base64(n as int) by {
            self.uval_bounds();
            other.uval_bounds();
            mul_le_nn(0, self.uval(), 0, other.uval());
            r.limbs_val_bounds(n);
            base64_pos(n as int);
            div_mod_unique(self.uval() * other.uval(), base64(n as int), hi_q, r.uval());
            if hi_q > 0 {
                mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
            }
        };
        *out_over = over;
        return r;
    }

    @always_inline
    fn mul_wrap_loop_wide(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        na: usize,
        nb: usize,
        over_in: bool,
        out_over: &mut bool,
    ) IntBits<BITS>
        requires self.valid() && other.valid()
        requires 1 <= na && na <= IntBits::<BITS>::nlimbs() && 1 <= nb && nb <= IntBits::<BITS>::nlimbs()
        requires self.uval() == self.limbs_val(na) && other.uval() == other.limbs_val(nb)
        requires na + nb - 2 >= IntBits::<BITS>::nlimbs() ==> over_in
        requires over_in ==> self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
        ensures |r| r.uval() == self.uval() * other.uval() % base64(IntBits::<BITS>::nlimbs() as int)
        ensures |r| r.uval() + self.uval() * other.uval() / base64(IntBits::<BITS>::nlimbs() as int) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.uval() * other.uval()
        ensures |r| *out_over == self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        let mut over = over_in;
        ghost let mut hi_q: int = 0;
        for i in 0..na
            invariant 0 <= i && i <= na && na <= n && nb <= n && n == IntBits::<BITS>::nlimbs()
            invariant self.uval() == self.limbs_val(na) && other.uval() == other.limbs_val(nb)
            invariant hi_q >= 0
            invariant r.uval() + hi_q * base64(n as int) == self.limbs_val(i) * other.uval()
            invariant over ==> self.uval() * other.uval() >= base64(n as int)
            invariant hi_q > 0 ==> over
            invariant na + nb - 2 >= n ==> over
        {
            let a = unsafe self.limbs[i];
            if a == 0 {
                assert self.limbs_val(i + 1) == self.limbs_val(i) by {
                    self.limbs_val_step(i);
                };
                continue;
            }
            // Row i: the limbs of b that land below the top, then the carry into the limb past them,
            // which no earlier row has written.
            let m = if nb < n - i {
                nb
            } else {
                n - i
            };
            ghost let p0 = r.uval();
            if i + m < n {
                self.mul_wrap_carry_slot_zero(other, &r, hi_q, i, nb);
            }
            let carry = self.mul_wrap_row(other, &mut r, a, i, m, nb);
            if i + m < n {
                ghost let prev_r = r;
                set_arr(&mut r.limbs, i + m, carry);
                assert r.uval() + hi_q * base64(n as int) == self.limbs_val(i + 1) * other.uval() by {
                    r.limbs_val_update(&prev_r, i + m);
                    self.limbs_val_step(i);
                    IntBits::<BITS>::mul_wrap_row_mid(
                        r.uval(),
                        p0,
                        hi_q,
                        self.limbs_val(i),
                        self.limbs_val(i + 1),
                        a as int,
                        other.limbs_val(m),
                        other.uval(),
                        i as int,
                        n as int,
                    );
                };
            } else {
                ghost let over_before = over;
                if carry != 0 {
                    over = true;
                }
                self.mul_wrap_row_tail(other, &r, p0, hi_q, carry, i, m, na, nb, false, over_before);
                ghost hi_q = hi_q + carry as int + a as int * other.limbs_val_hi(m);
            }
        }

        assert r.uval() == self.uval() * other.uval() % base64(n as int) && r.uval() + self.uval() * other.uval() / base64(
            n as int,
        ) * base64(n as int) == self.uval() * other.uval() && over == self.uval() * other.uval() >= base64(n as int) by {
            self.uval_bounds();
            other.uval_bounds();
            mul_le_nn(0, self.uval(), 0, other.uval());
            mul_eq_r(self.limbs_val(na), self.uval(), other.uval());
            r.limbs_val_bounds(n);
            base64_pos(n as int);
            div_mod_unique(self.uval() * other.uval(), base64(n as int), hi_q, r.uval());
            if hi_q > 0 {
                mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
            }
        };
        *out_over = over;
        return r;
    }

    @always_inline
    fn mul_wrap_1limb(self: &IntBits<BITS>, other: &IntBits<BITS>, na1: usize, nb1: usize, overflow: &mut bool) IntBits<
        BITS
    >
        requires self.valid() && other.valid() && BITS >= 128 && na1 <= 1 && nb1 <= 1
        requires forall k in na1..IntBits::<BITS>::nlimbs() { self.limbs[k] == 0 }
        requires forall k in nb1..IntBits::<BITS>::nlimbs() { other.limbs[k] == 0 }
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures |r| *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut r = IntBits::<BITS>::zero();
        self.limbs_val_tail_zero(na1, n);
        other.limbs_val_tail_zero(nb1, n);
        let a0 = self.get(0);
        let b0 = other.get(0);
        assert a0 == self.limbs[0] && b0 == other.limbs[0] by {};
        let mut hi: u64 = 0;
        let lo = mul_wide(a0, b0, &mut hi);
        let hi_v = hi;
        r.set_limbs_2(lo, hi_v);
        *overflow = false;
        assert forall k in 2..IntBits::<BITS>::nlimbs() { r.limbs[k] == 0 } by {};
        assert lo as int + hi_v as int * b64() == self.limbs[0] as int * other.limbs[0] as int by {
            mul_eq_r(a0 as int, self.limbs[0] as int, b0 as int);
            mul_eq_r(b0 as int, other.limbs[0] as int, self.limbs[0] as int);
        };
        self.mul_wrap_1limb_ok(other, na1, nb1, &r, lo, hi_v);
        return r;
    }

    @inline
    fn mul_wrap_128(self: &IntBits<BITS>, other: &IntBits<BITS>, overflow: &mut bool) IntBits<BITS>
        requires BITS == 128 && self.valid() && other.valid()
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures |r| *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        let mut lo: u64 = 0;
        let mut hi: u64 = 0;
        let mut hl: u64 = 0;
        let mut hh: u64 = 0;
        let a0 = self.get(0);
        let a1 = self.get(1);
        let b0 = other.get(0);
        let b1 = other.get(1);
        assert a0 == self.limbs[0] && a1 == unsafe self.limbs[1] && b0 == other.limbs[0] && b1 == unsafe other.limbs[1] by {};
        unsafe sc_i128_mul(a0, a1, b0, b1, &mut lo, &mut hi, &mut hl, &mut hh);
        let lo_v = lo;
        let hi_v = hi;
        let hl_v = hl;
        let hh_v = hh;
        let mut r = IntBits::<BITS>::zero();
        r.set_limbs_2(lo_v, hi_v);
        // A nonzero high half is exactly what wrapping lost.
        *overflow = hl_v != 0 || hh_v != 0;
        mul_eq_r((unsafe r.limbs[1]) as int, hi_v as int, b64());
        mul_eq_r(a1 as int, (unsafe self.limbs[1]) as int, b64());
        mul_eq_r(b1 as int, (unsafe other.limbs[1]) as int, b64());
        mul_eq_r(
            a0 as int + a1 as int * b64(),
            self.limbs[0] as int + (unsafe self.limbs[1]) as int * b64(),
            b0 as int + b1 as int * b64(),
        );
        mul_eq_r(
            b0 as int + b1 as int * b64(),
            other.limbs[0] as int + (unsafe other.limbs[1]) as int * b64(),
            self.limbs[0] as int + (unsafe self.limbs[1]) as int * b64(),
        );
        self.mul_wrap_128_ok(other, &r, hl_v, hh_v);
        return r;
    }

    @inline
    fn mul_wrap_general(self: &IntBits<BITS>, other: &IntBits<BITS>, overflow: &mut bool) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures |r| *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        if n <= 4 {
            let mut over = false;
            let mut r = self.mul_wrap_loop_small(other, &mut over);
            self.mul_wrap_finish(other, &mut r, over, overflow);
            return r;
        }
        let na = self.len();
        let nb = other.len();
        if na == 0 || nb == 0 {
            let r = IntBits::<BITS>::zero();
            *overflow = false;

            assert r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int) && self.uval() * other.uval() < pow_int(
                2,
                BITS as int,
            ) by {
                self.limbs_val_tail_zero(na, n);
                other.limbs_val_tail_zero(nb, n);
                pow2_pos(BITS as int);
                div_mod_unique(0, pow_int(2, BITS as int), 0, 0);
            };
            return r;
        }
        let mut over = na + nb - 2 >= n;
        if over {
            self.mul_prod_ge_base(other, na - 1, nb - 1);
        }
        self.limbs_val_tail_zero(na, n);
        other.limbs_val_tail_zero(nb, n);
        let mut r = self.mul_wrap_loop_wide(other, na, nb, over, &mut over);
        self.mul_wrap_finish(other, &mut r, over, overflow);
        return r;
    }

    // The low `BITS` of the full product: what wrapping multiplication means, for either signedness.
    fn mul_wrap(self: &IntBits<BITS>, other: &IntBits<BITS>, overflow: &mut bool) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures |r| *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        if BITS == 128 && use_i128() {
            return self.mul_wrap_128(other, overflow);
        }
        // One limb each, two full limbs of room: one wide multiplication, which cannot overflow.
        if BITS >= 128 {
            let na1 = self.len();
            let nb1 = other.len();
            if na1 <= 1 && nb1 <= 1 {
                return self.mul_wrap_1limb(other, na1, nb1, overflow);
            }
        }
        return self.mul_wrap_general(other, overflow);
    }

    @always_inline
    fn mul_wrap_finish(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        r: &mut IntBits<BITS>,
        over_in: bool,
        overflow: &mut bool,
    )
        requires self.valid() && other.valid()
        requires r.uval() == self.uval() * other.uval() % base64(IntBits::<BITS>::nlimbs() as int)
        requires r.uval() + self.uval() * other.uval() / base64(IntBits::<BITS>::nlimbs() as int) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.uval() * other.uval()
        requires over_in == self.uval() * other.uval() >= base64(IntBits::<BITS>::nlimbs() as int)
        ensures r.valid() && r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
        ensures *overflow == self.uval() * other.uval() >= pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut over = over_in;
        ghost let hi_q = self.uval() * other.uval() / base64(n as int);
        assert hi_q >= 0 && over == hi_q > 0 by {
            self.uval_bounds();
            other.uval_bounds();
            mul_le_nn(0, self.uval(), 0, other.uval());
            base64_pos(n as int);
            r.limbs_val_bounds(n);
            if hi_q < 0 {
                mul_le_nn(1, -hi_q, base64(n as int), base64(n as int));
            }
            if hi_q > 0 {
                mul_le_nn(1, hi_q, base64(n as int), base64(n as int));
            }
        };
        // A partial top limb holds bits above the width inside it; `set` clears them.
        ghost let r_raw = *r;
        let top = unsafe r.limbs[n - 1];
        let mask = IntBits::<BITS>::top_mask();
        if (top & ~mask) != 0 {
            over = true;
        }
        r.set(n - 1, top);
        r.valid_after_mask_top(top);
        self.uval_bounds();
        other.uval_bounds();
        mul_le_nn(0, self.uval(), 0, other.uval());
        IntBits::<BITS>::mask_top_overflow(&r_raw, r, hi_q, self.uval() * other.uval());
        *overflow = over;
    }

    lemma mul_add_limb(a: u64, m: u64, carry: u64, lo: u64, hi: u64, s: u64)
        requires lo as int + hi as int * b64() == a as int * m as int && hi <= 0xFFFFFFFFFFFFFFFE && s == lo.wrapping_add(
            carry,
        )
        ensures hi as int + (s < lo) as int < b64()
        ensures s as int + (hi as int + (s < lo) as int) * b64() == a as int * m as int + carry as int
    {
        wadd_carry_eq(lo, carry, s);
        let c1 = (s < lo) as int;
        assert (hi as int + c1) * b64() == hi as int * b64() + c1 * b64() by {};
    }

    lemma mul_acc_limb(a: u64, b: u64, cur: u64, carry: u64, l: u64, h0: u64, s1: u64, s2: u64)
        requires l as int + h0 as int * b64() == a as int * b as int && h0 <= 0xFFFFFFFFFFFFFFFE && s1 == cur.wrapping_add(
            l,
        ) && s2 == s1.wrapping_add(carry)
        ensures h0 as int + (s1 < cur) as int < b64()
        ensures h0 as int + (s1 < cur) as int + (s2 < s1) as int < b64()
        ensures s2 as int + (h0 as int + (s1 < cur) as int + (s2 < s1) as int) * b64() == a as int * b as int + cur as int + carry as int
    {
        wadd_carry_eq(cur, l, s1);
        wadd_carry_eq(s1, carry, s2);
        let c1 = (s1 < cur) as int;
        let c2 = (s2 < s1) as int;
        let h2 = h0 as int + c1 + c2;
        assert h2 * b64() == h0 as int * b64() + c1 * b64() + c2 * b64() by {};
        assert s2 as int + h2 * b64() == a as int * b as int + cur as int + carry as int by {};
        assert a as int <= b64() - 1 && b as int <= b64() - 1 by {};
        mul_le_nn(a as int, b64() - 1, b as int, b64() - 1);
        assert (b64() - 1) * (b64() - 1) + 2 * (b64() - 1) == b64() * b64() - 1 by {};
        if h2 >= b64() {
            mul_le_nn(b64(), h2, b64(), b64());
        }
    }

    lemma mask_hi_nonzero_iff(v: u64, k: u64)
        requires 1 <= k && k < 64
        ensures (v & ~((1u64 << k) - 1)) != 0 == (v >> k != 0)
    {
        let m = (1u64 << k) - 1;
        let lo = v & m;
        let hi = v & ~m;
        mask_pow2_mod(v, k);
        shl1_eq_pow2(k);
        assert (lo | hi) == v && (lo & hi) == 0 && lo as int + hi as int == v as int by {};
        assert hi as int == (v >> k) as int * pow_int(2, k as int) by {};
        pow2_pos(k as int);
        if v >> k == 0u64 {
            assert hi as int == 0 && hi == 0u64 by {};
        } else {
            mul_le_nn(1, (v >> k) as int, 1, pow_int(2, k as int));
            assert hi as int >= 1 && hi != 0u64 by {};
        }
    }

    lemma mask_top_odd_alg(r_lo: int, top_r: int, top_q: int, carry: int, ti: int, k: int, exact: int)
        requires 0 <= ti && 1 <= k && k < 64 && 0 <= top_r && top_r < pow_int(2, k) && 0 <= r_lo && r_lo < base64(ti) && top_q >= 0 && carry >= 0
        requires r_lo + (top_r + top_q * pow_int(2, k)) * base64(ti) + carry * base64(ti + 1) == exact
        ensures r_lo + top_r * base64(ti) == exact % (base64(ti) * pow_int(2, k))
        ensures (carry > 0 || top_q > 0) == exact >= base64(ti) * pow_int(2, k)
    {
        let bi = base64(ti);
        let pk = pow_int(2, k);
        let pr = pow_int(2, 64 - k);
        let pb = bi * pk;
        base64_pos(ti);
        pow2_pos(k);
        pow2_pos(64 - k);
        pow2_64();
        pow2_add(k, 64 - k);
        assert base64(ti + 1) == b64() * bi && pk * pr == b64() by {};
        mul_eq_r(b64(), pk * pr, bi);
        mul_assoc(bi, pk, pr);
        assert b64() * bi == pb * pr && base64(ti + 1) == pb * pr by {};
        mul_eq_r(base64(ti + 1), pb * pr, carry);
        mul_assoc(carry, pb, pr);
        assert carry * (pb * pr) == carry * pr * pb by {
            mul_assoc(carry, pr, pb);
            assert pb * pr == pr * pb by {};
            mul_eq_r(pb * pr, pr * pb, carry);
        };
        assert (top_r + top_q * pk) * bi == top_r * bi + top_q * pk * bi by {};
        mul_assoc(top_q, pk, bi);
        assert pk * bi == pb by {};
        mul_eq_r(pk * bi, pb, top_q);
        let q = top_q + carry * pr;
        let rem = r_lo + top_r * bi;
        assert q * pb == top_q * pb + carry * pr * pb && exact == q * pb + rem by {};
        mul_le_nn(0, top_r, 0, bi);
        mul_le_nn(top_r, pk - 1, bi, bi);
        assert (pk - 1) * bi == pk * bi - bi && 0 <= rem && rem < pb by {};
        mul_le_nn(0, carry, 0, pr);
        mul_le_nn(0, q, 0, pb);
        mul_le_nn(1, pb, 1, 1);
        assert pb >= 1 && exact >= 0 by {
            mul_le_nn(1, bi, 1, pk);
        };
        div_mod_unique(exact, pb, q, rem);
        if carry > 0 || top_q > 0 {
            assert q >= 1 by {
                if carry > 0 {
                    mul_le_nn(1, carry, 1, pr);
                }
            };
            mul_le_nn(1, q, pb, pb);
        }
    }

    lemma top_mask_full(x: u64)
        requires BITS >= 1 && BITS % 64 == 0
        ensures (x & IntBits::<BITS>::top_mask()) == x && (x & ~IntBits::<BITS>::top_mask()) == 0u64
    {
        assert IntBits::<BITS>::top_mask() == 0xFFFFFFFFFFFFFFFFu64 && ~IntBits::<BITS>::top_mask() == 0u64 by {};
    }

    lemma top_mask_split(top_raw: u64, top_m: u64)
        requires BITS >= 1 && BITS % 64 != 0 && top_m == (top_raw & IntBits::<BITS>::top_mask())
        ensures top_raw as int == top_m as int + (top_raw >> (BITS % 64) as u64) as int * pow_int(2, (BITS % 64) as int)
        ensures top_m as int < pow_int(2, (BITS % 64) as int)
        ensures (top_raw & ~IntBits::<BITS>::top_mask()) != 0 == (top_raw >> (BITS % 64) as u64 != 0)
    {
        let m = BITS % 64;
        let k = m as u64;
        assert 1 <= m && m < 64 && 1u64 <= k && k < 64u64 && k as int == m as int && IntBits::<BITS>::top_mask() == (1u64 << k) - 1 by {};
        assert (top_raw & IntBits::<BITS>::top_mask()) == (top_raw & (1u64 << k) - 1) && (top_raw & ~IntBits::<BITS>::top_mask()) == (top_raw & ~((1u64 << k) - 1)) by {};
        mask_pow2_mod(top_raw, k);
        IntBits::<BITS>::mask_hi_nonzero_iff(top_raw, k);
    }

    lemma mask_top_eq_if_lt(x: u64)
        requires BITS >= 1 && BITS % 64 != 0 && x as int < pow_int(2, (BITS % 64) as int)
        ensures (x & IntBits::<BITS>::top_mask()) == x
    {
        let m = BITS % 64;
        let k = m as u64;

        assert 1 <= m && m < 64 && 1u64 <= k && k < 64u64 && k as int == m as int && IntBits::<BITS>::top_mask() == (1u64 << k) - 1 && (x & IntBits::<
            BITS
        >::top_mask()) == (x & (1u64 << k) - 1) by {};
        IntBits::<BITS>::mask_lt_pow2_eq(x, k);
    }

    lemma mask_top_overflow(r_raw: &IntBits<BITS>, r: &IntBits<BITS>, carry: int, exact: int)
        requires BITS >= 1 && BITS <= isize::MAX as usize && exact >= 0 && carry >= 0
        requires r_raw.uval() + carry * base64(IntBits::<BITS>::nlimbs() as int) == exact
        requires r.valid() && forall j in 0..IntBits::<BITS>::nlimbs() {
            j + 1 == IntBits::<BITS>::nlimbs() || r.limbs[j] == r_raw.limbs[j]
        }
        requires r.limbs[IntBits::<BITS>::nlimbs() - 1] == (r_raw.limbs[IntBits::<BITS>::nlimbs() - 1] & IntBits::<BITS>::top_mask())
        ensures r.uval() == exact % pow_int(2, BITS as int)
        ensures (carry > 0 || (r_raw.limbs[IntBits::<BITS>::nlimbs() - 1] & ~IntBits::<BITS>::top_mask()) != 0) == exact >= pow_int(
            2,
            BITS as int,
        )
    {
        let n = IntBits::<BITS>::nlimbs();
        let ti = n - 1;
        let top_raw = r_raw.limbs[ti];
        width_pow2_split(BITS as int);
        pow2_pos(BITS as int);
        r.uval_bounds();
        if BITS % 64 == 0 {
            IntBits::<BITS>::top_mask_full(top_raw);
            assert pow_int(2, 0) == 1 && n == BITS / 64 && base64(n as int) == pow_int(2, BITS as int) by {};
            r.limbs_val_unchanged(r_raw, ti, ti);
            r.limbs_val_step(ti);
            r_raw.limbs_val_step(ti);
            assert r.uval() == r_raw.uval() && exact == carry * pow_int(2, BITS as int) + r.uval() by {};
            div_mod_unique(exact, pow_int(2, BITS as int), carry, r.uval());
            if carry > 0 {
                mul_le_nn(1, carry, pow_int(2, BITS as int), pow_int(2, BITS as int));
            }
        } else {
            let m = BITS % 64;
            let k = m as u64;
            IntBits::<BITS>::top_mask_split(top_raw, r.limbs[ti]);
            r.limbs_val_unchanged(r_raw, ti, ti);
            r.limbs_val_step(ti);
            r_raw.limbs_val_step(ti);
            r.limbs_val_bounds(ti);
            let top_r = r.limbs[ti] as int;
            let top_q = (top_raw >> k) as int;

            assert 1 <= m && m < 64 && (m + 63) / 64 == 1 && ti == BITS / 64 && ti as int + 1 == n as int && r_raw.uval() == r.limbs_val(
                ti,
            ) + top_raw as int * base64(ti as int) && base64(ti as int + 1) == base64(n as int) && base64(ti as int) * pow_int(
                2,
                m as int,
            ) == pow_int(2, BITS as int) by {};
            mul_eq_r(top_raw as int, top_r + top_q * pow_int(2, m as int), base64(ti as int));
            IntBits::<BITS>::mask_top_odd_alg(r.limbs_val(ti), top_r, top_q, carry, ti as int, m as int, exact);
        }
    }

    lemma valid_after_mask_top(self: &IntBits<BITS>, top: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize
        requires self.limbs[IntBits::<BITS>::nlimbs() - 1] == (top & IntBits::<BITS>::top_mask())
        ensures self.valid()
    {
        if BITS % 64 != 0 {
            let m = BITS % 64;
            let k = m as u64;

            assert 1 <= m && m < 64 && 1u64 <= k && k < 64u64 && (m + 63) / 64 == 1 && IntBits::<BITS>::nlimbs() - 1 == BITS / 64 && k as int == m as int && IntBits::<
                BITS
            >::top_mask() == (1u64 << k) - 1 && (top & IntBits::<BITS>::top_mask()) == (top & (1u64 << k) - 1) by {};
            mask_pow2_mod(top, k);
        }
    }

    lemma mul_limb_add_step_int(r_lo: int, s: int, c_in: int, c_out: int, s_lo: int, a: int, m: int, c0: int, i: int)
        requires 0 <= i && r_lo + c_in * base64(i) == s_lo * m + c0 && s + c_out * b64() == a * m + c_in
        ensures r_lo + s * base64(i) + c_out * base64(i + 1) == (s_lo + a * base64(i)) * m + c0
    {
        let bi = base64(i);
        assert base64(i + 1) == b64() * bi by {};
        mul_eq_r(s + c_out * b64(), a * m + c_in, bi);
        assert (s + c_out * b64()) * bi == s * bi + c_out * b64() * bi && (a * m + c_in) * bi == a * m * bi + c_in * bi by {};
        mul_assoc(c_out, b64(), bi);
        mul_eq_r(b64() * bi, base64(i + 1), c_out);
        mul_assoc(a, m, bi);
        mul_assoc(a, bi, m);
        assert m * bi == bi * m by {};
        mul_eq_r(m * bi, bi * m, a);
        assert (s_lo + a * bi) * m == s_lo * m + a * bi * m by {};
    }

    // self * m + c, and whether the true value exceeds the width: the step of parsing digits.
    fn mul_limb_add(self: &IntBits<BITS>, m: u64, c: u64, overflow: *mut bool) IntBits<BITS>
        requires self.valid() && overflow != null
        ensures |r| r.valid() && r.uval() == (self.uval() * m as int + c as int) % pow_int(2, BITS as int)
        ensures |r| unsafe *overflow == self.uval() * m as int + c as int >= pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let len = self.len();
        let mut r = IntBits::<BITS>::zero();
        let mut carry = c;
        assert r.limbs_val(0) == 0 && self.limbs_val(0) == 0 && base64(0) == 1 by {
            base64_small();
        };
        for i in 0..len
            invariant n == IntBits::<BITS>::nlimbs() && 0 <= i && i <= len && len <= n
            invariant r.uval() == r.limbs_val(i)
            invariant r.limbs_val(i) + carry as int * base64(i as int) == self.limbs_val(i) * m as int + c as int
        {
            let mut hi: u64 = 0;
            let a = unsafe self.limbs[i];
            let lo = mul_wide(a, m, &mut hi);
            let s = lo.wrapping_add(carry);
            // hi is at most 2^64 - 2, so the carry fits.
            ghost let c_in = carry;
            IntBits::<BITS>::mul_add_limb(a, m, c_in, lo, hi, s);
            carry = hi + (s < lo) as u64;
            ghost let prev_r = r;
            unsafe r.limbs[i] = s;

            assert r.uval() == r.limbs_val(i + 1) && r.limbs_val(i + 1) + carry as int * base64((i + 1) as int) == self.limbs_val(
                i + 1,
            ) * m as int + c as int by {
                prev_r.limbs_val_eq_uval_limb_zero(i);
                r.limbs_val_unchanged(&prev_r, i, i);
                r.limbs_val_update(&prev_r, i);
                r.limbs_val_step(i);
                self.limbs_val_step(i);
                assert (i + 1) as int == i as int + 1 by {};
                IntBits::<BITS>::mul_limb_add_step_int(
                    r.limbs_val(i),
                    s as int,
                    c_in as int,
                    carry as int,
                    self.limbs_val(i),
                    a as int,
                    m as int,
                    c as int,
                    i as int,
                );
                mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i) + a as int * base64(i as int), m as int);
            };
        }
        self.limbs_val_tail_zero(len, n);
        self.uval_bounds();
        mul_le_nn(0, self.uval(), 0, m as int);
        mul_eq_r(self.uval(), self.limbs_val(len), m as int);
        let mut over = false;
        ghost let hi_c: int = if len < n {
            0
        } else {
            carry as int
        };
        if len < n {
            ghost let prev_r = r;
            unsafe r.limbs[len] = carry;
            assert r.uval() == self.uval() * m as int + c as int by {
                prev_r.limbs_val_eq_uval_limb_zero(len);
                r.limbs_val_update(&prev_r, len);
            };
        } else {
            over = carry != 0;
        }
        ghost let r_raw = r;
        let top = unsafe r.limbs[n - 1];
        let mask = IntBits::<BITS>::top_mask();
        if (top & ~mask) != 0 {
            over = true;
        }
        r.set(n - 1, top);
        r.valid_after_mask_top(top);
        IntBits::<BITS>::mask_top_overflow(&r_raw, &r, hi_c, self.uval() * m as int + c as int);
        unsafe *overflow = over;
        return r;
    }

    lemma mul_row_step_int(
        p_val: int,
        cur: int,
        s2: int,
        c_in: int,
        c_out: int,
        p0: int,
        a: int,
        b_lo: int,
        b: int,
        i: int,
        j: int,
    )
        requires 0 <= i && 0 <= j
        requires p_val + c_in * base64(i + j) == p0 + a * (b_lo * base64(i))
        requires s2 + c_out * b64() == a * b + cur + c_in
        ensures p_val + (s2 - cur) * base64(i + j) + c_out * base64(i + j + 1) == p0 + a * ((b_lo + b * base64(j)) * base64(
            i,
        ))
    {
        let bi = base64(i);
        let bj = base64(j);
        let bij = base64(i + j);
        base64_add(i, j);
        assert bij == bi * bj && base64(i + j + 1) == b64() * bij by {};
        mul_eq_r(s2 - cur + c_out * b64(), a * b + c_in, bij);
        assert (s2 - cur + c_out * b64()) * bij == (s2 - cur) * bij + c_out * b64() * bij && (a * b + c_in) * bij == a * b * bij + c_in * bij by {};
        mul_assoc(c_out, b64(), bij);
        mul_eq_r(b64() * bij, base64(i + j + 1), c_out);
        mul_eq_r(bij, bi * bj, a * b);
        mul_assoc(a, b, bi * bj);
        assert b * (bi * bj) == b * bj * bi by {
            mul_assoc(b, bi, bj);
            mul_assoc(b, bj, bi);
            assert bi * bj == bj * bi by {};
            mul_eq_r(bi * bj, bj * bi, b);
        };
        mul_eq_r(b * (bi * bj), b * bj * bi, a);
        assert (b_lo + b * bj) * bi == b_lo * bi + b * bj * bi by {};
        assert a * (b_lo * bi + b * bj * bi) == a * (b_lo * bi) + a * (b * bj * bi) by {};
    }

    lemma mul_double_row_top_unchanged(prod_prev: &IntBits<{BITS * 2}>, prod: &IntBits<{BITS * 2}>, idx: usize)
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && BITS * 2 % 64 != 0
        requires idx != BITS * 2 / 64
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == idx || prod.limbs[k] == prod_prev.limbs[k] }
        ensures prod.limbs[BITS * 2 / 64] == prod_prev.limbs[BITS * 2 / 64]
    {
        let ti = BITS * 2 / 64;
        assert ti < IntBits::<{BITS * 2}>::nlimbs() && ti != idx by {};
    }

    lemma mul_double_row_finish_hi(
        prod_prev: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        exact: int,
        carry: u64,
        i: usize,
        nb: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs()
        requires prod_prev.valid() && 0 <= exact && exact < pow_int(2, (BITS * 2) as int)
        requires i + nb >= IntBits::<{BITS * 2}>::nlimbs()
        requires prod_prev.uval() + carry as int * base64((i + nb) as int) == exact
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == i + nb || prod.limbs[k] == prod_prev.limbs[k] }
        ensures prod.valid() && prod.uval() == exact
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        let d = i + nb - n2;
        assert (i + nb) as int == n2 as int + d as int by {};
        nlimbs_split(BITS * 2);
        assert BITS * 2 % 64 != 0 ==> n2 == BITS * 2 / 64 + 1 by {};
        prod_prev.uval_bounds();
        assert forall k in 0..n2 { prod.limbs[k] == prod_prev.limbs[k] } by {};
        limbs_val_all_eq::<{BITS * 2}>(prod, prod_prev, n2);
        if BITS * 2 % 64 != 0 {
            IntBits::<BITS>::mul_double_row_top_unchanged(prod_prev, prod, i + nb);
        }
        assert prod.valid() && prod.uval() == prod_prev.uval() by {};
        pow2_le_base64_nlimbs(BITS * 2, n2);
        base64_add(n2 as int, d as int);
        base64_pos(n2 as int);
        base64_pos(d as int);
        base64_pos((i + nb) as int);
        mul_le_nn(base64(n2 as int), base64(n2 as int), 1, base64(d as int));
        if carry != 0u64 {
            mul_le_nn(1, carry as int, base64((i + nb) as int), base64((i + nb) as int));
        }
        assert carry == 0u64 && prod.uval() == exact by {};
    }

    lemma mul_double_row_finish_in(
        prod_prev: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        exact: int,
        carry: u64,
        i: usize,
        nb: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs()
        requires prod_prev.valid() && 0 <= exact && exact < pow_int(2, (BITS * 2) as int)
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs()
        requires prod_prev.uval() + carry as int * base64((i + nb) as int) == exact
        requires prod_prev.limbs[i + nb] == 0
        requires prod.limbs[i + nb] == if i + nb + 1 == IntBits::<{BITS * 2}>::nlimbs() && BITS * 2 % 64 != 0 {
            carry & IntBits::<{BITS * 2}>::top_mask()
        } else {
            carry
        }
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == i + nb || prod.limbs[k] == prod_prev.limbs[k] }
        ensures prod.valid() && prod.uval() == exact
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        nlimbs_split(BITS * 2);
        assert BITS * 2 % 64 != 0 ==> n2 == BITS * 2 / 64 + 1 by {};
        prod_prev.uval_bounds();
        if BITS * 2 % 64 != 0 {
            let ti = BITS * 2 / 64;
            assert ti == n2 - 1 && ti < n2 by {};
            if i + nb == ti {
                let m2 = BITS * 2 % 64;
                width_pow2_split((BITS * 2) as int);
                base64_pos((i + nb) as int);
                pow2_pos(m2 as int);

                assert 1 <= m2 && m2 < 64 && base64((i + nb) as int) * pow_int(2, m2 as int) == pow_int(
                    2,
                    (BITS * 2) as int,
                ) by {};
                if carry as int >= pow_int(2, m2 as int) {
                    mul_le_nn(base64((i + nb) as int), base64((i + nb) as int), pow_int(2, m2 as int), carry as int);
                    mul_comm(carry as int, base64((i + nb) as int));
                }
                assert carry as int < pow_int(2, m2 as int) by {};
                IntBits::<{BITS * 2}>::mask_top_eq_if_lt(carry);
            } else {
                IntBits::<BITS>::mul_double_row_top_unchanged(prod_prev, prod, i + nb);
            }
        }
        assert prod.limbs[i + nb] == carry && prod.valid() by {};
        prod.limbs_val_update(prod_prev, i + nb);
    }

    lemma mul_double_row_finish(
        prod_prev: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        self_i: int,
        a: u64,
        other_u: int,
        carry: u64,
        i: usize,
        nb: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs() && prod_prev.valid() && 0 <= self_i && 0 <= other_u && other_u < pow_int(
            2,
            BITS as int,
        )
        requires self_i + a as int * base64(i as int) < pow_int(2, BITS as int)
        requires prod_prev.uval() + carry as int * base64((i + nb) as int) == (self_i + a as int * base64(i as int)) * other_u
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod_prev.limbs[i + nb] == 0
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod.limbs[i + nb] == if i + nb + 1 == IntBits::<
            {BITS * 2}
        >::nlimbs() && BITS * 2 % 64 != 0 {
            carry & IntBits::<{BITS * 2}>::top_mask()
        } else {
            carry
        }
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == i + nb || prod.limbs[k] == prod_prev.limbs[k] }
        ensures prod.valid() && prod.uval() == (self_i + a as int * base64(i as int)) * other_u
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        let exact = (self_i + a as int * base64(i as int)) * other_u;
        pow2_add(BITS as int, BITS as int);
        pow2_pos(BITS as int);
        let pb = pow_int(2, BITS as int);
        base64_pos(i as int);
        mul_le_nn(0, a as int, 0, base64(i as int));
        mul_le_nn(0, self_i + a as int * base64(i as int), 0, other_u);
        mul_le_nn(self_i + a as int * base64(i as int), pb - 1, other_u, pb - 1);
        sq_pred_lt(pb);
        assert 0 <= exact && exact < pow_int(2, (BITS * 2) as int) by {};
        if i + nb >= n2 {
            IntBits::<BITS>::mul_double_row_finish_hi(prod_prev, prod, exact, carry, i, nb);
        } else {
            IntBits::<BITS>::mul_double_row_finish_in(prod_prev, prod, exact, carry, i, nb);
        }
    }

    lemma mul_full_split_ok(
        prod: &IntBits<{BITS * 2}>,
        top: &IntBits<{BITS * 2}>,
        lo: &IntBits<BITS>,
        hi: &IntBits<BITS>,
        top_q: int,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && prod.valid() && top.valid() && lo.valid() && hi.valid()
        requires top.uval() == prod.uval() / pow_int(2, BITS as int) && top.uval() < pow_int(2, BITS as int)
        requires BITS % 64 == 0 ==> lo.uval() == prod.limbs_val(IntBits::<BITS>::nlimbs())
        requires BITS % 64 != 0 ==> lo.limbs_val(IntBits::<BITS>::nlimbs() - 1) == prod.limbs_val(
            IntBits::<BITS>::nlimbs() - 1,
        ) && top_q >= 0 && prod.limbs[IntBits::<BITS>::nlimbs() - 1] as int == lo.limbs[IntBits::<BITS>::nlimbs() - 1] as int + top_q * pow_int(
            2,
            (BITS % 64) as int,
        )
        requires hi.uval() == top.limbs_val(IntBits::<BITS>::nlimbs())
        ensures lo.uval() + hi.uval() * pow_int(2, BITS as int) == prod.uval()
    {
        let n = IntBits::<BITS>::nlimbs();
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        let qn = BITS / 64;
        nlimbs_split(BITS);
        nlimbs_split(BITS * 2);
        assert (BITS % 64 == 0 ==> n == qn) && (BITS % 64 != 0 ==> n == qn + 1) && n <= n2 by {};
        let pb = pow_int(2, BITS as int);
        pow2_pos(BITS as int);
        prod.uval_bounds();
        lo.uval_bounds();
        for j in n..n2
            invariant n <= j && j <= n2 && top.limbs_val(j) == top.limbs_val(n)
        {
            top.limb_lt_from_uval(j, BITS);
            assert top.limbs[j] == 0 by {};
            top.limbs_val_step(j);
        }
        assert hi.uval() == top.uval() by {};
        width_pow2_split(BITS as int);
        if BITS % 64 == 0 {
            div64_mul_exact(BITS);
            base64_eq_pow2(qn as int);
            assert base64(n as int) == pb by {};
            prod.limbs_val_split(n);
            mul_eq_r(base64(n as int), pb, prod.limbs_val_hi(n));
            div_mod_unique(prod.uval(), pb, prod.limbs_val_hi(n), lo.uval());
        } else {
            let m = BITS % 64;
            let ti = n - 1;
            lo.valid_top();
            prod.limbs_val_split(n);
            prod.limbs_val_hi_nonneg(n);
            prod.limbs_val_step(ti);
            lo.limbs_val_step(ti);
            lo.limbs_val_bounds(ti);
            let top_r = lo.limbs[ti] as int;

            assert 1 <= m && m < 64 && (m + 63) / 64 == 1 && ti == BITS / 64 && ti as int + 1 == n as int && lo.uval() == lo.limbs_val(
                ti,
            ) + top_r * base64(ti as int) && prod.uval() == lo.limbs_val(ti) + prod.limbs[ti] as int * base64(ti as int) + prod.limbs_val_hi(
                n,
            ) * base64(ti as int + 1) && base64(ti as int) * pow_int(2, m as int) == pb by {};
            mul_eq_r(prod.limbs[ti] as int, top_r + top_q * pow_int(2, m as int), base64(ti as int));
            IntBits::<BITS>::mask_top_odd_alg(
                lo.limbs_val(ti),
                top_r,
                top_q,
                prod.limbs_val_hi(n),
                ti as int,
                m as int,
                prod.uval(),
            );
            assert prod.uval() % (base64(ti as int) * pow_int(2, m as int)) == prod.uval() % pb by {};
        }
        assert lo.uval() == prod.uval() % pb by {};
        mul_eq_r(hi.uval(), top.uval(), pb);
        div_mod_unique(prod.uval(), pb, prod.uval() / pb, prod.uval() % pb);
    }

    lemma mul_full_step(
        prod: &IntBits<{BITS * 2}>,
        top: &IntBits<{BITS * 2}>,
        prev_lo: &IntBits<BITS>,
        lo: &IntBits<BITS>,
        prev_hi: &IntBits<BITS>,
        hi: &IntBits<BITS>,
        i: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && prod.valid() && top.valid() && prev_lo.valid() && lo.valid() && prev_hi.valid() && hi.valid()
        requires i < IntBits::<BITS>::nlimbs() && IntBits::<BITS>::nlimbs() <= IntBits::<{BITS * 2}>::nlimbs()
        requires top.uval() < pow_int(2, BITS as int)
        requires prev_lo.limbs_val(i) == prod.limbs_val(i) && prev_hi.limbs_val(i) == top.limbs_val(i)
        requires lo.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            prod.limbs[i] & IntBits::<BITS>::top_mask()
        } else {
            prod.limbs[i]
        }
        requires hi.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            top.limbs[i] & IntBits::<BITS>::top_mask()
        } else {
            top.limbs[i]
        }
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || lo.limbs[j] == prev_lo.limbs[j] }
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || hi.limbs[j] == prev_hi.limbs[j] }
        ensures i + 1 < IntBits::<BITS>::nlimbs() || BITS % 64 == 0 ==> lo.limbs_val(i + 1) == prod.limbs_val(i + 1)
        ensures i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 ==> lo.limbs_val(IntBits::<BITS>::nlimbs() - 1) == prod.limbs_val(
            IntBits::<BITS>::nlimbs() - 1,
        ) && lo.limbs[IntBits::<BITS>::nlimbs() - 1] == (prod.limbs[IntBits::<BITS>::nlimbs() - 1] & IntBits::<BITS>::top_mask())
        ensures hi.limbs_val(i + 1) == top.limbs_val(i + 1)
    {
        let n = IntBits::<BITS>::nlimbs();
        lo.limbs_val_unchanged(prev_lo, i, i);
        if i + 1 < n || BITS % 64 == 0 {
            lo.limbs_val_step(i);
            prod.limbs_val_step(i);
        }
        hi.limbs_val_unchanged(prev_hi, i, i);
        if i + 1 == n && BITS % 64 != 0 {
            let m = BITS % 64;
            assert 1 <= m && m < 64 && (m + 63) / 64 == 1 && i == BITS / 64 by {};
            top.limb_lt_from_uval(i, BITS);
            IntBits::<BITS>::mask_top_eq_if_lt(top.limbs[i]);
        }
        hi.limbs_val_step(i);
        top.limbs_val_step(i);
    }

    // The FULL product: the low half is returned, the high half stored through `hi_out`. Two N-bit
    // values multiply to 2N bits, so nothing narrower than a second N-bit value holds what the low half
    // loses: a carry-out BIT would say only THAT it overflowed, which `checked_mul` already reports.
    fn mul_full(self: &IntBits<BITS>, other: &IntBits<BITS>, hi_out: *mut IntBits<BITS>) IntBits<BITS>
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2 && hi_out != null
        ensures |lo| lo.valid() && (unsafe *hi_out).valid()
        ensures |lo| lo.uval() + (unsafe *hi_out).uval() * pow_int(2, BITS as int) == self.uval() * other.uval()
    {
        // The split sits at BITS: a limb edge only when the width is a whole number of limbs.
        let n = IntBits::<BITS>::nlimbs();
        let prod = self.mul_double(other);
        let mut lo = IntBits::<BITS>::zero();
        let mut hi = IntBits::<BITS>::zero();
        let top = prod.shr_logical(BITS);

        assert n <= IntBits::<{BITS * 2}>::nlimbs() && top.uval() == prod.uval() / pow_int(2, BITS as int) && top.uval() < pow_int(
            2,
            BITS as int,
        ) by {
            nlimbs_split(BITS);
            nlimbs_split(BITS * 2);
            let pb = pow_int(2, BITS as int);
            pow2_pos(BITS as int);
            self.uval_bounds();
            other.uval_bounds();
            mul_le_nn(self.uval(), pb - 1, other.uval(), pb - 1);
            assert prod.uval() == top.uval() * pb + prod.uval() % pb && prod.uval() % pb >= 0 by {};
            if top.uval() >= pb {
                mul_le_nn(pb, top.uval(), pb, pb);
            }
        };
        for i in 0..n
            invariant n == IntBits::<BITS>::nlimbs() && n <= IntBits::<{BITS * 2}>::nlimbs() && 0 <= i && i <= n && lo.valid() && hi.valid()
            invariant prod.valid() && top.valid() && prod.uval() == self.uval() * other.uval()
            invariant top.uval() == prod.uval() / pow_int(2, BITS as int) && top.uval() < pow_int(2, BITS as int)
            invariant i < n || BITS % 64 == 0 ==> lo.limbs_val(i) == prod.limbs_val(i)
            invariant i == n && BITS % 64 != 0 ==> lo.limbs_val(n - 1) == prod.limbs_val(n - 1) && lo.limbs[n - 1] == (prod.limbs[n - 1] & IntBits::<
                BITS
            >::top_mask())
            invariant hi.limbs_val(i) == top.limbs_val(i)
        {
            // Set() masks the top limb: exactly the low BITS.
            ghost let prev_lo = lo;
            ghost let prev_hi = hi;
            lo.set(i, prod.get(i));
            hi.set(i, top.get(i));
            IntBits::<BITS>::mul_full_step(&prod, &top, &prev_lo, &lo, &prev_hi, &hi, i);
        }
        ghost let top_q: int = if BITS % 64 != 0 {
            let ti = n - 1;
            IntBits::<BITS>::top_mask_split(prod.limbs[ti], lo.limbs[ti]);
            (prod.limbs[ti] >> (BITS % 64) as u64) as int
        } else {
            0
        };
        IntBits::<BITS>::mul_full_split_ok(&prod, &top, &lo, &hi, top_q);
        unsafe *hi_out = hi;
        return lo;
    }

    lemma mul_double_step_valid(
        prod: &IntBits<{BITS * 2}>,
        p0: int,
        self_i: int,
        a: u64,
        other_j1: int,
        other_u: int,
        self_i1: int,
        carry: u64,
        i: usize,
        j: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize / 2 && i < IntBits::<BITS>::nlimbs() && j < IntBits::<BITS>::nlimbs() && i + j < IntBits::<
            {BITS * 2}
        >::nlimbs()
        requires 0 <= self_i && self_i + a as int * base64(i as int) == self_i1 && self_i1 < pow_int(2, BITS as int)
        requires 0 <= other_j1 && other_j1 <= other_u && other_u < pow_int(2, BITS as int)
        requires p0 == self_i * other_u
        requires prod.uval() + carry as int * base64((i + j + 1) as int) == p0 + a as int * (other_j1 * base64(i as int))
        requires BITS * 2 % 64 != 0 ==> i + j == BITS * 2 / 64 || prod.limbs[BITS * 2 / 64] as int < pow_int(
            2,
            (BITS * 2 % 64) as int,
        )
        ensures prod.valid()
    {
        if BITS * 2 % 64 != 0 && i + j == BITS * 2 / 64 {
            let m2 = BITS * 2 % 64;
            let pb = pow_int(2, BITS as int);
            width_pow2_split((BITS * 2) as int);
            base64_pos(i as int);
            base64_pos((i + j) as int);
            base64_pos((i + j + 1) as int);
            pow2_pos(m2 as int);
            pow2_add(BITS as int, BITS as int);
            pow2_pos(BITS as int);
            mul_le_nn(0, other_j1, 0, base64(i as int));
            mul_le_nn(other_j1, other_u, base64(i as int), base64(i as int));
            mul_le_nn(a as int, a as int, other_j1 * base64(i as int), other_u * base64(i as int));
            mul_assoc(a as int, base64(i as int), other_u);
            mul_assoc(a as int, other_u, base64(i as int));
            mul_comm(other_u, base64(i as int));
            mul_eq_r(other_u * base64(i as int), base64(i as int) * other_u, a as int);
            assert (self_i + a as int * base64(i as int)) * other_u == p0 + a as int * base64(i as int) * other_u by {};
            mul_eq_r(self_i + a as int * base64(i as int), self_i1, other_u);
            mul_le_nn(0, a as int, 0, base64(i as int));
            mul_le_nn(self_i1, pb - 1, other_u, pb - 1);
            sq_pred_lt(pb);
            assert prod.uval() + carry as int * base64((i + j + 1) as int) < pow_int(2, (BITS * 2) as int) by {};
            prod.uval_ge_limb(i + j);
            mul_le_nn(0, carry as int, 0, base64((i + j + 1) as int));
            if prod.limbs[i + j] as int >= pow_int(2, m2 as int) {
                mul_le_nn(
                    base64((i + j) as int),
                    base64((i + j) as int),
                    pow_int(2, m2 as int),
                    prod.limbs[i + j] as int,
                );
                mul_comm(prod.limbs[i + j] as int, base64((i + j) as int));
            }
        }
    }

    lemma mul_double_len_bound(self: &IntBits<BITS>, other: &IntBits<BITS>, na: usize, nb: usize)
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2
        requires 1 <= na && na <= IntBits::<BITS>::nlimbs() && 1 <= nb && nb <= IntBits::<BITS>::nlimbs()
        requires self.limbs[na - 1] != 0 && other.limbs[nb - 1] != 0
        ensures na + nb - 1 <= IntBits::<{BITS * 2}>::nlimbs()
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        nlimbs_split(BITS);
        nlimbs_split(BITS * 2);
        self.uval_ge_limb(na - 1);
        other.uval_ge_limb(nb - 1);
        self.uval_bounds();
        other.uval_bounds();
        base64_pos((na - 1) as int);
        base64_pos((nb - 1) as int);
        base64_add((na - 1) as int, (nb - 1) as int);
        mul_le_nn(1, self.limbs[na - 1] as int, base64((na - 1) as int), base64((na - 1) as int));
        mul_le_nn(1, other.limbs[nb - 1] as int, base64((nb - 1) as int), base64((nb - 1) as int));
        mul_le_nn(base64((na - 1) as int), self.uval(), base64((nb - 1) as int), other.uval());
        pow2_add(BITS as int, BITS as int);
        pow2_pos(BITS as int);
        let pb = pow_int(2, BITS as int);
        mul_le_nn(self.uval(), pb - 1, other.uval(), pb - 1);
        assert (pb - 1) * (pb - 1) < pb * pb by {};
        pow2_le_base64_nlimbs(BITS * 2, n2);
        if na + nb - 1 > n2 {
            let d = na + nb - 2 - n2;
            base64_add(n2 as int, d as int);
            base64_pos(n2 as int);
            base64_pos(d as int);
            mul_le_nn(base64(n2 as int), base64(n2 as int), 1, base64(d as int));
        }
    }

    lemma mul_double_carry_slot_zero(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        prod: &IntBits<{BITS * 2}>,
        i: usize,
        nb: usize,
    )
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2 && prod.valid()
        requires i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs() && i + nb < IntBits::<{BITS * 2}>::nlimbs()
        requires other.uval() == other.limbs_val(nb) && prod.uval() == self.limbs_val(i) * other.uval()
        ensures prod.limbs[i + nb] == 0
    {
        self.limbs_val_bounds(i);
        other.limbs_val_bounds(nb);
        base64_pos(i as int);
        base64_pos(nb as int);
        base64_add(i as int, nb as int);
        mul_le_nn(self.limbs_val(i), base64(i as int) - 1, other.uval(), base64(nb as int) - 1);
        prod.uval_ge_limb(i + nb);
        base64_pos((i + nb) as int);
        if prod.limbs[i + nb] != 0 {
            mul_le_nn(1, prod.limbs[i + nb] as int, base64((i + nb) as int), base64((i + nb) as int));
        }
    }

    @always_inline
    fn mul_double_row(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        prod: &mut IntBits<{BITS * 2}>,
        a: u64,
        i: usize,
        nb: usize,
    ) u64
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2 && prod.valid()
        requires i < IntBits::<BITS>::nlimbs() && 1 <= nb && nb <= IntBits::<BITS>::nlimbs() && i + nb - 1 < IntBits::<
            {BITS * 2}
        >::nlimbs()
        requires a == self.limbs[i] && other.uval() == other.limbs_val(nb) && prod.uval() == self.limbs_val(i) * other.uval()
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod.limbs[i + nb] == 0
        ensures |carry| prod.valid() && (i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod.limbs[i + nb] == 0)
        ensures |carry| prod.uval() + carry as int * base64((i + nb) as int) == old(prod.uval()) + a as int * (other.limbs_val(
            nb,
        ) * base64(i as int))
    {
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        ghost let p0 = prod.uval();
        let mut carry: u64 = 0;
        let mut j: usize = 0;
        while j < nb
            invariant 0 <= j && j <= nb && i + nb - 1 < n2
            invariant i + nb < n2 ==> prod.limbs[i + nb] == 0
            invariant prod.valid()
            invariant prod.uval() + carry as int * base64((i + j) as int) == p0 + a as int * (other.limbs_val(j) * base64(
                i as int,
            ))
            decreases nb - j
        {
            let mut h_raw: u64 = 0;
            let b = unsafe other.limbs[j];
            let l = mul_wide(a, b, &mut h_raw);
            let h0 = h_raw;
            let cur = unsafe prod.limbs[i + j];
            // a*b + cur + carry is at most 2^128 - 1, so neither carry can push `h` past a limb.
            let s1 = cur.wrapping_add(l);
            ghost let c_in = carry;
            let s2 = s1.wrapping_add(carry);
            IntBits::<BITS>::mul_acc_limb(a, b, cur, c_in, l, h0, s1, s2);
            let h = h0 + (s1 < cur) as u64 + (s2 < s1) as u64;
            carry = h;
            ghost let prev_p = *prod;
            prod.set_limb_raw(i + j, s2);
            assert (i + j) as int == i as int + j as int && (i + j + 1) as int == i as int + j as int + 1 by {};

            assert prod.uval() + carry as int * base64((i + j + 1) as int) == p0 + a as int * (other.limbs_val(j + 1) * base64(
                i as int,
            )) by {
                prod.limbs_val_update(&prev_p, i + j);
                other.limbs_val_step(j);
                mul_eq_r(carry as int, h0 as int + (s1 < cur) as int + (s2 < s1) as int, b64());
                mul_eq_r(base64((i + j) as int), base64(i as int + j as int), c_in as int);
                mul_eq_r(base64((i + j + 1) as int), base64(i as int + j as int + 1), carry as int);
                mul_eq_r(base64((i + j) as int), base64(i as int + j as int), s2 as int - cur as int);
                IntBits::<BITS>::mul_row_step_int(
                    prev_p.uval(),
                    cur as int,
                    s2 as int,
                    c_in as int,
                    carry as int,
                    p0,
                    a as int,
                    other.limbs_val(j),
                    b as int,
                    i as int,
                    j as int,
                );
                mul_eq_r(other.limbs_val(j + 1), other.limbs_val(j) + b as int * base64(j as int), base64(i as int));
                mul_eq_r(
                    other.limbs_val(j + 1) * base64(i as int),
                    (other.limbs_val(j) + b as int * base64(j as int)) * base64(i as int),
                    a as int,
                );
            };
            assert prod.valid() by {
                self.limbs_val_step(i);
                self.limbs_val_bounds(i);
                self.limbs_val_split(i + 1);
                self.limbs_val_hi_nonneg(i + 1);
                base64_pos((i + 1) as int);
                mul_le_nn(0, self.limbs_val_hi(i + 1), 0, base64((i + 1) as int));
                self.uval_bounds();
                other.uval_bounds();
                other.limbs_val_bounds(j + 1);
                other.limbs_val_split(j + 1);
                other.limbs_val_hi_nonneg(j + 1);
                base64_pos((j + 1) as int);
                mul_le_nn(0, other.limbs_val_hi(j + 1), 0, base64((j + 1) as int));
                IntBits::<BITS>::mul_double_step_valid(
                    prod,
                    p0,
                    self.limbs_val(i),
                    a,
                    other.limbs_val(j + 1),
                    other.uval(),
                    self.limbs_val(i + 1),
                    carry,
                    i,
                    j,
                );
            };
            j = j + 1;
        }
        assert j == nb && base64((i + j) as int) == base64((i + nb) as int) && other.limbs_val(j) == other.limbs_val(nb) by {};
        mul_eq_r(base64((i + j) as int), base64((i + nb) as int), carry as int);
        mul_eq_r(other.limbs_val(j), other.limbs_val(nb), base64(i as int));
        mul_eq_r(other.limbs_val(j) * base64(i as int), other.limbs_val(nb) * base64(i as int), a as int);
        return carry;
    }

    lemma mul_double_row_after(
        self: &IntBits<BITS>,
        other: &IntBits<BITS>,
        prod_before: &IntBits<{BITS * 2}>,
        prod: &IntBits<{BITS * 2}>,
        a: u64,
        carry: u64,
        i: usize,
        nb: usize,
    )
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2 && prod_before.valid()
        requires i < IntBits::<BITS>::nlimbs() && nb <= IntBits::<BITS>::nlimbs() && a == self.limbs[i] && other.uval() == other.limbs_val(
            nb,
        )
        requires prod_before.uval() + carry as int * base64((i + nb) as int) == self.limbs_val(i) * other.uval() + a as int * (other.limbs_val(
            nb,
        ) * base64(i as int))
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod_before.limbs[i + nb] == 0
        requires i + nb < IntBits::<{BITS * 2}>::nlimbs() ==> prod.limbs[i + nb] == if i + nb + 1 == IntBits::<
            {BITS * 2}
        >::nlimbs() && BITS * 2 % 64 != 0 {
            carry & IntBits::<{BITS * 2}>::top_mask()
        } else {
            carry
        }
        requires forall k in 0..IntBits::<{BITS * 2}>::nlimbs() { k == i + nb || prod.limbs[k] == prod_before.limbs[k] }
        ensures prod.valid() && prod.uval() == self.limbs_val(i + 1) * other.uval()
    {
        mul_eq_r(other.limbs_val(nb), other.uval(), base64(i as int));
        mul_eq_r(other.limbs_val(nb) * base64(i as int), other.uval() * base64(i as int), a as int);
        mul_assoc(a as int, base64(i as int), other.uval());
        mul_assoc(a as int, other.uval(), base64(i as int));
        mul_comm(other.uval(), base64(i as int));
        mul_eq_r(other.uval() * base64(i as int), base64(i as int) * other.uval(), a as int);

        assert prod_before.uval() + carry as int * base64((i + nb) as int) == (self.limbs_val(i) + a as int * base64(
            i as int,
        )) * other.uval() by {};
        self.limbs_val_step(i);
        self.limbs_val_bounds(i);
        self.uval_bounds();
        other.uval_bounds();
        self.limbs_val_split(i + 1);
        self.limbs_val_hi_nonneg(i + 1);
        base64_pos((i + 1) as int);
        mul_le_nn(0, self.limbs_val_hi(i + 1), 0, base64((i + 1) as int));
        mul_eq_r(a as int, self.limbs[i] as int, base64(i as int));
        IntBits::<BITS>::mul_double_row_finish(prod_before, prod, self.limbs_val(i), a, other.uval(), carry, i, nb);
        mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i) + a as int * base64(i as int), other.uval());
    }

    @always_inline
    fn mul_double_128(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<{BITS * 2}>
        requires BITS == 128 && self.valid() && other.valid()
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval()
    {
        let mut prod = IntBits::<{BITS * 2}>::zero();
        let mut p0: u64 = 0;
        let mut p1: u64 = 0;
        let mut p2: u64 = 0;
        let mut p3: u64 = 0;
        unsafe sc_i128_mul(self.get(0), self.get(1), other.get(0), other.get(1), &mut p0, &mut p1, &mut p2, &mut p3);
        prod.set(0, p0);
        prod.set(1, p1);
        prod.set(2, p2);
        prod.set(3, p3);
        assert prod.uval() == self.uval() * other.uval() by {
            prod.limbs_val_4();
            self.limbs_val_2();
            other.limbs_val_2();
        };
        return prod;
    }

    @inline
    fn mul_double_loop(self: &IntBits<BITS>, other: &IntBits<BITS>, na: usize, nb: usize) IntBits<{BITS * 2}>
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2
        requires 1 <= na && na <= IntBits::<BITS>::nlimbs() && 1 <= nb && nb <= IntBits::<BITS>::nlimbs()
        requires self.uval() == self.limbs_val(na) && other.uval() == other.limbs_val(nb)
        requires self.limbs[na - 1] != 0 && other.limbs[nb - 1] != 0
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval()
    {
        let mut prod = IntBits::<{BITS * 2}>::zero();
        let n = IntBits::<BITS>::nlimbs();
        let n2 = IntBits::<{BITS * 2}>::nlimbs();
        self.mul_double_len_bound(other, na, nb);
        assert prod.uval() == self.limbs_val(0) * other.uval() by {};
        for i in 0..na
            invariant 0 <= i && i <= na && na <= n && nb <= n && n == IntBits::<BITS>::nlimbs() && n2 == IntBits::<
                {BITS * 2}
            >::nlimbs() && prod.valid()
            invariant prod.uval() == self.limbs_val(i) * other.uval()
        {
            let a = unsafe self.limbs[i];
            if a == 0 {
                assert self.limbs_val(i + 1) == self.limbs_val(i) && self.limbs_val(i + 1) * other.uval() == self.limbs_val(
                    i,
                ) * other.uval() by {
                    self.limbs_val_step(i);
                    mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i), other.uval());
                };
                continue;
            }
            if i + nb < n2 {
                self.mul_double_carry_slot_zero(other, &prod, i, nb);
            }
            let carry = self.mul_double_row(other, &mut prod, a, i, nb);
            ghost let prod_before = prod;
            prod.set(i + nb, carry);
            self.mul_double_row_after(other, &prod_before, &prod, a, carry, i, nb);
        }
        mul_eq_r(self.limbs_val(na), self.uval(), other.uval());
        return prod;
    }

    // The 2*BITS-bit product, one row per nonzero limb of self over the limbs of other up to its top
    // nonzero one: each row's carry lands in the limb past it, which no earlier row has written. The
    // product fits, so no partial sum sets a bit above 2*BITS, and a carry with no limb to land in is zero.
    fn mul_double(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<{BITS * 2}>
        requires self.valid() && other.valid() && BITS <= isize::MAX as usize / 2
        ensures |r| r.valid() && r.uval() == self.uval() * other.uval()
    {
        if BITS == 128 && use_i128() {
            return self.mul_double_128(other);
        }
        let n = IntBits::<BITS>::nlimbs();
        let na = self.len();
        let nb = other.len();
        self.limbs_val_tail_zero(na, n);
        other.limbs_val_tail_zero(nb, n);
        if na == 0 || nb == 0 {
            let prod = IntBits::<{BITS * 2}>::zero();
            assert prod.uval() == self.uval() * other.uval() by {};
            return prod;
        }
        return self.mul_double_loop(other, na, nb);
    }

    const fn bit_and(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && forall i in 0..IntBits::<BITS>::nlimbs() {
            r.limbs[i] == (self.limbs[i] & other.limbs[i])
        }
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        for i in 0..n
            invariant forall j in 0..i { r.limbs[j] == (self.limbs[j] & other.limbs[j]) }
        {
            unsafe r.limbs[i] = unsafe self.limbs[i] & unsafe other.limbs[i];
        }
        if BITS % 64 != 0 {
            self.valid_top();
            other.valid_top();
            let ti = BITS / 64;
            assert ti < n && r.limbs[ti] == (self.limbs[ti] & other.limbs[ti]) by {};
            bit_ops_lt_pow2(self.limbs[ti], other.limbs[ti], (BITS % 64) as u64);
        }
        return r;
    }

    const fn bit_or(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && forall i in 0..IntBits::<BITS>::nlimbs() {
            r.limbs[i] == (self.limbs[i] | other.limbs[i])
        }
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        for i in 0..n
            invariant forall j in 0..i { r.limbs[j] == (self.limbs[j] | other.limbs[j]) }
        {
            unsafe r.limbs[i] = unsafe self.limbs[i] | unsafe other.limbs[i];
        }
        if BITS % 64 != 0 {
            self.valid_top();
            other.valid_top();
            let ti = BITS / 64;
            assert ti < n && r.limbs[ti] == (self.limbs[ti] | other.limbs[ti]) by {};
            bit_ops_lt_pow2(self.limbs[ti], other.limbs[ti], (BITS % 64) as u64);
        }
        return r;
    }

    const fn bit_xor(self: &IntBits<BITS>, other: &IntBits<BITS>) IntBits<BITS>
        requires self.valid() && other.valid()
        ensures |r| r.valid() && forall i in 0..IntBits::<BITS>::nlimbs() {
            r.limbs[i] == (self.limbs[i] ^ other.limbs[i])
        }
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        for i in 0..n
            invariant forall j in 0..i { r.limbs[j] == (self.limbs[j] ^ other.limbs[j]) }
        {
            unsafe r.limbs[i] = unsafe self.limbs[i] ^ unsafe other.limbs[i];
        }
        if BITS % 64 != 0 {
            self.valid_top();
            other.valid_top();
            let ti = BITS / 64;
            assert ti < n && r.limbs[ti] == (self.limbs[ti] ^ other.limbs[ti]) by {};
            bit_ops_lt_pow2(self.limbs[ti], other.limbs[ti], (BITS % 64) as u64);
        }
        return r;
    }

    const fn bit_not(self: &IntBits<BITS>) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid() && r.uval() + self.uval() == pow_int(2, BITS as int) - 1
    {
        let mut r = IntBits::<BITS>::zero();
        let n = IntBits::<BITS>::nlimbs();
        for i in 0..n
            invariant r.valid() && (BITS % 64 == 0 || i < n)
            invariant r.limbs_val(i) + self.limbs_val(i) == base64(i as int) - 1
        {
            ghost let prev_r = r;
            let a = unsafe self.limbs[i];
            r.set(i, ~a);
            r.limbs_val_unchanged(&prev_r, i, i);
            r.limbs_val_step(i);
            self.limbs_val_step(i);
            if BITS % 64 != 0 && i + 1 == n {
                let k = (BITS % 64) as u64;
                assert i == BITS / 64 by {};
                width_pow2_split(BITS as int);
                self.valid_top();
                bit_ops_lt_pow2(a, 0, k);
                assert r.limbs[i] == (~a & (1u64 << k) - 1) by {};
                ghost let bi = base64(i as int);
                ghost let pk = pow_int(2, k as int);
                assert r.limbs[i] as int + a as int == pk - 1 by {};
                mul_eq_r(r.limbs[i] as int + a as int, pk - 1, bi);
                assert bi * pk == pow_int(2, BITS as int) by {};
                assert r.limbs_val(i + 1) == r.uval() && self.limbs_val(i + 1) == self.uval() by {};
                return r;
            } else {
                assert r.limbs[i] == ~a && r.limbs[i] as int + a as int == b64() - 1 by {};
                ghost let bi = base64(i as int);
                assert base64(i as int + 1) == b64() * bi by {};
                mul_eq_r(r.limbs[i] as int + a as int, b64() - 1, bi);
            }
        }
        assert BITS % 64 == 0 && n as int == BITS as int / 64 by {};
        width_pow2_split(BITS as int);
        assert base64(n as int) == pow_int(2, BITS as int) by {};
        assert r.uval() == r.limbs_val(n) && self.uval() == self.limbs_val(n) by {};
        return r;
    }

    spec fn shl_carry(self: &IntBits<BITS>, i: usize, ls: usize, bs: usize) int {
        return if i > ls && i - ls - 1 < IntBits::<BITS>::nlimbs() && bs > 0 && bs < 64 {
            (self.limbs[i - ls - 1] >> (64 - bs) as u64) as int
        } else {
            0
        };
    }

    lemma shl_limb_ident(a: u64, prev_hi: u64, s: u64)
        requires 1 <= s && s < 64 && prev_hi as int < pow_int(2, s as int)
        ensures (a << s | prev_hi) as int + (a >> 64 - s) as int * b64() == a as int * pow_int(2, s as int) + prev_hi as int
    {
        shl_u64_split(a, s);
        or_shl_add(a, s, prev_hi);
    }

    lemma shl_step_int(r_lo: int, r_limb: int, next_c: int, s_lo: int, a: int, prev_c: int, i: int, ls: int, bs: int)
        requires 0 <= ls && ls <= i && 0 <= bs && bs < 64
        requires r_lo + prev_c * base64(i) == s_lo * pow_int(2, ls * 64 + bs)
        requires r_limb + next_c * b64() == a * pow_int(2, bs) + prev_c
        ensures r_lo + r_limb * base64(i) + next_c * base64(i + 1) == (s_lo + a * base64(i - ls)) * pow_int(
            2,
            ls * 64 + bs,
        )
    {
        let src = i - ls;
        base64_add(ls, src);
        base64_eq_pow2(ls);
        pow2_add(64 * ls, bs);
        let bi = base64(i);
        let bsrc = base64(src);
        let bls = base64(ls);
        let ps = pow_int(2, bs);
        let pa = pow_int(2, ls * 64 + bs);
        assert ls + src == i && bi == bls * bsrc && base64(i + 1) == b64() * bi && pa == bls * ps by {};
        mul_eq_r(r_limb + next_c * b64(), a * ps + prev_c, bi);
        assert (r_limb + next_c * b64()) * bi == r_limb * bi + next_c * b64() * bi by {};
        assert (a * ps + prev_c) * bi == a * ps * bi + prev_c * bi by {};
        assert next_c * b64() * bi == next_c * (b64() * bi) by {};
        mul_eq_r(b64() * bi, base64(i + 1), next_c);
        mul_eq_r(bi, bls * bsrc, a * ps);
        assert a * ps * (bls * bsrc) == a * bsrc * (bls * ps) by {};
        mul_eq_r(bls * ps, pa, a * bsrc);
        assert (s_lo + a * bsrc) * pa == s_lo * pa + a * bsrc * pa by {};
    }

    lemma shl_step_bv(self: &IntBits<BITS>, r: &IntBits<BITS>, i: usize, ls: usize, bs: usize)
        requires self.valid() && ls <= i && i < IntBits::<BITS>::nlimbs() && bs < 64 && ls * 64 + bs < BITS
        requires r.limbs[i] == if bs != 0 && i > ls {
            self.limbs[i - ls] << bs as u64 | self.limbs[i - ls - 1] >> (64 - bs) as u64
        } else {
            self.limbs[i - ls] << bs as u64
        }
        ensures r.limbs[i] as int + self.shl_carry(i + 1, ls, bs) * b64() == self.limbs[i - ls] as int * pow_int(
            2,
            bs as int,
        ) + self.shl_carry(i, ls, bs)
    {
        let src = i - ls;
        let a = self.limbs[src];
        let prev_c = self.shl_carry(i, ls, bs);
        let next_c = self.shl_carry(i + 1, ls, bs);
        if bs == 0 {
            u64_shl0(a);
            assert pow_int(2, 0) == 1 && r.limbs[i] == a && prev_c == 0 && next_c == 0 by {};
        } else {
            let s = bs as u64;
            assert (64 - bs) as u64 == 64 - s by {};
            let prev_u: u64 = if src > 0 {
                self.limbs[src - 1] >> 64 - s
            } else {
                0
            };
            if src > 0 {
                shl_u64_split(self.limbs[src - 1], s);
            } else {
                pow2_pos(s as int);
            }
            IntBits::<BITS>::shl_limb_ident(a, prev_u, s);
            assert prev_c == prev_u as int && next_c == (a >> 64 - s) as int by {};
            if src > 0 {
                assert r.limbs[i] == (a << s | prev_u) by {};
            } else {
                u64_or0(a << s);
                assert r.limbs[i] == (a << s | prev_u) by {};
            }
        }
    }

    lemma shl_step_full(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        ls: usize,
        bs: usize,
        prev_c: int,
        next_c: int,
    )
        requires self.valid() && ls <= i && i < IntBits::<BITS>::nlimbs() && bs < 64 && ls * 64 + bs < BITS
        requires r.limbs_val(i) + prev_c * base64(i as int) == self.limbs_val(i - ls) * pow_int(
            2,
            (ls * 64 + bs) as int,
        )
        requires r.limbs[i] as int + next_c * b64() == self.limbs[i - ls] as int * pow_int(2, bs as int) + prev_c
        ensures r.limbs_val(i + 1) + next_c * base64((i + 1) as int) == self.limbs_val(i + 1 - ls) * pow_int(
            2,
            (ls * 64 + bs) as int,
        )
    {
        let src = i - ls;
        let a = self.limbs[src];
        r.limbs_val_step(i);
        self.limbs_val_step(src);
        assert (i + 1) as int == i as int + 1 && src as int == i as int - ls as int && (ls * 64 + bs) as int == ls as int * 64 + bs as int by {};
        IntBits::<BITS>::shl_step_int(
            r.limbs_val(i),
            r.limbs[i] as int,
            next_c,
            self.limbs_val(src),
            a as int,
            prev_c,
            i as int,
            ls as int,
            bs as int,
        );
        assert r.limbs_val(i + 1) == r.limbs_val(i) + r.limbs[i] as int * base64(i as int) by {};
        assert self.limbs_val(i + 1 - ls) == self.limbs_val(src) + a as int * base64(src as int) by {};
        mul_eq_r(
            self.limbs_val(i + 1 - ls),
            self.limbs_val(src) + a as int * base64(src as int),
            pow_int(2, (ls * 64 + bs) as int),
        );
    }

    spec fn limbs_val_hi_rec(self: &IntBits<BITS>, k: usize, m: usize) int
        decreases m
    {
        if m <= k || m > IntBits::<BITS>::nlimbs() {
            return 0;
        }
        return self.limbs_val_hi_rec(k, m - 1) + self.limbs[m - 1] as int * base64((m - 1 - k) as int);
    }

    spec fn limbs_val_hi(self: &IntBits<BITS>, k: usize) int {
        return self.limbs_val_hi_rec(k, IntBits::<BITS>::nlimbs());
    }

    lemma limbs_val_split(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        ensures self.uval() == self.limbs_val(k) + self.limbs_val_hi(k) * base64(k as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut m = k;
        while m < n
            invariant k <= m && m <= n
            invariant self.limbs_val(m) == self.limbs_val(k) + self.limbs_val_hi_rec(k, m) * base64(k as int)
            decreases n - m
        {
            self.limbs_val_step(m);
            base64_add(k as int, (m - k) as int);
            let step = self.limbs[m] as int * base64((m - k) as int);
            assert self.limbs_val_hi_rec(k, m + 1) == self.limbs_val_hi_rec(k, m) + step by {};
            mul_eq_r(base64(k as int) * base64((m - k) as int), base64(m as int), self.limbs[m] as int);
            mul_assoc(self.limbs[m] as int, base64((m - k) as int), base64(k as int));
            assert base64((m - k) as int) * base64(k as int) == base64(k as int) * base64((m - k) as int) by {};
            mul_eq_r(base64((m - k) as int) * base64(k as int), base64(m as int), self.limbs[m] as int);

            assert (self.limbs_val_hi_rec(k, m) + step) * base64(k as int) == self.limbs_val_hi_rec(k, m) * base64(
                k as int,
            ) + step * base64(k as int) by {};
            m = m + 1;
        }
    }

    lemma shl_128_hi_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize)
        requires BITS == 128 && self.valid() && r.valid() && 64 <= amount && amount < 128
        requires r.limbs[0] == 0 && r.limbs[1] == self.limbs[0] << (amount % 64) as u64
        ensures r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let lo = self.limbs[0];
        let hi = self.limbs[1];
        let s = (amount % 64) as u64;
        r.limbs_val_2();
        self.limbs_val_2();
        r.uval_bounds();
        self.uval_bounds();
        base64_small();
        base64_eq_pow2(2);
        pow2_64();
        pow2_add(64, s as int);
        assert pow_int(2, BITS as int) == b128() by {};
        if s == 0 {
            assert lo << 0u64 == lo && pow_int(2, 0) == 1 && pow_int(2, amount as int) == b64() by {};
            assert r.uval() == lo as int * b64() && self.uval() == lo as int + hi as int * b64() by {};
            assert (lo as int + hi as int * b64()) * b64() == lo as int * b64() + hi as int * b128() by {};
            div_mod_unique(self.uval() * b64(), b128(), hi as int, r.uval());
        } else {
            shl_u64_split(lo, s);
            let ps = pow_int(2, s as int);
            let q = hi as int * ps + (lo >> 64 - s) as int;
            mul_eq_r(pow_int(2, 64), b64(), ps);
            assert pow_int(2, amount as int) == b64() * ps by {};
            mul_eq_r(pow_int(2, amount as int), b64() * ps, self.uval());
            assert self.uval() * (b64() * ps) == lo as int * ps * b64() + hi as int * ps * b128() by {};
            assert lo as int * ps * b64() == r.limbs[1] as int * b64() + (lo >> 64 - s) as int * b128() by {};
            assert self.uval() * pow_int(2, amount as int) == q * b128() + r.uval() by {};
            div_mod_unique(self.uval() * pow_int(2, amount as int), b128(), q, r.uval());
        }
    }

    lemma shl_128_lo_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, s: u64)
        requires BITS == 128 && self.valid() && r.valid() && s < 64
        requires r.limbs[0] == self.limbs[0] << s
        requires r.limbs[1] == (self.limbs[1] << s | self.limbs[0] >> 1 >> (~(s as u32) & 63u32) as u64)
        ensures r.uval() == self.uval() * pow_int(2, s as int) % pow_int(2, BITS as int)
    {
        let lo = self.limbs[0];
        let hi = self.limbs[1];
        r.limbs_val_2();
        self.limbs_val_2();
        r.uval_bounds();
        self.uval_bounds();
        base64_small();
        base64_eq_pow2(2);
        assert pow_int(2, BITS as int) == b128() by {};
        shr_wrap_not(lo, s);
        if s == 0 {
            u64_shl0(lo);
            u64_shl0(hi);
            u64_or0(hi);
            assert pow_int(2, 0) == 1 && r.uval() == self.uval() by {};
            div_mod_unique(self.uval(), b128(), 0, r.uval());
        } else {
            shl_u64_split(lo, s);
            shl_u64_split(hi, s);
            or_shl_add(hi, s, lo >> 64 - s);
            let ps = pow_int(2, s as int);
            let q = (hi >> 64 - s) as int;
            mul_assoc(hi as int, b64(), ps);
            mul_assoc(hi as int, ps, b64());
            mul_eq_r(b64() * ps, ps * b64(), hi as int);
            mul_eq_r(hi as int * ps, (hi << s) as int + q * b64(), b64());
            assert hi as int * ps * b64() == (hi << s) as int * b64() + q * b128() by {};
            assert self.uval() * ps == q * b128() + r.uval() by {};
            div_mod_unique(self.uval() * ps, b128(), q, r.uval());
        }
    }

    lemma shl_even_alg(r_val: int, s_lo: int, s_hi: int, carry_hi: int, n: int, ls: int, bs: int)
        requires 0 <= ls && ls < n && 0 <= bs && bs < 64
        requires r_val + carry_hi * base64(n) == s_lo * pow_int(2, ls * 64 + bs)
        ensures (s_lo + s_hi * base64(n - ls)) * pow_int(2, ls * 64 + bs) == (carry_hi + s_hi * pow_int(2, bs)) * base64(
            n,
        ) + r_val
    {
        let k_lo = n - ls;
        base64_eq_pow2(ls);
        base64_add(k_lo, ls);
        pow2_add(64 * ls, bs);
        let pa = pow_int(2, ls * 64 + bs);
        let pbs = pow_int(2, bs);
        let pb = base64(n);
        let bk = base64(k_lo);
        let bls = base64(ls);
        assert pa == bls * pbs && bk * bls == pb by {};
        mul_eq_r(pa, bls * pbs, bk);
        mul_assoc(bk, bls, pbs);
        mul_eq_r(bk * bls, pb, pbs);
        assert bk * pa == pb * pbs by {};
        mul_eq_r(bk * pa, pb * pbs, s_hi);
        mul_assoc(s_hi, bk, pa);
        mul_assoc(s_hi, pbs, pb);
        assert pbs * pb == pb * pbs by {};
        mul_eq_r(pbs * pb, pb * pbs, s_hi);
        assert (s_lo + s_hi * bk) * pa == s_lo * pa + s_hi * bk * pa by {};
        assert (carry_hi + s_hi * pbs) * pb == carry_hi * pb + s_hi * pbs * pb by {};
    }

    lemma shl_finish_even(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize, ls: usize, bs: usize)
        requires self.valid() && r.valid() && BITS % 64 == 0 && amount < BITS && ls == amount / 64 && bs == amount % 64
        requires r.limbs_val(IntBits::<BITS>::nlimbs()) + self.shl_carry(IntBits::<BITS>::nlimbs(), ls, bs) * base64(
            IntBits::<BITS>::nlimbs() as int,
        ) == self.limbs_val(IntBits::<BITS>::nlimbs() - ls) * pow_int(2, amount as int)
        ensures r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        let k_lo = n - ls;
        width_pow2_split(BITS as int);
        pow2_pos(BITS as int);
        pow2_pos(amount as int);
        r.uval_bounds();
        self.uval_bounds();
        mul_le_nn(0, self.uval(), 0, pow_int(2, amount as int));
        self.limbs_val_split(k_lo);
        let bk = base64(k_lo as int);
        let s_hi = self.limbs_val_hi(k_lo);
        let carry_hi = self.shl_carry(n, ls, bs);

        assert pow_int(2, 0) == 1 && n == BITS / 64 && base64(n as int) == pow_int(2, BITS as int) && amount as int == ls as int * 64 + bs as int && r.uval() == r.limbs_val(
            n,
        ) by {};
        assert k_lo as int == n as int - ls as int by {};
        IntBits::<BITS>::shl_even_alg(r.uval(), self.limbs_val(k_lo), s_hi, carry_hi, n as int, ls as int, bs as int);
        let pa = pow_int(2, amount as int);
        let pb = pow_int(2, BITS as int);
        let q = carry_hi + s_hi * pow_int(2, bs as int);
        mul_eq_r(self.uval(), self.limbs_val(k_lo) + s_hi * bk, pa);
        mul_eq_r(base64(n as int), pb, q);
        assert self.uval() * pa == q * pb + r.uval() by {};
        div_mod_unique(self.uval() * pa, pb, q, r.uval());
    }

    lemma shl_odd_scales(ti: int, ls: int, bs: int, k_top: int)
        requires 0 <= ls && ls <= ti && 0 <= bs && bs < 64 && 1 <= k_top && k_top < 64
        ensures base64(ti) == base64(ls) * base64(ti - ls)
        ensures pow_int(2, ls * 64 + bs) == base64(ls) * pow_int(2, bs)
        ensures b64() * base64(ti) == base64(ti) * pow_int(2, k_top) * pow_int(2, 64 - k_top)
        ensures base64(ti - ls + 1) * pow_int(2, ls * 64 + bs) == base64(ti) * pow_int(2, k_top) * (pow_int(
            2,
            64 - k_top,
        ) * pow_int(2, bs))
    {
        let src = ti - ls;
        let bi = base64(ti);
        let pk = pow_int(2, k_top);
        let pr = pow_int(2, 64 - k_top);
        let pb = bi * pk;
        let pbs = pow_int(2, bs);
        let pa = pow_int(2, ls * 64 + bs);
        let bsrc = base64(src);
        let bls = base64(ls);
        let bsrc1 = base64(src + 1);
        pow2_64();
        pow2_add(k_top, 64 - k_top);
        base64_add(ls, src);
        base64_eq_pow2(ls);
        pow2_add(64 * ls, bs);
        assert pk * pr == b64() && bi == bls * bsrc && pa == bls * pbs && bsrc1 == b64() * bsrc by {};
        mul_eq_r(b64(), pk * pr, bi);
        mul_assoc(bi, pk, pr);
        assert b64() * bi == pb * pr by {};
        mul_eq_r(pa, bls * pbs, bsrc1);
        mul_eq_r(bsrc1, b64() * bsrc, bls * pbs);
        mul_assoc(b64() * bsrc, bls, pbs);
        mul_assoc(b64(), bsrc, bls);
        assert bsrc * bls == bi by {};
        mul_eq_r(bsrc * bls, bi, b64());
        mul_eq_r(b64() * bsrc * bls, b64() * bi, pbs);
        mul_eq_r(b64() * bi, pb * pr, pbs);
        mul_assoc(pb, pr, pbs);
    }

    lemma shl_odd_alg(
        r_lo: int,
        top_r: int,
        top_q: int,
        hi_drop: int,
        s_lo: int,
        a: int,
        prev_c: int,
        s_hi: int,
        ti: int,
        ls: int,
        bs: int,
        k_top: int,
    )
        requires 0 <= ls && ls <= ti && 0 <= bs && bs < 64 && 1 <= k_top && k_top < 64
        requires r_lo + prev_c * base64(ti) == s_lo * pow_int(2, ls * 64 + bs)
        requires top_r + top_q * pow_int(2, k_top) + hi_drop * b64() == a * pow_int(2, bs) + prev_c
        ensures (s_lo + a * base64(ti - ls) + s_hi * base64(ti - ls + 1)) * pow_int(2, ls * 64 + bs) == (top_q + hi_drop * pow_int(
            2,
            64 - k_top,
        ) + s_hi * (pow_int(2, 64 - k_top) * pow_int(2, bs))) * (base64(ti) * pow_int(2, k_top)) + (r_lo + top_r * base64(
            ti,
        ))
    {
        IntBits::<BITS>::shl_odd_scales(ti, ls, bs, k_top);
        let src = ti - ls;
        let bi = base64(ti);
        let pk = pow_int(2, k_top);
        let pr = pow_int(2, 64 - k_top);
        let pb = bi * pk;
        let pbs = pow_int(2, bs);
        let pa = pow_int(2, ls * 64 + bs);
        let bsrc = base64(src);
        let bls = base64(ls);
        let bsrc1 = base64(src + 1);
        assert a * pbs * bi == a * bsrc * pa by {
            mul_eq_r(bi, bls * bsrc, a * pbs);
            assert a * pbs * (bls * bsrc) == a * bsrc * (bls * pbs) by {};
            mul_eq_r(bls * pbs, pa, a * bsrc);
        };
        assert top_r * bi + top_q * pb + hi_drop * (pb * pr) == a * bsrc * pa + prev_c * bi by {
            let t1 = top_r + top_q * pk + hi_drop * b64();
            let t2 = a * pbs + prev_c;
            mul_eq_r(t1, t2, bi);
            assert t1 * bi == top_r * bi + top_q * pk * bi + hi_drop * b64() * bi by {};
            assert t2 * bi == a * pbs * bi + prev_c * bi by {};
            assert top_q * pk * bi == top_q * pb && hi_drop * b64() * bi == hi_drop * (b64() * bi) by {};
            mul_eq_r(b64() * bi, pb * pr, hi_drop);
        };
        let q = top_q + hi_drop * pr + s_hi * (pr * pbs);
        assert q * pb == top_q * pb + hi_drop * (pb * pr) + s_hi * (bsrc1 * pa) by {
            mul_eq_r(bsrc1 * pa, pb * (pr * pbs), s_hi);
            assert q * pb == top_q * pb + hi_drop * pr * pb + s_hi * (pr * pbs) * pb by {};
            assert hi_drop * pr * pb == hi_drop * (pb * pr) && s_hi * (pr * pbs) * pb == s_hi * (pb * (pr * pbs)) by {};
        };
        assert (s_lo + a * bsrc + s_hi * bsrc1) * pa == s_lo * pa + a * bsrc * pa + s_hi * (bsrc1 * pa) by {
            assert (s_lo + a * bsrc) * pa == s_lo * pa + a * bsrc * pa by {};
            assert (s_lo + a * bsrc + s_hi * bsrc1) * pa == (s_lo + a * bsrc) * pa + s_hi * bsrc1 * pa by {};
            assert s_hi * bsrc1 * pa == s_hi * (bsrc1 * pa) by {};
        };
    }

    lemma shl_odd_top_bv(a: u64, prev_limb: u64, has_prev: bool, k_top: u64, bs: usize, v_unmasked: u64, top_r: u64)
        requires 1 <= k_top && k_top < 64 && bs < 64
        requires v_unmasked == if bs != 0 && has_prev {
            a << bs as u64 | prev_limb >> (64 - bs) as u64
        } else {
            a << bs as u64
        }
        requires top_r == (v_unmasked & (1u64 << k_top) - 1)
        ensures top_r as int + (v_unmasked >> k_top) as int * pow_int(2, k_top as int) + if bs != 0 {
            (a >> (64 - bs) as u64) as int
        } else {
            0
        } * b64() == a as int * pow_int(2, bs as int) + if bs != 0 && has_prev {
            (prev_limb >> (64 - bs) as u64) as int
        } else {
            0
        }
    {
        mask_pow2_mod(v_unmasked, k_top);
        if bs != 0 {
            let s = bs as u64;
            assert (64 - bs) as u64 == 64 - s by {};
            let prev_u: u64 = if has_prev {
                prev_limb >> 64 - s
            } else {
                0
            };
            if has_prev {
                shl_u64_split(prev_limb, s);
            } else {
                pow2_pos(s as int);
            }
            IntBits::<BITS>::shl_limb_ident(a, prev_u, s);
            if has_prev {
                assert v_unmasked == (a << s | prev_u) by {};
            } else {
                assert (a << s | 0u64) == a << s && v_unmasked == (a << s | prev_u) by {};
            }
        } else {
            assert a << 0u64 == a && pow_int(2, 0) == 1 && v_unmasked == a by {};
        }
    }

    lemma shl_finish_odd(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        amount: usize,
        ls: usize,
        bs: usize,
        prev_c: int,
        top_q: int,
        hi_drop: int,
    )
        requires self.valid() && r.valid() && BITS % 64 != 0 && amount < BITS && ls == amount / 64 && bs == amount % 64
        requires r.limbs_val(IntBits::<BITS>::nlimbs() - 1) + prev_c * base64((IntBits::<BITS>::nlimbs() - 1) as int) == self.limbs_val(
            IntBits::<BITS>::nlimbs() - 1 - ls,
        ) * pow_int(2, amount as int)
        requires r.limbs[IntBits::<BITS>::nlimbs() - 1] as int + top_q * pow_int(2, (BITS % 64) as int) + hi_drop * b64() == self.limbs[IntBits::<
            BITS
        >::nlimbs() - 1 - ls] as int * pow_int(2, bs as int) + prev_c
        ensures r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        let n = IntBits::<BITS>::nlimbs();
        let ti = n - 1;
        let src = ti - ls;
        let k_top = (BITS % 64) as u64;
        let a = self.limbs[src];
        let top_r = r.limbs[ti] as int;
        width_pow2_split(BITS as int);
        pow2_pos(BITS as int);
        pow2_pos(amount as int);
        r.uval_bounds();
        self.uval_bounds();
        mul_le_nn(0, self.uval(), 0, pow_int(2, amount as int));
        r.limbs_val_step(ti);
        self.limbs_val_step(src);
        self.limbs_val_split(src + 1);
        let s_hi = self.limbs_val_hi(src + 1);
        assert n == BITS / 64 + 1 && ti == BITS / 64 by {};
        assert amount as int == ls as int * 64 + bs as int && ti as int == BITS as int / 64 && k_top as int == BITS as int % 64 by {};
        assert base64(ti as int) * pow_int(2, k_top as int) == pow_int(2, BITS as int) by {};
        assert (src + 1) as int == ti as int - ls as int + 1 && src as int == ti as int - ls as int by {};
        IntBits::<BITS>::shl_odd_alg(
            r.limbs_val(ti),
            top_r,
            top_q,
            hi_drop,
            self.limbs_val(src),
            a as int,
            prev_c,
            s_hi,
            ti as int,
            ls as int,
            bs as int,
            k_top as int,
        );
        let q = top_q + hi_drop * pow_int(2, 64 - k_top as int) + s_hi * (pow_int(2, 64 - k_top as int) * pow_int(
            2,
            bs as int,
        ));
        assert r.uval() == r.limbs_val(ti) + top_r * base64(ti as int) by {};
        assert self.limbs_val(src + 1) == self.limbs_val(src) + a as int * base64(src as int) by {};
        assert self.uval() == self.limbs_val(src) + a as int * base64(src as int) + s_hi * base64((src + 1) as int) by {};

        assert base64(src as int) == base64(ti as int - ls as int) && base64((src + 1) as int) == base64(
            ti as int - ls as int + 1,
        ) by {};
        assert pow_int(2, amount as int) == pow_int(2, ls as int * 64 + bs as int) by {};
        mul_eq_r(
            self.uval(),
            self.limbs_val(src) + a as int * base64(ti as int - ls as int) + s_hi * base64(ti as int - ls as int + 1),
            pow_int(2, amount as int),
        );
        mul_eq_r(base64(ti as int) * pow_int(2, k_top as int), pow_int(2, BITS as int), q);
        assert self.uval() * pow_int(2, amount as int) == q * pow_int(2, BITS as int) + r.uval() by {};
        div_mod_unique(self.uval() * pow_int(2, amount as int), pow_int(2, BITS as int), q, r.uval());
    }

    lemma shl_finish_any(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize, limb_shift: usize, bit_shift: usize)
        requires self.valid() && r.valid() && amount < BITS && limb_shift == amount / 64 && bit_shift == amount % 64
        requires BITS % 64 == 0 ==> r.limbs_val(IntBits::<BITS>::nlimbs()) + self.shl_carry(
            IntBits::<BITS>::nlimbs(),
            limb_shift,
            bit_shift,
        ) * base64(IntBits::<BITS>::nlimbs() as int) == self.limbs_val(IntBits::<BITS>::nlimbs() - limb_shift) * pow_int(
            2,
            amount as int,
        )
        requires BITS % 64 != 0 ==> r.limbs_val(IntBits::<BITS>::nlimbs() - 1) + self.shl_carry(
            IntBits::<BITS>::nlimbs() - 1,
            limb_shift,
            bit_shift,
        ) * base64((IntBits::<BITS>::nlimbs() - 1) as int) == self.limbs_val(IntBits::<BITS>::nlimbs() - 1 - limb_shift) * pow_int(
            2,
            amount as int,
        )
        requires BITS % 64 != 0 ==> r.limbs[IntBits::<BITS>::nlimbs() - 1] == (if bit_shift != 0 && IntBits::<BITS>::nlimbs() - 1 > limb_shift {
            self.limbs[IntBits::<BITS>::nlimbs() - 1 - limb_shift] << bit_shift as u64 | self.limbs[IntBits::<BITS>::nlimbs() - 1 - limb_shift - 1] >> (64 - bit_shift) as u64
        } else {
            self.limbs[IntBits::<BITS>::nlimbs() - 1 - limb_shift] << bit_shift as u64
        } & IntBits::<BITS>::top_mask())
        ensures r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        if BITS % 64 == 0 {
            self.shl_finish_even(r, amount, limb_shift, bit_shift);
        } else {
            let ti = IntBits::<BITS>::nlimbs() - 1;
            let src = ti - limb_shift;
            let k_top = (BITS % 64) as u64;
            let a = self.limbs[src];
            let prev_limb = if src > 0 {
                self.limbs[src - 1]
            } else {
                0u64
            };
            let v_unmasked = if bit_shift != 0 && src > 0 {
                a << bit_shift as u64 | prev_limb >> (64 - bit_shift) as u64
            } else {
                a << bit_shift as u64
            };
            assert IntBits::<BITS>::top_mask() == (1u64 << k_top) - 1 by {};
            IntBits::<BITS>::shl_odd_top_bv(a, prev_limb, src > 0, k_top, bit_shift, v_unmasked, r.limbs[ti]);
            let top_q = (v_unmasked >> k_top) as int;
            let hi_drop: int = if bit_shift != 0 {
                (a >> (64 - bit_shift) as u64) as int
            } else {
                0
            };

            assert self.shl_carry(ti, limb_shift, bit_shift) == if bit_shift != 0 && src > 0 {
                (prev_limb >> (64 - bit_shift) as u64) as int
            } else {
                0
            } by {};
            self.shl_finish_odd(
                r,
                amount,
                limb_shift,
                bit_shift,
                self.shl_carry(ti, limb_shift, bit_shift),
                top_q,
                hi_drop,
            );
        }
    }

    lemma shl_loop_step(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        i: usize,
        limb_shift: usize,
        bit_shift: usize,
        amount: usize,
        v: u64,
    )
        requires self.valid() && prev_r.valid() && r.valid() && amount < BITS && limb_shift == amount / 64 && bit_shift == amount % 64
        requires limb_shift <= i && i < IntBits::<BITS>::nlimbs()
        requires prev_r.limbs_val(i) + self.shl_carry(i, limb_shift, bit_shift) * base64(i as int) == self.limbs_val(
            i - limb_shift,
        ) * pow_int(2, amount as int)
        requires v == if bit_shift != 0 && i > limb_shift {
            self.limbs[i - limb_shift] << bit_shift as u64 | self.limbs[i - limb_shift - 1] >> (64 - bit_shift) as u64
        } else {
            self.limbs[i - limb_shift] << bit_shift as u64
        }
        requires r.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            v & IntBits::<BITS>::top_mask()
        } else {
            v
        }
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        ensures i + 1 < IntBits::<BITS>::nlimbs() || BITS % 64 == 0 ==> r.limbs_val(i + 1) + self.shl_carry(
            i + 1,
            limb_shift,
            bit_shift,
        ) * base64((i + 1) as int) == self.limbs_val(i + 1 - limb_shift) * pow_int(2, amount as int)
        ensures i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 ==> r.limbs_val(IntBits::<BITS>::nlimbs() - 1) + self.shl_carry(
            IntBits::<BITS>::nlimbs() - 1,
            limb_shift,
            bit_shift,
        ) * base64((IntBits::<BITS>::nlimbs() - 1) as int) == self.limbs_val(IntBits::<BITS>::nlimbs() - 1 - limb_shift) * pow_int(
            2,
            amount as int,
        )
    {
        r.limbs_val_unchanged(prev_r, i, i);
        if i + 1 < IntBits::<BITS>::nlimbs() || BITS % 64 == 0 {
            assert amount == limb_shift * 64 + bit_shift && amount as int == (limb_shift * 64 + bit_shift) as int by {};
            self.shl_step_bv(r, i, limb_shift, bit_shift);
            self.shl_step_full(
                r,
                i,
                limb_shift,
                bit_shift,
                self.shl_carry(i, limb_shift, bit_shift),
                self.shl_carry(i + 1, limb_shift, bit_shift),
            );
        }
    }

    @inline
    const fn shl_128(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires BITS == 128 && self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let mut r = IntBits::<BITS>::zero();
        if amount >= 128 {
            r.limbs_val_2();
            assert r.limbs[0] == 0 && unsafe r.limbs[1] == 0 && r.uval() == 0 by {};
            return r;
        }
        // Within the limbs or across them, no loop: what a C compiler makes of a 128-bit shift. The
        // low limb's bits that cross take two shifts, so a shift by 0 moves none (`~s` wraps to
        // `63 - s`).
        let lo = unsafe self.limbs[0];
        let s = (amount % 64) as u64;
        if amount >= 64 {
            unsafe r.limbs[0] = 0u64;
            unsafe r.limbs[1] = lo << s;
            self.shl_128_hi_ok(&r, amount);
            return r;
        }
        unsafe r.limbs[0] = lo << s;
        unsafe r.limbs[1] = unsafe self.limbs[1] << s | (lo >> 1).wrapping_shr(~(s as u32));
        self.shl_128_lo_ok(&r, s);
        return r;
    }

    @inline
    const fn shl_whole(self: &IntBits<BITS>, amount: usize, limb_shift: usize) IntBits<BITS>
        requires self.valid() && amount < BITS && limb_shift == amount / 64 && amount % 64 == 0
        ensures |r| r.valid() && r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        assert n == IntBits::<BITS>::nlimbs() && r.limbs_val(limb_shift) == 0 && self.limbs_val(0) == 0 by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
            r.limbs_val_zero_range(limb_shift);
        };
        for i in limb_shift..n
            invariant n == IntBits::<BITS>::nlimbs() && limb_shift <= i && i <= n && r.valid()
            invariant i < n || BITS % 64 == 0 ==> r.limbs_val(i) == self.limbs_val(i - limb_shift) * pow_int(
                2,
                amount as int,
            )
            invariant i == n && BITS % 64 != 0 ==> r.limbs_val(n - 1) == self.limbs_val(n - 1 - limb_shift) * pow_int(
                2,
                amount as int,
            )
            invariant i == n && BITS % 64 != 0 ==> r.limbs[n - 1] == (self.limbs[n - 1 - limb_shift] & IntBits::<BITS>::top_mask())
        {
            let src = i - limb_shift;
            let v = unsafe self.limbs[src];
            ghost let prev_r = r;
            r.set(i, v);

            assert i + 1 < n || BITS % 64 == 0 ==> r.limbs_val(i + 1) == self.limbs_val(i + 1 - limb_shift) * pow_int(
                2,
                amount as int,
            ) by {
                r.limbs_val_unchanged(&prev_r, i, i);
                if i + 1 < n || BITS % 64 == 0 {
                    r.limbs_val_step(i);
                    self.limbs_val_step(src);
                    base64_add(src as int, limb_shift as int);
                    base64_eq_pow2(limb_shift as int);
                    mul_eq_r(
                        self.limbs_val(src + 1),
                        self.limbs_val(src) + v as int * base64(src as int),
                        pow_int(2, amount as int),
                    );
                    mul_assoc(v as int, base64(src as int), base64(limb_shift as int));
                    mul_eq_r(pow_int(2, amount as int), base64(limb_shift as int), v as int * base64(src as int));
                    mul_eq_r(base64(i as int), base64(src as int) * base64(limb_shift as int), v as int);
                }
            };
        }
        assert self.shl_carry(n, limb_shift, 0) == 0 && self.shl_carry(n - 1, limb_shift, 0) == 0 by {};
        if BITS % 64 != 0 {
            shl_zero(self.limbs[n - 1 - limb_shift]);
        }
        self.shl_finish_any(&r, amount, limb_shift, 0);
        return r;
    }

    @inline
    const fn shl_bits(self: &IntBits<BITS>, amount: usize, limb_shift: usize, bit_shift: usize) IntBits<BITS>
        requires self.valid() && amount < BITS && limb_shift == amount / 64 && bit_shift == amount % 64 && 1 <= bit_shift && bit_shift < 64
        ensures |r| r.valid() && r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        assert n == IntBits::<BITS>::nlimbs() && r.limbs_val(limb_shift) == 0 && self.limbs_val(0) == 0 && amount == limb_shift * 64 + bit_shift by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
            r.limbs_val_zero_range(limb_shift);
        };
        for i in limb_shift..n
            invariant n == IntBits::<BITS>::nlimbs() && limb_shift <= i && i <= n && r.valid()
            invariant i < n || BITS % 64 == 0 ==> r.limbs_val(i) + self.shl_carry(i, limb_shift, bit_shift) * base64(
                i as int,
            ) == self.limbs_val(i - limb_shift) * pow_int(2, amount as int)
            invariant i == n && BITS % 64 != 0 ==> r.limbs_val(n - 1) + self.shl_carry(n - 1, limb_shift, bit_shift) * base64(
                (n - 1) as int,
            ) == self.limbs_val(n - 1 - limb_shift) * pow_int(2, amount as int)
            invariant i == n && BITS % 64 != 0 ==> r.limbs[n - 1] == (if n - 1 > limb_shift {
                self.limbs[n - 1 - limb_shift] << bit_shift as u64 | self.limbs[n - 1 - limb_shift - 1] >> (64 - bit_shift) as u64
            } else {
                self.limbs[n - 1 - limb_shift] << bit_shift as u64
            } & IntBits::<BITS>::top_mask())
        {
            let src = i - limb_shift;
            let mut v = unsafe self.limbs[src] << bit_shift as u64;
            if src > 0 {
                v = v | unsafe self.limbs[src - 1] >> (64 - bit_shift) as u64;
            }
            ghost let prev_r = r;
            r.set(i, v);
            self.shl_loop_step(&r, &prev_r, i, limb_shift, bit_shift, amount, v);
        }
        self.shl_finish_any(&r, amount, limb_shift, bit_shift);
        return r;
    }

    // Left shift; bits shifted past the top are discarded, as they are for the built-in types.
    const fn shl(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() * pow_int(2, amount as int) % pow_int(2, BITS as int)
    {
        if BITS == 128 {
            return self.shl_128(amount);
        }
        if amount >= BITS {
            return IntBits::<BITS>::zero();
        }
        let limb_shift = amount / 64;
        let bit_shift = amount % 64;
        if bit_shift == 0 {
            return self.shl_whole(amount, limb_shift);
        }
        return self.shl_bits(amount, limb_shift, bit_shift);
    }

    spec fn shr_low(self: &IntBits<BITS>, j: usize, bs: usize) int {
        return if j < IntBits::<BITS>::nlimbs() && bs > 0 && bs < 64 {
            (self.limbs[j] & (1u64 << bs as u64) - 1) as int
        } else {
            0
        };
    }

    lemma shr_limb_ident_hi(a: u64, next: u64, s: u64, hi: u64, ri: u64, mask: u64, r_next: u64)
        requires 1 <= s && s < 64 && mask == (1u64 << s) - 1
        requires (hi == next << 64 - s || next == 0u64 && hi == 0u64) && ri == (a >> s | hi)
        requires r_next == (next & mask) || next == 0u64 && r_next == 0u64
        ensures ri as int * pow_int(2, s as int) + (a & mask) as int == a as int + r_next as int * b64()
    {
        if next == 0u64 {
            zero_shl(64 - s);
            zero_band(mask);
        }
        IntBits::<BITS>::shr_limb_ident(a, next, s);
    }

    lemma shr_limb_ident(a: u64, next: u64, s: u64)
        requires 1 <= s && s < 64
        ensures (a >> s | next << 64 - s) as int * pow_int(2, s as int) + (a & (1u64 << s) - 1) as int == a as int + (next & (1u64 << s) - 1) as int * b64()
    {
        let mask = (1u64 << s) - 1;
        let lo_a = a & mask;
        let lo_n = next & mask;
        let hi_a = a >> s;
        let hi_n = next >> s;
        let ps = pow_int(2, s as int);
        let pr = pow_int(2, (64 - s) as int);
        mask_pow2_mod(a, s);
        mask_pow2_mod(next, s);
        shl_u64_split(next, 64 - s);
        pow2_64();
        pow2_add(s as int, (64 - s) as int);
        assert ps * pr == b64() && a as int == lo_a as int + hi_a as int * ps && next as int == lo_n as int + hi_n as int * ps by {};
        assert (next << 64 - s) as int == lo_n as int * pr by {
            mul_eq_r(next as int, lo_n as int + hi_n as int * ps, pr);
            assert (lo_n as int + hi_n as int * ps) * pr == lo_n as int * pr + hi_n as int * ps * pr by {};
            mul_assoc(hi_n as int, ps, pr);
            mul_eq_r(ps * pr, b64(), hi_n as int);
        };
        assert hi_a as int < pr by {
            if hi_a as int >= pr {
                mul_le_nn(pr, hi_a as int, ps, ps);
                assert a as int >= b64() by {};
            }
        };
        or_shl_add(next, 64 - s, hi_a);
        assert (a >> s | next << 64 - s) == (next << 64 - s | hi_a) by {};
        assert (a >> s | next << 64 - s) as int == lo_n as int * pr + hi_a as int by {};
        mul_eq_r((a >> s | next << 64 - s) as int, lo_n as int * pr + hi_a as int, ps);
        assert (lo_n as int * pr + hi_a as int) * ps == lo_n as int * pr * ps + hi_a as int * ps by {};
        mul_assoc(lo_n as int, pr, ps);
        assert pr * ps == b64() by {};
        mul_eq_r(pr * ps, b64(), lo_n as int);
    }

    lemma shr_step_int(
        r_lo: int,
        r_limb: int,
        rem_lo: int,
        s_lo: int,
        a: int,
        lo_a: int,
        lo_next: int,
        i: int,
        ls: int,
        bs: int,
    )
        requires 0 <= i && 0 <= ls && 0 <= bs && bs < 64
        requires r_lo * pow_int(2, ls * 64 + bs) + rem_lo == s_lo + lo_a * base64(i + ls)
        requires r_limb * pow_int(2, bs) + lo_a == a + lo_next * b64()
        ensures (r_lo + r_limb * base64(i)) * pow_int(2, ls * 64 + bs) + rem_lo == s_lo + a * base64(i + ls) + lo_next * base64(
            i + ls + 1,
        )
    {
        let src = i + ls;
        base64_add(i, ls);
        base64_eq_pow2(ls);
        pow2_add(64 * ls, bs);
        let bi = base64(i);
        let bls = base64(ls);
        let bsrc = base64(src);
        let ps = pow_int(2, bs);
        let pa = pow_int(2, ls * 64 + bs);
        assert bsrc == bi * bls && base64(src + 1) == b64() * bsrc && pa == bls * ps by {};
        mul_eq_r(r_limb * ps + lo_a, a + lo_next * b64(), bsrc);
        assert (r_limb * ps + lo_a) * bsrc == r_limb * ps * bsrc + lo_a * bsrc by {};
        assert (a + lo_next * b64()) * bsrc == a * bsrc + lo_next * b64() * bsrc by {};
        mul_assoc(lo_next, b64(), bsrc);
        mul_eq_r(b64() * bsrc, base64(src + 1), lo_next);
        mul_eq_r(bsrc, bi * bls, r_limb * ps);
        mul_assoc(r_limb, ps, bi * bls);
        assert r_limb * ps * (bi * bls) == r_limb * bi * (bls * ps) by {
            mul_swap2(r_limb, ps, bi, bls);
            assert ps * bls == bls * ps by {};
            mul_eq_r(ps * bls, bls * ps, r_limb * bi);
        };
        mul_eq_r(bls * ps, pa, r_limb * bi);
        assert (r_lo + r_limb * bi) * pa == r_lo * pa + r_limb * bi * pa by {};
    }

    lemma shr_step_bv(a: u64, next_limb: u64, has_next: bool, bs: usize, v: u64)
        requires bs < 64
        requires v == if bs != 0 && has_next {
            a >> bs as u64 | next_limb << (64 - bs) as u64
        } else {
            a >> bs as u64
        }
        ensures bs == 0 ==> v as int * pow_int(2, bs as int) == a as int
        ensures bs != 0 && has_next ==> v as int * pow_int(2, bs as int) + (a & (1u64 << bs as u64) - 1) as int == a as int + (next_limb & (1u64 << bs as u64) - 1) as int * b64()
        ensures bs != 0 && !has_next ==> v as int * pow_int(2, bs as int) + (a & (1u64 << bs as u64) - 1) as int == a as int
    {
        if bs == 0 {
            assert a >> 0u64 == a && pow_int(2, 0) == 1 && v == a by {};
        } else {
            let s = bs as u64;
            assert (64 - bs) as u64 == 64 - s && s as int == bs as int by {};
            let nxt: u64 = if has_next {
                next_limb
            } else {
                0u64
            };
            IntBits::<BITS>::shr_limb_ident(a, nxt, s);
            if has_next {
                assert v == (a >> s | nxt << 64 - s) by {};
            } else {
                assert 0u64 << 64 - s == 0u64 && (a >> s | 0u64) == a >> s && (0u64 & (1u64 << s) - 1) == 0u64 && v == (a >> s | nxt << 64 - s) by {};
            }
        }
    }

    lemma shr_128_hi_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize)
        requires BITS == 128 && self.valid() && r.valid() && 64 <= amount && amount < 128
        requires r.limbs[0] == self.limbs[1] >> (amount % 64) as u64 && r.limbs[1] == 0
        ensures r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let lo = self.limbs[0];
        let hi = self.limbs[1];
        let s = (amount % 64) as u64;
        r.limbs_val_2();
        self.limbs_val_2();
        self.uval_bounds();
        base64_small();
        pow2_64();
        pow2_add(64, s as int);
        if s == 0 {
            assert hi >> 0u64 == hi && pow_int(2, 0) == 1 && pow_int(2, amount as int) == b64() by {};
            assert self.uval() == r.uval() * b64() + lo as int by {};
            div_mod_unique(self.uval(), b64(), r.uval(), lo as int);
        } else {
            let ps = pow_int(2, s as int);
            mask_pow2_mod(hi, s);
            let hlo = (hi & (1u64 << s) - 1) as int;
            let rem = lo as int + hlo * b64();
            let pa = pow_int(2, amount as int);
            assert amount as int == 64 + s as int && r.uval() == (hi >> s) as int && self.uval() == lo as int + hi as int * b64() by {};
            mul_eq_r(pow_int(2, 64), b64(), ps);
            mul_eq_r(r.uval(), (hi >> s) as int, ps);
            assert pa == b64() * ps && hi as int == hlo + r.uval() * ps by {};
            mul_eq_r(hi as int, hlo + r.uval() * ps, b64());
            assert (hlo + r.uval() * ps) * b64() == hlo * b64() + r.uval() * ps * b64() by {};
            mul_assoc(r.uval(), ps, b64());
            assert ps * b64() == pa by {};
            mul_eq_r(ps * b64(), pa, r.uval());
            assert self.uval() == r.uval() * pa + rem by {};
            assert hlo <= ps - 1 && lo as int < b64() by {};
            mul_le_nn(hlo, ps - 1, b64(), b64());
            assert (ps - 1) * b64() == ps * b64() - b64() && ps * b64() == pa && 0 <= rem && rem < pa by {};
            div_mod_unique(self.uval(), pa, r.uval(), rem);
        }
    }

    lemma shr_128_lo_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize)
        requires BITS == 128 && self.valid() && r.valid() && amount < 64
        requires r.limbs[0] == (self.limbs[0] >> (amount % 64) as u64 | self.limbs[1] << 1 << (~((amount % 64) as u32) & 63u32) as u64)
        requires r.limbs[1] == self.limbs[1] >> (amount % 64) as u64
        ensures r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let lo = self.limbs[0];
        let hi = self.limbs[1];
        let s = (amount % 64) as u64;
        r.limbs_val_2();
        self.limbs_val_2();
        self.uval_bounds();
        base64_small();
        shl_wrap_not(hi, s);
        if s == 0 {
            u64_shr0(lo);
            u64_shr0(hi);
            u64_or0(lo);
            assert pow_int(2, 0) == 1 && pow_int(2, amount as int) == 1 by {};
            assert r.uval() == self.uval() by {};
            div_mod_unique(self.uval(), 1, r.uval(), 0);
        } else {
            let ps = pow_int(2, s as int);
            let rem = (lo & (1u64 << s) - 1) as int;
            let hlo = (hi & (1u64 << s) - 1) as int;
            mask_pow2_mod(lo, s);
            mask_pow2_mod(hi, s);
            IntBits::<BITS>::shr_limb_ident(lo, hi, s);
            assert pow_int(2, amount as int) == ps by {};
            assert r.limbs[0] as int * ps + rem == lo as int + hlo * b64() by {};
            assert hi as int == hlo + r.limbs[1] as int * ps by {};
            mul_eq_r(hi as int, hlo + r.limbs[1] as int * ps, b64());
            assert (hlo + r.limbs[1] as int * ps) * b64() == hlo * b64() + r.limbs[1] as int * ps * b64() by {};
            mul_assoc(r.limbs[1] as int, ps, b64());
            mul_assoc(r.limbs[1] as int, b64(), ps);
            assert ps * b64() == b64() * ps by {};
            mul_eq_r(ps * b64(), b64() * ps, r.limbs[1] as int);
            assert r.uval() * ps == r.limbs[0] as int * ps + r.limbs[1] as int * b64() * ps by {};
            assert self.uval() == r.uval() * ps + rem && 0 <= rem && rem < ps by {};
            div_mod_unique(self.uval(), ps, r.uval(), rem);
        }
    }

    lemma shr_rem_bound(self: &IntBits<BITS>, ls: usize, bs: usize)
        requires ls < IntBits::<BITS>::nlimbs() && bs < 64
        ensures 0 <= self.limbs_val(ls) + self.shr_low(ls, bs) * base64(ls as int)
        ensures self.limbs_val(ls) + self.shr_low(ls, bs) * base64(ls as int) < pow_int(2, (ls * 64 + bs) as int)
    {
        self.limbs_val_bounds(ls);
        base64_pos(ls as int);
        base64_eq_pow2(ls as int);
        pow2_add(64 * ls as int, bs as int);
        let bls = base64(ls as int);
        let ps = pow_int(2, bs as int);
        if bs == 0 {
            assert pow_int(2, 0) == 1 && self.shr_low(ls, bs) == 0 && pow_int(2, (ls * 64 + bs) as int) == bls by {};
        } else {
            let s = bs as u64;
            mask_pow2_mod(self.limbs[ls], s);
            let lo = self.shr_low(ls, bs);
            assert 0 <= lo && lo <= ps - 1 && pow_int(2, (ls * 64 + bs) as int) == bls * ps by {};
            mul_le_nn(0, lo, 0, bls);
            mul_le_nn(lo, ps - 1, bls, bls);
            assert (ps - 1) * bls == ps * bls - bls && ps * bls == bls * ps by {};
        }
    }

    lemma shr_finish(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        amount: usize,
        ls: usize,
        bs: usize,
        lim: usize,
        rem_lo: int,
    )
        requires self.valid() && r.valid() && amount < BITS && ls == amount / 64 && bs == amount % 64 && lim == IntBits::<
            BITS
        >::nlimbs() - ls
        requires r.uval() == r.limbs_val(lim)
        requires rem_lo == self.limbs_val(ls) + self.shr_low(ls, bs) * base64(ls as int)
        requires r.limbs_val(lim) * pow_int(2, amount as int) + rem_lo == self.limbs_val(lim + ls) + self.shr_low(
            lim + ls,
            bs,
        ) * base64((lim + ls) as int)
        ensures r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let n = IntBits::<BITS>::nlimbs();
        self.uval_bounds();
        self.shr_rem_bound(ls, bs);
        pow2_pos(amount as int);
        assert lim + ls == n && ls * 64 + bs == amount && self.shr_low(n, bs) == 0 && self.shr_low(lim + ls, bs) == 0 by {};
        assert self.shr_low(lim + ls, bs) * base64((lim + ls) as int) == 0 && self.limbs_val(lim + ls) == self.uval() by {};
        mul_eq_r(r.uval(), r.limbs_val(lim), pow_int(2, amount as int));

        assert self.uval() == r.uval() * pow_int(2, amount as int) + rem_lo && 0 <= rem_lo && rem_lo < pow_int(
            2,
            amount as int,
        ) by {};
        div_mod_unique(self.uval(), pow_int(2, amount as int), r.uval(), rem_lo);
    }

    lemma shr_step_apply(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        ls: usize,
        bs: usize,
        amount: usize,
        rem_lo: int,
    )
        requires self.valid() && bs < 64 && amount < BITS && ls == amount / 64 && bs == amount % 64 && i < IntBits::<
            BITS
        >::nlimbs() && i + ls < IntBits::<BITS>::nlimbs()
        requires r.limbs_val(i) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + ls) + self.shr_low(
            i + ls,
            bs,
        ) * base64((i + ls) as int)
        requires r.limbs[i] as int * pow_int(2, bs as int) + self.shr_low(i + ls, bs) == self.limbs[i + ls] as int + self.shr_low(
            i + ls + 1,
            bs,
        ) * b64()
        ensures r.limbs_val(i + 1) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + 1 + ls) + self.shr_low(
            i + 1 + ls,
            bs,
        ) * base64((i + 1 + ls) as int)
    {
        let src = i + ls;
        r.limbs_val_step(i);
        self.limbs_val_step(src);
        assert (i + ls) as int == i as int + ls as int && (src + 1) as int == i as int + ls as int + 1 && amount as int == ls as int * 64 + bs as int by {};

        assert pow_int(2, amount as int) == pow_int(2, ls as int * 64 + bs as int) && base64((i + ls) as int) == base64(
            i as int + ls as int,
        ) by {};
        IntBits::<BITS>::shr_step_int(
            r.limbs_val(i),
            r.limbs[i] as int,
            rem_lo,
            self.limbs_val(src),
            self.limbs[src] as int,
            self.shr_low(src, bs),
            self.shr_low(src + 1, bs),
            i as int,
            ls as int,
            bs as int,
        );

        assert r.limbs_val(i + 1) == r.limbs_val(i) + r.limbs[i] as int * base64(i as int) && self.limbs_val(src + 1) == self.limbs_val(
            src,
        ) + self.limbs[src] as int * base64(src as int) by {};
        assert i + 1 + ls == src + 1 && base64((src + 1) as int) == base64(i as int + ls as int + 1) by {};
        mul_eq_r(r.limbs_val(i + 1), r.limbs_val(i) + r.limbs[i] as int * base64(i as int), pow_int(2, amount as int));
        mul_eq_r(
            pow_int(2, amount as int),
            pow_int(2, ls as int * 64 + bs as int),
            r.limbs_val(i) + r.limbs[i] as int * base64(i as int),
        );
        mul_eq_r(base64((src + 1) as int), base64(i as int + ls as int + 1), self.shr_low(src + 1, bs));
        assert self.limbs_val(i + 1 + ls) == self.limbs_val(src) + self.limbs[src] as int * base64(i as int + ls as int) by {};
    }

    lemma mask_lt_pow2_eq(v: u64, k: u64)
        requires 1 <= k && k < 64 && v as int < pow_int(2, k as int)
        ensures (v & (1u64 << k) - 1) == v
    {
        mask_pow2_mod(v, k);
        pow2_pos(k as int);
        if v >> k != 0u64 {
            mul_le_nn(1, (v >> k) as int, pow_int(2, k as int), pow_int(2, k as int));
        }
    }

    lemma shr_top_valid(
        self: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        ls: usize,
        bs: usize,
        v: u64,
    )
        requires self.valid() && prev_r.valid() && bs < 64 && i < IntBits::<BITS>::nlimbs() && ls < IntBits::<BITS>::nlimbs() && i + ls < IntBits::<
            BITS
        >::nlimbs()
        requires i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 ==> v == self.limbs[i + ls] >> bs as u64
        requires r.limbs[i] == v && forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        ensures r.valid()
    {
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        let n = IntBits::<BITS>::nlimbs();
        if BITS % 64 != 0 {
            if i + 1 == n {
                self.valid_top();

                assert i == BITS / 64 && ls == 0 && i + ls == BITS / 64 && v == self.limbs[BITS / 64] >> bs as u64 && v <= self.limbs[BITS / 64] && r.limbs[BITS / 64] as int < pow_int(
                    2,
                    (BITS % 64) as int,
                ) by {};
            } else {
                assert BITS / 64 < n && i != BITS / 64 && r.limbs[BITS / 64] == prev_r.limbs[BITS / 64] by {};
            }
        }
    }

    lemma shr_loop_bv(self: &IntBits<BITS>, i: usize, ls: usize, bs: usize, v: u64)
        requires bs < 64 && i < IntBits::<BITS>::nlimbs() && ls < IntBits::<BITS>::nlimbs() && i + ls < IntBits::<BITS>::nlimbs()
        requires v == if bs != 0 && i + ls + 1 < IntBits::<BITS>::nlimbs() {
            self.limbs[i + ls] >> bs as u64 | self.limbs[i + ls + 1] << (64 - bs) as u64
        } else {
            self.limbs[i + ls] >> bs as u64
        }
        ensures v as int * pow_int(2, bs as int) + self.shr_low(i + ls, bs) == self.limbs[i + ls] as int + self.shr_low(
            i + 1 + ls,
            bs,
        ) * b64()
    {
        let n = IntBits::<BITS>::nlimbs();
        let src = i + ls;
        let next_l = if src + 1 < n {
            self.limbs[src + 1]
        } else {
            0u64
        };
        IntBits::<BITS>::shr_step_bv(self.limbs[src], next_l, src + 1 < n, bs, v);
        if bs == 0 {
            assert self.shr_low(src, bs) == 0 && self.shr_low(src + 1, bs) == 0 by {};
            mul_eq_r(self.shr_low(src + 1, bs), 0, b64());
        } else if src + 1 < n {
            let lo_cur = (self.limbs[src] & (1u64 << bs as u64) - 1) as int;
            let lo_nxt = (next_l & (1u64 << bs as u64) - 1) as int;
            assert self.shr_low(src, bs) == lo_cur && self.shr_low(src + 1, bs) == lo_nxt by {};
            mul_eq_r(self.shr_low(src + 1, bs), lo_nxt, b64());
        } else {
            let lo_cur = (self.limbs[src] & (1u64 << bs as u64) - 1) as int;
            assert self.shr_low(src, bs) == lo_cur && self.shr_low(src + 1, bs) == 0 by {};
            mul_eq_r(self.shr_low(src + 1, bs), 0, b64());
        }
    }

    lemma shr_loop_step(
        self: &IntBits<BITS>,
        prev_r: &IntBits<BITS>,
        r: &IntBits<BITS>,
        i: usize,
        ls: usize,
        bs: usize,
        amount: usize,
        rem_lo: int,
        v: u64,
    )
        requires self.valid() && prev_r.valid() && r.valid() && bs < 64 && amount < BITS && ls == amount / 64 && bs == amount % 64
        requires i < IntBits::<BITS>::nlimbs() && ls < IntBits::<BITS>::nlimbs() && i + ls < IntBits::<BITS>::nlimbs()
        requires prev_r.uval() == prev_r.limbs_val(i)
        requires prev_r.limbs_val(i) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + ls) + self.shr_low(
            i + ls,
            bs,
        ) * base64((i + ls) as int)
        requires r.limbs[i] == v && v as int * pow_int(2, bs as int) + self.shr_low(i + ls, bs) == self.limbs[i + ls] as int + self.shr_low(
            i + 1 + ls,
            bs,
        ) * b64()
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == i || r.limbs[j] == prev_r.limbs[j] }
        ensures r.uval() == r.limbs_val(i + 1)
        ensures r.limbs_val(i + 1) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + 1 + ls) + self.shr_low(
            i + 1 + ls,
            bs,
        ) * base64((i + 1 + ls) as int)
    {
        prev_r.limbs_val_eq_uval_limb_zero(i);
        r.limbs_val_unchanged(prev_r, i, i);
        r.limbs_val_update(prev_r, i);
        r.limbs_val_step(i);
        mul_eq_r(r.limbs[i] as int, v as int, pow_int(2, bs as int));
        self.shr_step_apply(r, i, ls, bs, amount, rem_lo);
    }

    @inline
    const fn shr_logical_128(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires BITS == 128 && self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let mut r = IntBits::<BITS>::zero();
        if amount >= 128 {
            r.limbs_val_2();
            assert r.limbs[0] == 0 && unsafe r.limbs[1] == 0 && r.uval() == 0 by {};
            return r;
        }
        let hi = unsafe self.limbs[1];
        let s = (amount % 64) as u64;
        if amount >= 64 {
            unsafe r.limbs[0] = hi >> s;
            unsafe r.limbs[1] = 0u64;
            self.shr_128_hi_ok(&r, amount);
            return r;
        }
        unsafe r.limbs[0] = unsafe self.limbs[0] >> s | (hi << 1).wrapping_shl(~(s as u32));
        unsafe r.limbs[1] = hi >> s;
        self.shr_128_lo_ok(&r, amount);
        return r;
    }

    @inline
    const fn shr_logical_whole(self: &IntBits<BITS>, amount: usize, limb_shift: usize) IntBits<BITS>
        requires self.valid() && amount < BITS && limb_shift == amount / 64 && amount % 64 == 0
        ensures |r| r.valid() && r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        let lim = n - limb_shift;
        ghost let rem_lo = self.limbs_val(limb_shift);
        assert r.limbs_val(0) == 0 && n == IntBits::<BITS>::nlimbs() by {
            IntBits::<BITS>::bits_width_ok();
            nlimbs_split(BITS);
        };
        for i in 0..lim
            invariant n == IntBits::<BITS>::nlimbs() && lim == n - limb_shift && 0 <= i && i <= lim && r.valid()
            invariant r.uval() == r.limbs_val(i)
            invariant r.limbs_val(i) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + limb_shift)
        {
            let src = i + limb_shift;
            let v = unsafe self.limbs[src];
            ghost let prev_r = r;
            unsafe r.limbs[i] = v;
            if i + 1 == n && BITS % 64 != 0 {
                shr_zero(v);
            }
            self.shr_top_valid(&prev_r, &r, i, limb_shift, 0, v);
            pow2_1();
            assert self.shr_low(src, 0) == 0 && self.shr_low(src + 1, 0) == 0 by {};
            self.shr_loop_step(&prev_r, &r, i, limb_shift, 0, amount, rem_lo, v);
        }
        assert self.shr_low(lim + limb_shift, 0) == 0 by {};
        self.shr_finish(&r, amount, limb_shift, 0, lim, rem_lo);
        return r;
    }

    @inline
    const fn shr_logical_bits(self: &IntBits<BITS>, amount: usize, limb_shift: usize, bit_shift: usize) IntBits<BITS>
        requires self.valid() && amount < BITS && limb_shift == amount / 64 && bit_shift == amount % 64 && 1 <= bit_shift && bit_shift < 64
        ensures |r| r.valid() && r.uval() == self.uval() / pow_int(2, amount as int)
    {
        let mut r = IntBits::<BITS>::zero();
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        let lim = n - limb_shift;
        ghost let rem_lo = self.limbs_val(limb_shift) + self.shr_low(limb_shift, bit_shift) * base64(limb_shift as int);
        assert r.limbs_val(0) == 0 && amount == limb_shift * 64 + bit_shift by {};
        for i in 0..lim
            invariant n == IntBits::<BITS>::nlimbs() && lim == n - limb_shift && 0 <= i && i <= lim && r.valid()
            invariant r.uval() == r.limbs_val(i)
            invariant r.limbs_val(i) * pow_int(2, amount as int) + rem_lo == self.limbs_val(i + limb_shift) + self.shr_low(
                i + limb_shift,
                bit_shift,
            ) * base64((i + limb_shift) as int)
        {
            let src = i + limb_shift;
            let mut v = unsafe self.limbs[src] >> bit_shift as u64;
            if src + 1 < n {
                v = v | unsafe self.limbs[src + 1] << (64 - bit_shift) as u64;
            }
            ghost let prev_r = r;
            unsafe r.limbs[i] = v;
            self.shr_top_valid(&prev_r, &r, i, limb_shift, bit_shift, v);
            self.shr_loop_bv(i, limb_shift, bit_shift, v);
            self.shr_loop_step(&prev_r, &r, i, limb_shift, bit_shift, amount, rem_lo, v);
        }
        self.shr_finish(&r, amount, limb_shift, bit_shift, lim, rem_lo);
        return r;
    }

    // Logical right shift: zeros in at the top, whatever the sign bit says.
    const fn shr_logical(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
        ensures |r| amount >= BITS ==> r.uval() == 0
        ensures |r| amount < BITS ==> r.uval() == self.uval() / pow_int(2, amount as int)
    {
        if BITS == 128 {
            return self.shr_logical_128(amount);
        }
        if amount >= BITS {
            return IntBits::<BITS>::zero();
        }
        let limb_shift = amount / 64;
        let bit_shift = amount % 64;
        if bit_shift == 0 {
            return self.shr_logical_whole(amount, limb_shift);
        }
        return self.shr_logical_bits(amount, limb_shift, bit_shift);
    }

    lemma top_bit_ge_pow2(top: u64, bp: u64)
        requires bp < 64 && (bp < 63 ==> top as int < pow_int(2, (bp + 1) as int))
        ensures (top >> bp & 1u64) != 0 == top as int >= pow_int(2, bp as int)
    {
        let p_bp = pow_int(2, bp as int);
        if bp == 63u64 {
            shl1_eq_pow2(63);
            assert p_bp == 9223372036854775808 && (top >> 63u64 & 1u64) != 0 == top >= 9223372036854775808u64 by {};
        } else if bp == 0u64 {
            assert pow_int(2, 0) == 1 && pow_int(2, 1) == 2 && top <= 1 && top >> 0u64 == top by {};
        } else {
            pow2_add(bp as int, 1);
            assert pow_int(2, 1) == 2 && pow_int(2, (bp + 1) as int) == 2 * p_bp by {};
            mask_pow2_mod(top, bp);
            let q = top >> bp;
            assert q <= 1u64 by {
                if q >= 2u64 {
                    mul_le_nn(2, q as int, p_bp, p_bp);
                }
            };
            assert (q & 1u64) == q && q != 0u64 == top as int >= p_bp by {};
        }
    }

    lemma sval_half_cmp(u_lo: int, top: int, bti: int, p_bp: int, p_half: int)
        requires 0 <= u_lo && u_lo < bti && bti > 0 && p_bp > 0 && p_half == bti * p_bp && top >= 0
        ensures top >= p_bp == u_lo + top * bti >= p_half
    {
        assert bti * p_bp == p_bp * bti by {};
        if top >= p_bp {
            mul_le_nn(p_bp, top, bti, bti);
        } else {
            assert top <= p_bp - 1 by {};
            mul_le_nn(top, p_bp - 1, bti, bti);
            assert (p_bp - 1) * bti == p_bp * bti - bti by {};
        }
    }

    lemma sval_range(self: &IntBits<BITS>)
        requires self.valid()
        ensures -pow_int(2, BITS as int - 1) <= self.sval() && self.sval() < pow_int(2, BITS as int - 1)
        ensures self.sval() < 0 == self.uval() >= pow_int(2, BITS as int - 1)
    {
        self.uval_bounds();
        assert pow_int(2, BITS as int) == 2 * pow_int(2, BITS as int - 1) by {};
    }

    lemma sign_bit_iff_gt1(self: &IntBits<BITS>)
        requires self.valid() && BITS > 1
        ensures (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0 == self.uval() >= pow_int(
            2,
            BITS as int - 1,
        )
    {
        let n = IntBits::<BITS>::nlimbs();
        let ti = (BITS - 1) / 64;
        let bp = ((BITS - 1) % 64) as u64;
        let top = self.limbs[ti];

        assert ti == n - 1 && ti as int == (BITS as int - 1) / 64 && bp as int == (BITS as int - 1) % 64 && (bp < 63u64 ==> top as int < pow_int(
            2,
            (bp + 1) as int,
        )) by {
            let q = BITS / 64;
            let m = BITS % 64;
            assert BITS == q * 64 + m && m < 64 by {};
            if m == 0 {
                div_mod_unique(BITS as int - 1, 64, q as int - 1, 63);
                assert q >= 1 && n == q && ti == q - 1 && bp == 63u64 by {};
            } else {
                div_mod_unique(BITS as int - 1, 64, q as int, m as int - 1);
                assert 1 <= m && (m + 63) / 64 == 1 && n == q + 1 && ti == q && top == self.limbs[BITS / 64] && bp == (m - 1) as u64 by {};

                assert (bp + 1) as int == (BITS % 64) as int && pow_int(2, (bp + 1) as int) == pow_int(
                    2,
                    (BITS % 64) as int,
                ) by {};
            }
        };
        IntBits::<BITS>::top_bit_ge_pow2(top, bp);
        self.limbs_val_step(ti);
        self.limbs_val_bounds(ti);
        width_pow2_split(BITS as int - 1);
        base64_pos((BITS as int - 1) / 64);
        pow2_pos((BITS as int - 1) % 64);
        let p_half = pow_int(2, BITS as int - 1);
        let p_bp = pow_int(2, (BITS as int - 1) % 64);
        let bti = base64((BITS as int - 1) / 64);
        assert ti + 1 == n && base64(ti as int) == bti && pow_int(2, bp as int) == p_bp && p_half == bti * p_bp by {};
        mul_eq_r(base64(ti as int), bti, top as int);
        assert self.uval() == self.limbs_val(ti) + top as int * bti by {};
        IntBits::<BITS>::sval_half_cmp(self.limbs_val(ti), top as int, bti, p_bp, p_half);
    }

    lemma sign_bit_iff(self: &IntBits<BITS>)
        requires self.valid()
        ensures (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0 == self.uval() >= pow_int(
            2,
            BITS as int - 1,
        )
    {
        if BITS == 1 {
            self.limbs_val_step(0);
            self.limbs_val_bounds(0);
            base64_small();
            let top = self.limbs[0];
            assert pow_int(2, 0) == 1 by {};
            assert pow_int(2, 1) == 2 by {};
            assert (BITS - 1) / 64 == 0 && ((BITS - 1) % 64) as u64 == 0u64 && BITS as int - 1 == 0 && BITS / 64 == 0 && (BITS % 64) as int == 1 by {};
            assert self.limbs_val(0) == 0 && base64(0) == 1 && IntBits::<BITS>::nlimbs() == 1 && self.uval() == top as int && top as int < 2 by {};
            assert self.limbs[(BITS - 1) / 64] == top && (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) == (top >> 0u64 & 1u64) by {};
            if top == 0u64 {
                assert (top >> 0u64 & 1u64) == 0u64 && self.uval() == 0 by {};
            } else {
                assert top == 1u64 && (top >> 0u64 & 1u64) == 1u64 && self.uval() == 1 by {};
            }
        } else {
            self.sign_bit_iff_gt1();
        }
    }

    lemma sval_bounds(self: &IntBits<BITS>)
        requires self.valid()
        ensures -pow_int(2, BITS as int - 1) <= self.sval() && self.sval() < pow_int(2, BITS as int - 1)
        ensures (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0 == self.sval() < 0
        ensures (self.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0 == self.uval() >= pow_int(
            2,
            BITS as int - 1,
        )
    {
        self.sval_range();
        self.sign_bit_iff();
    }

    lemma sval_128(self: &IntBits<BITS>)
        requires BITS == 128 && self.valid()
        ensures self.sval() == self.limbs[0] as int + (self.limbs[1] as i64) as int * b64()
    {
        self.limbs_val_2();
        base64_small();
        base64_eq_pow2(2);
        let hi_u = self.limbs[1];
        let hi = hi_u as i64;
        assert pow_int(2, BITS as int) == b128() && b64() * b64() == b128() && pow_int(2, 127) == 9223372036854775808 * b64() by {
            assert pow_int(2, 128) == 2 * pow_int(2, 127) && b128() == 2 * (9223372036854775808 * b64()) by {};
        };
        u64_as_i64_split(hi_u);
        if hi < 0 {
            mul_le_nn(9223372036854775808, hi_u as int, b64(), b64());
            assert self.uval() >= pow_int(2, 127) && (hi as int + b64()) * b64() == hi as int * b64() + b128() by {};
        } else {
            mul_le_nn(hi_u as int, 9223372036854775807, b64(), b64());
            assert 9223372036854775807 * b64() == 9223372036854775808 * b64() - b64() && self.uval() < pow_int(2, 127) by {};
        }
    }

    lemma i64_ashr_sign(hi: i64, s: u64)
        requires s < 64
        ensures hi >> s as i64 < 0 == hi < 0
    {
        let q = hi >> s as i64;
        if s == 0 {
            assert hi >> 0i64 == hi by {};
        } else {
            i64_ashr_split(hi, s);
            pow2_pos(s as int);
            let ps = pow_int(2, s as int);
            if hi < 0 && q >= 0 {
                mul_le_nn(0, q as int, 0, ps);
            }
            if hi >= 0 && q < 0 {
                assert q as int <= -1 by {};
                mul_le_nn(1, (-q) as int, ps, ps);
                assert (-q) as int * ps == -(q as int * ps) by {};
            }
        }
    }

    lemma shr_arith_128_hi_int(lo: int, hi: int, q: int, hlo: int, ps: int, pa: int)
        requires 0 <= lo && lo < b64() && 0 <= hlo && hlo < ps && pa == b64() * ps && hi == q * ps + hlo
        ensures q * pa <= lo + hi * b64() && lo + hi * b64() < (q + 1) * pa
    {
        mul_eq_r(hi, q * ps + hlo, b64());
        assert (q * ps + hlo) * b64() == q * ps * b64() + hlo * b64() by {};
        mul_assoc(q, ps, b64());
        assert ps * b64() == pa by {};
        mul_eq_r(ps * b64(), pa, q);
        mul_le_nn(0, hlo, 0, b64());
        mul_le_nn(hlo, ps - 1, b64(), b64());
        assert (ps - 1) * b64() == ps * b64() - b64() && (q + 1) * pa == q * pa + pa by {};
    }

    lemma shr_arith_128_hi_core(lo: u64, hi_u: u64, r0: u64, r1: u64, s: u64, sv: int, rv: int, pa: int)
        requires s < 64 && r0 == (hi_u as i64 >> s as i64) as u64 && r1 == (hi_u as i64 >> 63i64) as u64
        requires sv == lo as int + (hi_u as i64) as int * b64() && rv == r0 as int + (r1 as i64) as int * b64()
        requires pa == b64() * pow_int(2, s as int)
        ensures rv * pa <= sv && sv < (rv + 1) * pa
    {
        let hi = hi_u as i64;
        let q_i = hi >> s as i64;
        IntBits::<BITS>::i64_ashr_sign(hi, s);
        assert r0 == q_i as u64 && r1 == (hi >> 63i64) as u64 by {};
        if hi < 0 {
            assert hi >> 63i64 == -1i64 && r1 == (-1i64) as u64 && r1 as i64 == -1i64 && (r1 as i64) as int == -1 && q_i < 0 && r0 as int == q_i as int + b64() && -1 * b64() == -b64() by {};
            mul_eq_r((r1 as i64) as int, -1, b64());
            assert rv == q_i as int by {};
        } else {
            assert hi >> 63i64 == 0i64 && r1 == 0i64 as u64 && r1 as i64 == 0i64 && (r1 as i64) as int == 0 && q_i >= 0 && r0 as int == q_i as int && 0 * b64() == 0 by {};
            mul_eq_r((r1 as i64) as int, 0, b64());
            assert rv == q_i as int by {};
        }
        if s == 0 {
            assert pow_int(2, 0) == 1 by {};
            assert hi >> 0i64 == hi && q_i == hi && pa == b64() && (hi as int + 1) * b64() == hi as int * b64() + b64() by {};
            mul_eq_r(rv, hi as int, pa);
            mul_eq_r(rv + 1, hi as int + 1, pa);
            mul_eq_r(pa, b64(), hi as int);
            mul_eq_r(pa, b64(), hi as int + 1);
        } else {
            let ps = pow_int(2, s as int);
            let hlo = (hi as u64 & (1u64 << s) - 1) as int;
            assert 0 <= hlo && hlo < ps && hi as int == q_i as int * ps + hlo by {
                i64_ashr_split(hi, s);
            };
            IntBits::<BITS>::shr_arith_128_hi_int(lo as int, hi as int, q_i as int, hlo, ps, pa);
            mul_eq_r(rv, q_i as int, pa);
            mul_eq_r(rv + 1, q_i as int + 1, pa);
        }
    }

    lemma shr_arith_128_hi_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize, s: u64)
        requires BITS == 128 && self.valid() && r.valid() && 64 <= amount && amount < 128 && s == (amount % 64) as u64
        requires r.limbs[0] == (self.limbs[1] as i64 >> s as i64) as u64
        requires r.limbs[1] == (self.limbs[1] as i64 >> 63i64) as u64
        ensures r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        self.sval_128();
        r.sval_128();
        pow2_64();
        pow2_add(64, s as int);
        assert amount as int == 64 + s as int by {};
        mul_eq_r(pow_int(2, 64), b64(), pow_int(2, s as int));
        IntBits::<BITS>::shr_arith_128_hi_core(
            self.limbs[0],
            self.limbs[1],
            r.limbs[0],
            r.limbs[1],
            s,
            self.sval(),
            r.sval(),
            pow_int(2, amount as int),
        );
    }

    lemma shr_arith_128_lo_int(lo: int, hi: int, r0: int, qhi: int, rem: int, hlo: int, ps: int)
        requires 0 <= rem && rem < ps && r0 * ps + rem == lo + hlo * b64() && hi == qhi * ps + hlo
        ensures (r0 + qhi * b64()) * ps <= lo + hi * b64() && lo + hi * b64() < (r0 + qhi * b64() + 1) * ps
    {
        mul_eq_r(hi, qhi * ps + hlo, b64());
        assert (qhi * ps + hlo) * b64() == qhi * ps * b64() + hlo * b64() by {};
        mul_assoc(qhi, ps, b64());
        mul_assoc(qhi, b64(), ps);
        assert ps * b64() == b64() * ps by {};
        mul_eq_r(ps * b64(), b64() * ps, qhi);
        let rv = r0 + qhi * b64();
        assert rv * ps == r0 * ps + qhi * b64() * ps && (rv + 1) * ps == rv * ps + ps && lo + hi * b64() == rv * ps + rem by {};
    }

    lemma shr_arith_128_lo_core(lo: u64, hi_u: u64, r0: u64, r1: u64, s: u64, sv: int, rv: int, pa: int)
        requires s < 64 && pa == pow_int(2, s as int)
        requires r0 == (lo >> s | hi_u << 1 << (~(s as u32) & 63u32) as u64)
        requires r1 == (hi_u as i64 >> s as i64) as u64
        requires sv == lo as int + (hi_u as i64) as int * b64() && rv == r0 as int + (r1 as i64) as int * b64()
        ensures rv * pa <= sv && sv < (rv + 1) * pa
    {
        let hi = hi_u as i64;
        let qhi = hi >> s as i64;

        assert r1 as i64 == qhi && r0 == if s == 0 {
            lo
        } else {
            lo >> s | hi_u << 64 - s
        } by {
            shl_wrap_not(hi_u, s);
            assert lo >> 0u64 == lo && (lo | 0u64) == lo by {};
        };
        if s == 0 {
            assert pow_int(2, 0) == 1 by {};
            assert hi >> 0i64 == hi && qhi == hi && pa == 1 && r0 == lo && r1 as i64 == hi && rv == sv by {};
        } else {
            let ps = pow_int(2, s as int);
            let rem = (lo & (1u64 << s) - 1) as int;
            let hlo = (hi as u64 & (1u64 << s) - 1) as int;
            assert 0 <= rem && rem < ps && r0 as int * ps + rem == lo as int + hlo * b64() && hi as int == qhi as int * ps + hlo by {
                mask_pow2_mod(lo, s);
                i64_ashr_split(hi, s);
                assert hi as u64 == hi_u && (hi as u64 & (1u64 << s) - 1) == (hi_u & (1u64 << s) - 1) by {};
                IntBits::<BITS>::shr_limb_ident(lo, hi_u, s);
                mul_eq_r(r0 as int, (lo >> s | hi_u << 64 - s) as int, ps);
                mul_eq_r(hlo, (hi_u & (1u64 << s) - 1) as int, b64());
            };
            IntBits::<BITS>::shr_arith_128_lo_int(lo as int, hi as int, r0 as int, qhi as int, rem, hlo, ps);
            mul_eq_r(rv, r0 as int + qhi as int * b64(), ps);
            mul_eq_r(rv + 1, r0 as int + qhi as int * b64() + 1, ps);
        }
    }

    lemma shr_arith_128_lo_ok(self: &IntBits<BITS>, r: &IntBits<BITS>, amount: usize, s: u64)
        requires BITS == 128 && self.valid() && r.valid() && amount < 64 && s == (amount % 64) as u64
        requires r.limbs[0] == (self.limbs[0] >> s | self.limbs[1] << 1 << (~(s as u32) & 63u32) as u64)
        requires r.limbs[1] == (self.limbs[1] as i64 >> s as i64) as u64
        ensures r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        self.sval_128();
        r.sval_128();
        assert amount as int == s as int by {};
        IntBits::<BITS>::shr_arith_128_lo_core(
            self.limbs[0],
            self.limbs[1],
            r.limbs[0],
            r.limbs[1],
            s,
            self.sval(),
            r.sval(),
            pow_int(2, amount as int),
        );
    }

    lemma limbs_val_hi_nonneg(self: &IntBits<BITS>, k: usize)
        requires k <= IntBits::<BITS>::nlimbs()
        ensures self.limbs_val_hi(k) >= 0
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut m = k;
        while m < n
            invariant k <= m && m <= n && self.limbs_val_hi_rec(k, m) >= 0
            decreases n - m
        {
            base64_pos((m - k) as int);
            mul_le_nn(0, self.limbs[m] as int, 0, base64((m - k) as int));
            m = m + 1;
        }
    }

    lemma pow2_le_base64(k: int, j: int)
        requires 0 < k && j > k / 64
        ensures pow_int(2, k) <= base64(j)
    {
        let q = k / 64;
        let rem = k % 64;
        width_pow2_split(k);
        base64_add(q + 1, j - q - 1);
        base64_pos(q);
        base64_pos(q + 1);
        base64_pos(j - q - 1);
        pow2_pos(rem);
        pow2_mono(rem, 64);
        pow2_64();
        assert base64(q) * pow_int(2, rem) == pow_int(2, rem) * base64(q) && base64(q + 1) == b64() * base64(q) by {};
        mul_le_nn(pow_int(2, rem), b64(), base64(q), base64(q));
        mul_le_nn(base64(q + 1), base64(q + 1), 1, base64(j - q - 1));
    }

    lemma uval_ge_limb(self: &IntBits<BITS>, j: usize)
        requires j < IntBits::<BITS>::nlimbs()
        ensures self.uval() >= self.limbs[j] as int * base64(j as int)
    {
        self.limbs_val_split(j + 1);
        self.limbs_val_step(j);
        self.limbs_val_bounds(j);
        self.limbs_val_hi_nonneg(j + 1);
        base64_pos((j + 1) as int);
        mul_le_nn(0, self.limbs_val_hi(j + 1), 0, base64((j + 1) as int));
    }

    lemma limb_lt_from_uval(self: &IntBits<BITS>, j: usize, k: usize)
        requires self.valid() && 0 < k && k < BITS && j < IntBits::<BITS>::nlimbs() && self.uval() < pow_int(
            2,
            k as int,
        )
        ensures j > k / 64 ==> self.limbs[j] == 0
        ensures j == k / 64 && k % 64 == 0 ==> self.limbs[j] == 0
        ensures j == k / 64 && k % 64 != 0 ==> self.limbs[j] as int < pow_int(2, (k % 64) as int)
    {
        let q = k / 64;
        let rem = k % 64;
        self.uval_ge_limb(j);
        base64_pos(j as int);
        assert q as int == k as int / 64 && rem as int == k as int % 64 by {};
        if j > q {
            IntBits::<BITS>::pow2_le_base64(k as int, j as int);
            if self.limbs[j] != 0 {
                mul_le_nn(1, self.limbs[j] as int, base64(j as int), base64(j as int));
                assert 1 * base64(j as int) == base64(j as int) by {};
            }
        } else if j == q {
            width_pow2_split(k as int);
            base64_pos(k as int / 64);
            pow2_pos(k as int % 64);
            let bq = base64(k as int / 64);
            let prem = pow_int(2, k as int % 64);
            assert base64(j as int) == bq && pow_int(2, rem as int) == prem && pow_int(2, k as int) == bq * prem && bq * prem == prem * bq by {};
            mul_eq_r(base64(j as int), bq, self.limbs[j] as int);
            if rem == 0 {
                assert pow_int(2, 0) == 1 && pow_int(2, k as int) == bq by {};
                if self.limbs[j] != 0 {
                    mul_le_nn(1, self.limbs[j] as int, bq, bq);
                    assert 1 * bq == bq by {};
                }
            } else if self.limbs[j] as int >= prem {
                mul_le_nn(prem, self.limbs[j] as int, bq, bq);
            }
        }
    }

    lemma limb_low_zero_at_q(limb_q: u64, hi_q: int, mq: int, mult: int, rem: usize)
        requires 1 <= rem && rem < 64 && mq >= 0 && mq == mult * pow_int(2, rem as int) && limb_q as int + hi_q * b64() == mq
        ensures (limb_q & (1u64 << rem as u64) - 1) == 0
    {
        let s = rem as u64;
        let pr = pow_int(2, rem as int);
        let p64r = pow_int(2, (64 - rem) as int);
        pow2_pos(rem as int);
        pow2_64();
        pow2_add(rem as int, (64 - rem) as int);
        mask_pow2_mod(limb_q, s);
        let lo_q = (limb_q & (1u64 << s) - 1) as int;
        let top_q = (limb_q >> s) as int;
        mul_assoc(hi_q, p64r, pr);
        assert p64r * pr == b64() by {};
        mul_eq_r(p64r * pr, b64(), hi_q);
        assert (top_q + hi_q * p64r) * pr == top_q * pr + hi_q * p64r * pr && mq == (top_q + hi_q * p64r) * pr + lo_q by {};
        div_mod_unique(mq, pr, mult, 0);
        div_mod_unique(mq, pr, top_q + hi_q * p64r, lo_q);
    }

    lemma limb_low_zero_from_uval_mul(self: &IntBits<BITS>, j: usize, k: usize, mult: int)
        requires self.valid() && 0 < k && k < BITS && j < IntBits::<BITS>::nlimbs() && self.uval() == mult * pow_int(
            2,
            k as int,
        )
        ensures j < k / 64 ==> self.limbs[j] == 0
        ensures j == k / 64 && k % 64 != 0 ==> (self.limbs[j] & (1u64 << (k % 64) as u64) - 1) == 0
    {
        let q = k / 64;
        let rem = k % 64;
        width_pow2_split(k as int);
        base64_pos(q as int);
        pow2_pos(rem as int);
        self.limbs_val_split(q);
        self.limbs_val_bounds(q);
        self.uval_bounds();
        let bq = base64(q as int);
        let pr = pow_int(2, rem as int);
        let mq = mult * pr;

        assert q as int == k as int / 64 && rem as int == k as int % 64 && bq * pr == pow_int(2, k as int) && pr * bq == pow_int(
            2,
            k as int,
        ) by {};
        mul_assoc(mult, pr, bq);
        mul_eq_r(pr * bq, pow_int(2, k as int), mult);
        assert self.uval() == mq * bq by {};
        assert self.limbs_val(q) == 0 && self.limbs_val_hi(q) == mq by {
            div_mod_unique(self.uval(), bq, mq, 0);
            div_mod_unique(self.uval(), bq, self.limbs_val_hi(q), self.limbs_val(q));
        };
        if j < q {
            self.limbs_val_is_zero_iff(q);
        } else if j == q && rem != 0 {
            self.limbs_val_split(q + 1);
            self.limbs_val_step(q);
            assert (q + 1) as int == q as int + 1 && base64((q + 1) as int) == b64() * bq by {};
            let hi_q = self.limbs_val_hi(q + 1);
            mul_eq_r(base64((q + 1) as int), b64() * bq, hi_q);
            mul_assoc(hi_q, b64(), bq);
            assert (self.limbs[q] as int + hi_q * b64()) * bq == self.limbs[q] as int * bq + hi_q * b64() * bq && self.uval() == (self.limbs[q] as int + hi_q * b64()) * bq by {};
            assert self.limbs[q] as int + hi_q * b64() == mq && mq >= 0 by {
                div_mod_unique(self.uval(), bq, self.limbs[q] as int + hi_q * b64(), 0);
                if mq < 0 {
                    mul_le_nn(1, -mq, 1, bq);
                    assert -mq * bq == -(mq * bq) by {};
                }
            };
            IntBits::<BITS>::limb_low_zero_at_q(self.limbs[q], hi_q, mq, mult, rem);
        }
    }

    lemma disjoint_or_add(self: &IntBits<BITS>, other: &IntBits<BITS>, res: &IntBits<BITS>, k: usize, mult: int)
        requires self.valid() && other.valid() && res.valid() && 0 < k && k < BITS
        requires self.uval() < pow_int(2, k as int) && other.uval() == mult * pow_int(2, k as int)
        requires forall i in 0..IntBits::<BITS>::nlimbs() { res.limbs[i] == (self.limbs[i] | other.limbs[i]) }
        ensures res.uval() == self.uval() + other.uval()
    {
        let n = IntBits::<BITS>::nlimbs();
        let q = k / 64;
        let rem = k % 64;
        for i in 0..n
            invariant 0 <= i && i <= n && res.limbs_val(i) == self.limbs_val(i) + other.limbs_val(i)
        {
            assert res.limbs[i] as int == self.limbs[i] as int + other.limbs[i] as int by {
                if i < q {
                    other.limb_low_zero_from_uval_mul(i, k, mult);
                    assert other.limbs[i] == 0 && (self.limbs[i] | 0u64) == self.limbs[i] by {};
                } else if i > q {
                    self.limb_lt_from_uval(i, k);
                    assert self.limbs[i] == 0 && (0u64 | other.limbs[i]) == other.limbs[i] by {};
                } else if rem == 0 {
                    self.limb_lt_from_uval(i, k);
                    assert self.limbs[i] == 0 && (0u64 | other.limbs[i]) == other.limbs[i] by {};
                } else {
                    self.limb_lt_from_uval(i, k);
                    other.limb_low_zero_from_uval_mul(i, k, mult);
                    let s = rem as u64;
                    let a = self.limbs[i];
                    let b = other.limbs[i];
                    mask_pow2_mod(b, s);
                    shl_u64_split(b >> s, s);
                    assert b as int == (b >> s) as int * pow_int(2, s as int) by {};
                    assert b >> s >> 64 - s == 0u64 by {
                        pow2_64();
                        pow2_add(s as int, (64 - s) as int);
                        if b >> s >> 64 - s != 0u64 {
                            mul_le_nn(1, (b >> s >> 64 - s) as int, b64(), b64());
                        }
                    };
                    assert b == b >> s << s by {};
                    or_shl_add(b >> s, s, a);
                    assert (a | b) == (b | a) by {};
                }
            };
            res.limbs_val_step(i);
            self.limbs_val_step(i);
            other.limbs_val_step(i);
            mul_eq_r(res.limbs[i] as int, self.limbs[i] as int + other.limbs[i] as int, base64(i as int));

            assert (self.limbs[i] as int + other.limbs[i] as int) * base64(i as int) == self.limbs[i] as int * base64(
                i as int,
            ) + other.limbs[i] as int * base64(i as int) by {};
        }
    }

    lemma shr_arith_neg_ok(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        ones: &IntBits<BITS>,
        res: &IntBits<BITS>,
        amount: usize,
    )
        requires self.valid() && r.valid() && ones.valid() && res.valid() && 0 < amount && amount < BITS && self.sval() < 0
        requires r.uval() == self.uval() / pow_int(2, amount as int)
        requires ones.uval() == (pow_int(2, BITS as int) - 1) * pow_int(2, (BITS - amount) as int) % pow_int(
            2,
            BITS as int,
        )
        requires forall i in 0..IntBits::<BITS>::nlimbs() { res.limbs[i] == (r.limbs[i] | ones.limbs[i]) }
        ensures res.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (res.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        let k = BITS - amount;
        self.sval_bounds();
        self.uval_bounds();
        pow2_add(k as int, amount as int);
        pow2_pos(k as int);
        pow2_pos(amount as int);
        pow2_pos(BITS as int);
        let pk = pow_int(2, k as int);
        let pa = pow_int(2, amount as int);
        let pb = pow_int(2, BITS as int);
        assert pb == pk * pa && pa * pk == pk * pa && (pa - 1) * pk == pa * pk - pk && pb - pk == (pa - 1) * pk by {};
        assert ones.uval() == (pa - 1) * pk by {
            pow2_mono(k as int, BITS as int);
            mul_le_nn(0, pb - 1, 0, pk);
            assert (pb - 1) * pk == (pk - 1) * pb + (pb - pk) && 0 <= pb - pk && pb - pk < pb by {};
            div_mod_unique((pb - 1) * pk, pb, pk - 1, pb - pk);
        };
        assert r.uval() < pk by {
            if r.uval() >= pk {
                mul_le_nn(pk, r.uval(), pa, pa);
            }
        };
        r.disjoint_or_add(ones, res, k, pa - 1);
        r.uval_bounds();
        pow2_mono(k as int, BITS as int - 1);

        assert pb == 2 * pow_int(2, BITS as int - 1) && ones.uval() == pb - pk && res.uval() == r.uval() + pb - pk && res.uval() >= pow_int(
            2,
            BITS as int - 1,
        ) by {};
        assert res.sval() == r.uval() - pk && res.sval() * pa == r.uval() * pa - pb && (res.sval() + 1) * pa == (r.uval() + 1) * pa - pb by {
            assert (r.uval() - pk) * pa == r.uval() * pa - pk * pa && (r.uval() - pk + 1) * pa == (r.uval() + 1) * pa - pk * pa by {};
        };
    }

    lemma bit_or_zero(self: &IntBits<BITS>, z: &IntBits<BITS>, res: &IntBits<BITS>)
        requires z.uval() == 0
        requires forall i in 0..IntBits::<BITS>::nlimbs() { res.limbs[i] == (self.limbs[i] | z.limbs[i]) }
        ensures res.uval() == self.uval()
    {
        let n = IntBits::<BITS>::nlimbs();
        assert z.limbs_val(n) == 0 by {};
        z.limbs_val_is_zero_iff(n);
        for i in 0..n
            invariant res.limbs_val(i) == self.limbs_val(i)
        {
            assert z.limbs[i] == 0u64 && res.limbs[i] == (self.limbs[i] | z.limbs[i]) && (self.limbs[i] | 0u64) == self.limbs[i] && res.limbs[i] == self.limbs[i] by {};
            res.limbs_val_step(i);
            self.limbs_val_step(i);
        }
    }

    lemma all1_sval_neg1(self: &IntBits<BITS>)
        requires self.valid() && self.uval() == pow_int(2, BITS as int) - 1
        ensures self.sval() == -1
    {
        pow2_pos(BITS as int - 1);
        assert pow_int(2, BITS as int) == 2 * pow_int(2, BITS as int - 1) && self.uval() >= pow_int(2, BITS as int - 1) by {};
    }

    lemma shr_arith_neg_finish(
        self: &IntBits<BITS>,
        r: &IntBits<BITS>,
        all1: &IntBits<BITS>,
        ones: &IntBits<BITS>,
        res: &IntBits<BITS>,
        amount: usize,
    )
        requires self.valid() && r.valid() && all1.valid() && ones.valid() && res.valid() && amount < BITS && self.sval() < 0
        requires r.uval() == self.uval() / pow_int(2, amount as int)
        requires all1.uval() == pow_int(2, BITS as int) - 1
        requires amount == 0 ==> ones.uval() == 0
        requires amount > 0 ==> ones.uval() == all1.uval() * pow_int(2, (BITS - amount) as int) % pow_int(
            2,
            BITS as int,
        )
        requires forall i in 0..IntBits::<BITS>::nlimbs() { res.limbs[i] == (r.limbs[i] | ones.limbs[i]) }
        ensures res.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (res.sval() + 1) * pow_int(
            2,
            amount as int,
        )
    {
        if amount == 0 {
            assert pow_int(2, 0) == 1 by {};
            assert pow_int(2, amount as int) == 1 && ones.uval() == 0 by {};
            self.uval_bounds();
            div_mod_unique(self.uval(), 1, self.uval(), 0);
            assert r.uval() == self.uval() by {};
            r.bit_or_zero(ones, res);
            assert res.uval() == self.uval() && res.sval() == self.sval() by {};
        } else {
            mul_eq_r(all1.uval(), pow_int(2, BITS as int) - 1, pow_int(2, (BITS - amount) as int));
            self.shr_arith_neg_ok(r, ones, res, amount);
        }
    }

    @inline
    const fn shr_arith_128(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires BITS == 128 && self.valid()
        ensures |r| r.valid()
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
        let hi_u = unsafe self.limbs[1];
        let hi = hi_u as i64;
        let mut r = IntBits::<BITS>::zero();
        if amount >= 128 {
            let sign = (hi >> 63) as u64;
            unsafe r.limbs[0] = sign;
            unsafe r.limbs[1] = sign;
            self.sval_128();
            r.sval_128();
            assert (unsafe r.limbs[1]) as i64 == hi >> 63i64 by {};
            if hi < 0 {
                assert hi >> 63i64 == -1i64 && self.sval() < 0 && r.limbs[0] == 0xFFFFFFFFFFFFFFFFu64 && -1 * b64() == -b64() && r.sval() == -1 by {};
            } else {
                assert hi >> 63i64 == 0i64 && self.sval() >= 0 && r.limbs[0] == 0u64 && r.sval() == 0 by {};
            }
            return r;
        }
        let s = (amount % 64) as u64;
        if amount >= 64 {
            let sign = (hi >> 63) as u64;
            unsafe r.limbs[0] = (hi >> s as i64) as u64;
            unsafe r.limbs[1] = sign;
            self.shr_arith_128_hi_ok(&r, amount, s);
            return r;
        }
        unsafe r.limbs[0] = unsafe self.limbs[0] >> s | (hi_u << 1).wrapping_shl(~(s as u32));
        unsafe r.limbs[1] = (hi >> s as i64) as u64;
        self.shr_arith_128_lo_ok(&r, amount, s);
        return r;
    }

    // Arithmetic right shift: the sign bit is what fills the top, so `-1 >> k` stays `-1`.
    const fn shr_arith(self: &IntBits<BITS>, amount: usize) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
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
        if BITS == 128 {
            return self.shr_arith_128(amount);
        }
        self.sval_bounds();
        let neg = self.bit(BITS - 1) != 0;
        if !neg {
            let r = self.shr_logical(amount);
            assert amount >= BITS ==> r.sval() == 0 by {
                r.sval_bounds();
            };

            assert amount < BITS ==> r.sval() * pow_int(2, amount as int) <= self.sval() && self.sval() < (r.sval() + 1) * pow_int(
                2,
                amount as int,
            ) by {
                if amount < BITS {
                    r.sval_bounds();
                    pow2_pos(amount as int);
                    let pa = pow_int(2, amount as int);
                    assert r.uval() <= self.uval() by {
                        if r.uval() > self.uval() {
                            mul_le_nn(self.uval() + 1, r.uval(), 1, pa);
                        }
                    };
                    assert r.sval() == r.uval() && self.sval() == self.uval() && (r.uval() + 1) * pa == r.uval() * pa + pa by {};
                }
            };
            return r;
        }
        if amount >= BITS {
            // All ones: the limit of shifting a negative value.
            let z = IntBits::<BITS>::zero();
            let r = z.bit_not();
            r.all1_sval_neg1();
            return r;
        }
        let r = self.shr_logical(amount);
        // Put the sign back into everything the logical shift zeroed.
        let z = IntBits::<BITS>::zero();
        let all1 = z.bit_not();
        let ones = all1.shl(BITS - amount);
        let res = r.bit_or(&ones);
        self.shr_arith_neg_finish(&r, &all1, &ones, &res, amount);
        return res;
    }

    lemma cmp_eq_4(self: &IntBits<BITS>, other: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 4
        requires self.limbs[0] == other.limbs[0] && self.limbs[1] == other.limbs[1] && self.limbs[2] == other.limbs[2] && self.limbs[3] == other.limbs[3]
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        for i in 0..4usize
            invariant 0 <= i && i <= 4
            invariant forall j in 0..i { self.limbs[j] == other.limbs[j] }
        {
            if i == 0 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 1 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 2 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else {
                assert i == 3 && self.limbs[i] == other.limbs[i] by {};
            }
        }
    }

    lemma cmp_eq_9(self: &IntBits<BITS>, other: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 9
        requires self.limbs[0] == other.limbs[0] && self.limbs[1] == other.limbs[1] && self.limbs[2] == other.limbs[2] && self.limbs[3] == other.limbs[3] && self.limbs[4] == other.limbs[4]
        requires self.limbs[5] == other.limbs[5] && self.limbs[6] == other.limbs[6] && self.limbs[7] == other.limbs[7] && self.limbs[8] == other.limbs[8]
        ensures forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        for i in 0..9usize
            invariant 0 <= i && i <= 9
            invariant forall j in 0..i { self.limbs[j] == other.limbs[j] }
        {
            if i == 0 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 1 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 2 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 3 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 4 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 5 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 6 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else if i == 7 {
                assert self.limbs[i] == other.limbs[i] by {};
            } else {
                assert i == 8 && self.limbs[i] == other.limbs[i] by {};
            }
        }
    }

    lemma cmp_4_ok(self: &IntBits<BITS>, other: &IntBits<BITS>)
        requires IntBits::<BITS>::nlimbs() == 4
        ensures self.uval() == self.limbs[0] as int + self.limbs[1] as int * b64() + self.limbs[2] as int * b128() + self.limbs[3] as int * b192()
        ensures other.uval() == other.limbs[0] as int + other.limbs[1] as int * b64() + other.limbs[2] as int * b128() + other.limbs[3] as int * b192()
    {
        self.limbs_val_4();
        other.limbs_val_4();
    }

    const fn cmp_unsigned(self: &IntBits<BITS>, other: &IntBits<BITS>) i32
        ensures |r| r == -1 || r == 0 || r == 1
        ensures |r| r == -1 == self.uval() < other.uval()
        ensures |r| r == 0 == (self.uval() == other.uval())
        ensures |r| r == 1 == self.uval() > other.uval()
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if n == 4 {
            assert IntBits::<BITS>::nlimbs() == 4 && self.uval() == self.limbs[0] as int + (unsafe self.limbs[1]) as int * b64() + (unsafe self.limbs[2]) as int * b128() + (unsafe self.limbs[3]) as int * b192() && other.uval() == other.limbs[0] as int + (unsafe other.limbs[1]) as int * b64() + (unsafe other.limbs[2]) as int * b128() + (unsafe other.limbs[3]) as int * b192() by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.cmp_4_ok(other);
            };
            let a3 = unsafe self.limbs[3];
            let b3 = unsafe other.limbs[3];
            if a3 != b3 {
                return if a3 < b3 {
                    -1
                } else {
                    1
                };
            }
            let a2 = unsafe self.limbs[2];
            let b2 = unsafe other.limbs[2];
            if a2 != b2 {
                return if a2 < b2 {
                    -1
                } else {
                    1
                };
            }
            let a1 = unsafe self.limbs[1];
            let b1 = unsafe other.limbs[1];
            if a1 != b1 {
                return if a1 < b1 {
                    -1
                } else {
                    1
                };
            }
            let a0 = unsafe self.limbs[0];
            let b0 = unsafe other.limbs[0];
            if a0 != b0 {
                return if a0 < b0 {
                    -1
                } else {
                    1
                };
            }
            return 0;
        }
        let mut i = n;
        while i > 0
            invariant i <= n && forall j in i..n { self.limbs[j] == other.limbs[j] }
        {
            i = i - 1;
            let a = unsafe self.limbs[i];
            let b = unsafe other.limbs[i];
            if a < b {
                self.limbs_val_cmp_at(other, i, n);
                return -1;
            }
            if a > b {
                other.limbs_val_cmp_at(self, i, n);
                return 1;
            }
        }
        limbs_val_all_eq::<BITS>(self, other, n);
        return 0;
    }

    lemma limbs_val_neq(self: &IntBits<BITS>, other: &IntBits<BITS>, idx: usize, n: usize)
        requires idx < n && n <= IntBits::<BITS>::nlimbs()
        requires self.limbs[idx] != other.limbs[idx]
        ensures self.limbs_val(n) != other.limbs_val(n)
        decreases n
    {
        if self.limbs[n - 1] != other.limbs[n - 1] {
            if self.limbs[n - 1] < other.limbs[n - 1] {
                self.limbs_val_cmp_at(other, n - 1, n);
            } else {
                other.limbs_val_cmp_at(self, n - 1, n);
            }
        } else {
            self.limbs_val_neq(other, idx, n - 1);
            self.limbs_val_step(n - 1);
            other.limbs_val_step(n - 1);
        }
    }

    lemma any_neq_not_all_eq(self: &IntBits<BITS>, other: &IntBits<BITS>, idx: usize)
        requires idx < IntBits::<BITS>::nlimbs() && self.limbs[idx] != other.limbs[idx]
        ensures !forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {}

    lemma eq_bits_4_ok(self: &IntBits<BITS>, other: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 4
        requires all == (self.limbs[0] ^ other.limbs[0] | self.limbs[1] ^ other.limbs[1] | self.limbs[2] ^ other.limbs[2] | self.limbs[3] ^ other.limbs[3])
        ensures all == 0 == (self.uval() == other.uval())
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        let x0 = self.limbs[0] ^ other.limbs[0];
        let x1 = self.limbs[1] ^ other.limbs[1];
        let x2 = self.limbs[2] ^ other.limbs[2];
        let x3 = self.limbs[3] ^ other.limbs[3];
        let o01 = x0 | x1;
        let o012 = o01 | x2;
        or_zero_iff(x0, x1);
        or_zero_iff(o01, x2);
        or_zero_iff(o012, x3);
        xor_zero_iff(self.limbs[0], other.limbs[0]);
        xor_zero_iff(self.limbs[1], other.limbs[1]);
        xor_zero_iff(self.limbs[2], other.limbs[2]);
        xor_zero_iff(self.limbs[3], other.limbs[3]);
        if all == 0 {
            self.cmp_eq_4(other);
            limbs_val_all_eq::<BITS>(self, other, 4);
        } else if x0 != 0 {
            self.any_neq_not_all_eq(other, 0);
            self.limbs_val_neq(other, 0, 4);
        } else if x1 != 0 {
            self.any_neq_not_all_eq(other, 1);
            self.limbs_val_neq(other, 1, 4);
        } else if x2 != 0 {
            self.any_neq_not_all_eq(other, 2);
            self.limbs_val_neq(other, 2, 4);
        } else {
            self.any_neq_not_all_eq(other, 3);
            self.limbs_val_neq(other, 3, 4);
        }
    }

    lemma eq_bits_9_ok(self: &IntBits<BITS>, other: &IntBits<BITS>, all: u64)
        requires IntBits::<BITS>::nlimbs() == 9
        requires all == (self.limbs[0] ^ other.limbs[0] | self.limbs[1] ^ other.limbs[1] | (self.limbs[2] ^ other.limbs[2] | self.limbs[3] ^ other.limbs[3]) | (self.limbs[4] ^ other.limbs[4] | self.limbs[5] ^ other.limbs[5] | (self.limbs[6] ^ other.limbs[6] | self.limbs[7] ^ other.limbs[7])) | self.limbs[8] ^ other.limbs[8])
        ensures all == 0 == (self.uval() == other.uval())
        ensures all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        let x0 = self.limbs[0] ^ other.limbs[0];
        let x1 = self.limbs[1] ^ other.limbs[1];
        let x2 = self.limbs[2] ^ other.limbs[2];
        let x3 = self.limbs[3] ^ other.limbs[3];
        let x4 = self.limbs[4] ^ other.limbs[4];
        let x5 = self.limbs[5] ^ other.limbs[5];
        let x6 = self.limbs[6] ^ other.limbs[6];
        let x7 = self.limbs[7] ^ other.limbs[7];
        let x8 = self.limbs[8] ^ other.limbs[8];
        let o01 = x0 | x1;
        let o23 = x2 | x3;
        let o45 = x4 | x5;
        let o67 = x6 | x7;
        let o03 = o01 | o23;
        let o47 = o45 | o67;
        let o07 = o03 | o47;
        or_zero_iff(x0, x1);
        or_zero_iff(x2, x3);
        or_zero_iff(x4, x5);
        or_zero_iff(x6, x7);
        or_zero_iff(o01, o23);
        or_zero_iff(o45, o67);
        or_zero_iff(o03, o47);
        or_zero_iff(o07, x8);
        xor_zero_iff(self.limbs[0], other.limbs[0]);
        xor_zero_iff(self.limbs[1], other.limbs[1]);
        xor_zero_iff(self.limbs[2], other.limbs[2]);
        xor_zero_iff(self.limbs[3], other.limbs[3]);
        xor_zero_iff(self.limbs[4], other.limbs[4]);
        xor_zero_iff(self.limbs[5], other.limbs[5]);
        xor_zero_iff(self.limbs[6], other.limbs[6]);
        xor_zero_iff(self.limbs[7], other.limbs[7]);
        xor_zero_iff(self.limbs[8], other.limbs[8]);
        if all == 0 {
            self.cmp_eq_9(other);
            limbs_val_all_eq::<BITS>(self, other, 9);
        } else if x0 != 0 {
            self.any_neq_not_all_eq(other, 0);
            self.limbs_val_neq(other, 0, 9);
        } else if x1 != 0 {
            self.any_neq_not_all_eq(other, 1);
            self.limbs_val_neq(other, 1, 9);
        } else if x2 != 0 {
            self.any_neq_not_all_eq(other, 2);
            self.limbs_val_neq(other, 2, 9);
        } else if x3 != 0 {
            self.any_neq_not_all_eq(other, 3);
            self.limbs_val_neq(other, 3, 9);
        } else if x4 != 0 {
            self.any_neq_not_all_eq(other, 4);
            self.limbs_val_neq(other, 4, 9);
        } else if x5 != 0 {
            self.any_neq_not_all_eq(other, 5);
            self.limbs_val_neq(other, 5, 9);
        } else if x6 != 0 {
            self.any_neq_not_all_eq(other, 6);
            self.limbs_val_neq(other, 6, 9);
        } else if x7 != 0 {
            self.any_neq_not_all_eq(other, 7);
            self.limbs_val_neq(other, 7, 9);
        } else {
            self.any_neq_not_all_eq(other, 8);
            self.limbs_val_neq(other, 8, 9);
        }
    }

    const fn eq_bits(self: &IntBits<BITS>, other: &IntBits<BITS>) bool
        ensures |r| r == (self.uval() == other.uval())
        ensures |r| r == forall i in 0..IntBits::<BITS>::nlimbs() { self.limbs[i] == other.limbs[i] }
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if n == 4 {
            let all = unsafe self.limbs[0] ^ unsafe other.limbs[0] | unsafe self.limbs[1] ^ unsafe other.limbs[1] | unsafe self.limbs[2] ^ unsafe other.limbs[2] | unsafe self.limbs[3] ^ unsafe other.limbs[3];

            assert all == 0 == (self.uval() == other.uval()) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == other.limbs[i]
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.eq_bits_4_ok(other, all);
            };
            return all == 0;
        }
        if n == 9 {
            let o01 = unsafe self.limbs[0] ^ unsafe other.limbs[0] | unsafe self.limbs[1] ^ unsafe other.limbs[1];
            let o23 = unsafe self.limbs[2] ^ unsafe other.limbs[2] | unsafe self.limbs[3] ^ unsafe other.limbs[3];
            let o45 = unsafe self.limbs[4] ^ unsafe other.limbs[4] | unsafe self.limbs[5] ^ unsafe other.limbs[5];
            let o67 = unsafe self.limbs[6] ^ unsafe other.limbs[6] | unsafe self.limbs[7] ^ unsafe other.limbs[7];
            let all = o01 | o23 | (o45 | o67) | unsafe self.limbs[8] ^ unsafe other.limbs[8];

            assert all == 0 == (self.uval() == other.uval()) && all == 0 == forall i in 0..IntBits::<BITS>::nlimbs() {
                self.limbs[i] == other.limbs[i]
            } by {
                IntBits::<BITS>::bits_width_ok();
                nlimbs_split(BITS);
                self.eq_bits_9_ok(other, all);
            };
            return all == 0;
        }
        for i in 0..n
            invariant forall j in 0..i { self.limbs[j] == other.limbs[j] }
        {
            if unsafe self.limbs[i] != unsafe other.limbs[i] {
                self.limbs_val_neq(other, i, n);
                return false;
            }
        }
        limbs_val_all_eq::<BITS>(self, other, n);
        return true;
    }

    lemma pow2_ctz_ident(d0: u64, sh: u64)
        requires d0 != 0 && (d0 & d0 - 1) == 0 && sh < 64 && (d0 >> sh & 1u64) == 1u64 && d0 >> sh << sh == d0
        ensures d0 == 1u64 << sh && d0 - 1 == (1u64 << sh) - 1 && d0 as int == pow_int(2, sh as int)
    {
        assert d0 == 1u64 << sh && d0 - 1 == (1u64 << sh) - 1 by {};
        if sh == 0 {
            assert pow_int(2, 0) == 1 by {};
        } else {
            shl_u64_split(1u64, sh);
            assert 1u64 >> 64 - sh == 0u64 by {};
        }
    }

    lemma div_pow2_step_int(
        q_lo: int,
        q_i: int,
        s_lo: int,
        s_i: int,
        r0: int,
        rem_i: int,
        rem_next: int,
        d0: int,
        i: int,
    )
        requires 0 <= i && q_lo * d0 + r0 == s_lo + rem_i * base64(i) && q_i * d0 + rem_i == s_i + rem_next * b64()
        ensures (q_lo + q_i * base64(i)) * d0 + r0 == s_lo + s_i * base64(i) + rem_next * base64(i + 1)
    {
        let bi = base64(i);
        assert base64(i + 1) == b64() * bi by {};
        mul_eq_r(q_i * d0 + rem_i, s_i + rem_next * b64(), bi);
        assert (q_i * d0 + rem_i) * bi == q_i * d0 * bi + rem_i * bi && (s_i + rem_next * b64()) * bi == s_i * bi + rem_next * b64() * bi by {};
        mul_assoc(rem_next, b64(), bi);
        mul_eq_r(b64() * bi, base64(i + 1), rem_next);
        mul_assoc(q_i, d0, bi);
        mul_assoc(q_i, bi, d0);
        assert d0 * bi == bi * d0 by {};
        mul_eq_r(d0 * bi, bi * d0, q_i);
        assert (q_lo + q_i * bi) * d0 == q_lo * d0 + q_i * bi * d0 by {};
    }

    lemma norm_step_int(v_lo: int, v_i: int, s_lo: int, s_i: int, c_in: int, c_out: int, ps: int, i: int)
        requires 0 <= i && v_lo + c_in * base64(i) == s_lo * ps && v_i + c_out * b64() == s_i * ps + c_in
        ensures v_lo + v_i * base64(i) + c_out * base64(i + 1) == (s_lo + s_i * base64(i)) * ps
    {
        let bi = base64(i);
        assert base64(i + 1) == b64() * bi by {};
        mul_eq_r(v_i + c_out * b64(), s_i * ps + c_in, bi);
        assert (v_i + c_out * b64()) * bi == v_i * bi + c_out * b64() * bi && (s_i * ps + c_in) * bi == s_i * ps * bi + c_in * bi by {};
        mul_assoc(c_out, b64(), bi);
        mul_eq_r(b64() * bi, base64(i + 1), c_out);
        mul_assoc(s_i, ps, bi);
        mul_assoc(s_i, bi, ps);
        assert ps * bi == bi * ps by {};
        mul_eq_r(ps * bi, bi * ps, s_i);
        assert (s_lo + s_i * bi) * ps == s_lo * ps + s_i * bi * ps by {};
    }

    spec fn vn_val(vn: &[u64; (BITS + 63) / 64], len: usize) int
        decreases len
    {
        if len == 0 || len > IntBits::<BITS>::nlimbs() {
            return 0;
        }
        return IntBits::<BITS>::vn_val(vn, len - 1) + vn[len - 1] as int * base64((len - 1) as int);
    }

    spec fn un_val(un: &[u64; (BITS + 127) / 64], lo: usize, len: usize) int
        decreases len
    {
        if len == 0 || lo > IntBits::<BITS>::nlimbs() + 1 || len > IntBits::<BITS>::nlimbs() + 1 - lo {
            return 0;
        }
        return IntBits::<BITS>::un_val(un, lo, len - 1) + un[lo + len - 1] as int * base64((len - 1) as int);
    }

    lemma vn_val_step(vn: &[u64; (BITS + 63) / 64], k: usize)
        requires k < IntBits::<BITS>::nlimbs()
        ensures IntBits::<BITS>::vn_val(vn, k + 1) == IntBits::<BITS>::vn_val(vn, k) + vn[k] as int * base64(k as int)
    {}

    lemma vn_val_bounds(vn: &[u64; (BITS + 63) / 64], len: usize)
        requires len <= IntBits::<BITS>::nlimbs()
        ensures 0 <= IntBits::<BITS>::vn_val(vn, len) && IntBits::<BITS>::vn_val(vn, len) < base64(len as int)
        decreases len
    {
        if len == 0 {
            base64_small();
        } else {
            IntBits::<BITS>::vn_val_bounds(vn, len - 1);
            IntBits::<BITS>::vn_val_step(vn, len - 1);
            base64_pos((len - 1) as int);
            let bi = base64((len - 1) as int);
            assert base64(len as int) == b64() * bi by {};
            mul_le_nn(0, vn[len - 1] as int, 0, bi);
            mul_le_nn(vn[len - 1] as int, b64() - 1, bi, bi);
            assert (b64() - 1) * bi == b64() * bi - bi by {};
        }
    }

    lemma vn_val_unchanged(vn: &[u64; (BITS + 63) / 64], prev: &[u64; (BITS + 63) / 64], len: usize, idx: usize)
        requires len <= IntBits::<BITS>::nlimbs() && idx >= len
        requires forall k in 0..IntBits::<BITS>::nlimbs() { k == idx || vn[k] == prev[k] }
        ensures IntBits::<BITS>::vn_val(vn, len) == IntBits::<BITS>::vn_val(prev, len)
        decreases len
    {
        if len > 0 {
            IntBits::<BITS>::vn_val_unchanged(vn, prev, len - 1, idx);
        }
    }

    lemma un_val_step(un: &[u64; (BITS + 127) / 64], lo: usize, k: usize)
        requires lo <= IntBits::<BITS>::nlimbs() && k <= IntBits::<BITS>::nlimbs() - lo
        ensures IntBits::<BITS>::un_val(un, lo, k + 1) == IntBits::<BITS>::un_val(un, lo, k) + un[lo + k] as int * base64(
            k as int,
        )
    {}

    lemma un_val_bounds(un: &[u64; (BITS + 127) / 64], lo: usize, len: usize)
        requires lo <= IntBits::<BITS>::nlimbs() + 1 && len <= IntBits::<BITS>::nlimbs() + 1 - lo
        ensures 0 <= IntBits::<BITS>::un_val(un, lo, len) && IntBits::<BITS>::un_val(un, lo, len) < base64(len as int)
        decreases len
    {
        if len == 0 {
            base64_small();
        } else {
            IntBits::<BITS>::un_val_bounds(un, lo, len - 1);
            IntBits::<BITS>::un_val_step(un, lo, len - 1);
            base64_pos((len - 1) as int);
            let bi = base64((len - 1) as int);
            assert base64(len as int) == b64() * bi by {};
            mul_le_nn(0, un[lo + len - 1] as int, 0, bi);
            mul_le_nn(un[lo + len - 1] as int, b64() - 1, bi, bi);
            assert (b64() - 1) * bi == b64() * bi - bi by {};
        }
    }

    lemma un_val_unchanged(
        un: &[u64; (BITS + 127) / 64],
        prev: &[u64; (BITS + 127) / 64],
        lo: usize,
        len: usize,
        idx: usize,
    )
        requires lo <= IntBits::<BITS>::nlimbs() + 1 && len <= IntBits::<BITS>::nlimbs() + 1 - lo
        requires idx < lo || idx >= lo + len
        requires forall k in 0..IntBits::<BITS>::nlimbs() + 1 { k == idx || un[k] == prev[k] }
        ensures IntBits::<BITS>::un_val(un, lo, len) == IntBits::<BITS>::un_val(prev, lo, len)
        decreases len
    {
        if len > 0 {
            IntBits::<BITS>::un_val_unchanged(un, prev, lo, len - 1, idx);
        }
    }

    lemma un_val_split(un: &[u64; (BITS + 127) / 64], lo: usize, k: usize, len: usize)
        requires k <= len && lo <= IntBits::<BITS>::nlimbs() + 1 && len <= IntBits::<BITS>::nlimbs() + 1 - lo
        ensures IntBits::<BITS>::un_val(un, lo, len) == IntBits::<BITS>::un_val(un, lo, k) + IntBits::<BITS>::un_val(
            un,
            lo + k,
            len - k,
        ) * base64(k as int)
        decreases len - k
    {
        if len == k {
            assert IntBits::<BITS>::un_val(un, lo + k, 0) == 0 by {};
        } else {
            let r = len - k - 1;
            IntBits::<BITS>::un_val_split(un, lo, k, len - 1);
            IntBits::<BITS>::un_val_step(un, lo, len - 1);
            IntBits::<BITS>::un_val_step(un, lo + k, r);
            base64_add(r as int, k as int);

            assert r + 1 == len - k && len - 1 - k == r && lo + k + r == lo + len - 1 && (r + k) as int == (len - 1) as int && base64(
                (len - 1) as int,
            ) == base64(r as int) * base64(k as int) by {};
            let d = un[lo + len - 1] as int;
            let u_r = IntBits::<BITS>::un_val(un, lo + k, r);
            let br = base64(r as int);
            let bk = base64(k as int);
            mul_eq_r(IntBits::<BITS>::un_val(un, lo + k, len - k), u_r + d * br, bk);
            mul_eq_r(base64((len - 1) as int), br * bk, d);
            mul_comm(d, base64((len - 1) as int));
            mul_comm(d, br * bk);
            mul_assoc(d, br, bk);
            assert (u_r + d * br) * bk == u_r * bk + d * br * bk by {};
            assert d * br * bk == d * (br * bk) && d * (br * bk) == d * base64((len - 1) as int) by {};
        }
    }

    lemma un_val_top3(un: &[u64; (BITS + 127) / 64], lo: usize, n: usize)
        requires n >= 2 && lo <= IntBits::<BITS>::nlimbs() && n <= IntBits::<BITS>::nlimbs() - lo
        ensures IntBits::<BITS>::un_val(un, lo, n + 1) == (un[lo + n] as int * b64() + un[lo + n - 1] as int) * base64(
            (n - 1) as int,
        ) + IntBits::<BITS>::un_val(un, lo, n - 1)
        ensures IntBits::<BITS>::un_val(un, lo, n + 1) == ((un[lo + n] as int * b64() + un[lo + n - 1] as int) * b64() + un[lo + n - 2] as int) * base64(
            (n - 2) as int,
        ) + IntBits::<BITS>::un_val(un, lo, n - 2)
    {
        IntBits::<BITS>::un_val_step(un, lo, n);
        IntBits::<BITS>::un_val_step(un, lo, n - 1);
        IntBits::<BITS>::un_val_step(un, lo, n - 2);
        let b1 = base64((n - 1) as int);
        let b2 = base64((n - 2) as int);
        assert base64(n as int) == b64() * b1 && b1 == b64() * b2 by {};
        let u2 = un[lo + n] as int;
        let u1 = un[lo + n - 1] as int;
        let u0 = un[lo + n - 2] as int;
        mul_eq_r(base64(n as int), b64() * b1, u2);
        mul_assoc(u2, b64(), b1);
        assert (u2 * b64() + u1) * b1 == u2 * b64() * b1 + u1 * b1 by {};
        mul_eq_r(b1, b64() * b2, u2 * b64() + u1);
        mul_assoc(u2 * b64() + u1, b64(), b2);
        assert ((u2 * b64() + u1) * b64() + u0) * b2 == (u2 * b64() + u1) * b64() * b2 + u0 * b2 by {};
    }

    lemma vn_val_top2(vn: &[u64; (BITS + 63) / 64], n: usize)
        requires n >= 2 && n <= IntBits::<BITS>::nlimbs()
        ensures IntBits::<BITS>::vn_val(vn, n) == vn[n - 1] as int * base64((n - 1) as int) + IntBits::<BITS>::vn_val(
            vn,
            n - 1,
        )
        ensures IntBits::<BITS>::vn_val(vn, n) == (vn[n - 1] as int * b64() + vn[n - 2] as int) * base64((n - 2) as int) + IntBits::<
            BITS
        >::vn_val(vn, n - 2)
    {
        IntBits::<BITS>::vn_val_step(vn, n - 1);
        IntBits::<BITS>::vn_val_step(vn, n - 2);
        let b2 = base64((n - 2) as int);
        assert base64((n - 1) as int) == b64() * b2 by {};
        let vt = vn[n - 1] as int;
        let vn2 = vn[n - 2] as int;
        mul_eq_r(base64((n - 1) as int), b64() * b2, vt);
        mul_assoc(vt, b64(), b2);
        assert (vt * b64() + vn2) * b2 == vt * b64() * b2 + vn2 * b2 by {};
    }

    lemma knuth_qhat_init_alg(
        u2: int,
        u1: int,
        u_lo: int,
        vtop: int,
        v_lo: int,
        qhat: int,
        r_ext: int,
        U: int,
        V: int,
        n: int,
    )
        requires n >= 2 && 0 <= u2 && u2 < b64() && 0 <= u1 && u1 < b64() && 0 <= u_lo && u_lo < base64(n - 1)
        requires 0 <= v_lo && v_lo < base64(n - 1) && 1 <= vtop && vtop < b64()
        requires U == (u2 * b64() + u1) * base64(n - 1) + u_lo && V == vtop * base64(n - 1) + v_lo
        requires U < b64() * V && u2 <= vtop
        requires qhat * vtop + r_ext == u2 * b64() + u1 && 0 <= r_ext && 0 <= qhat && qhat < b64()
        requires (u2 == vtop ==> qhat == b64() - 1) && (u2 < vtop ==> r_ext < vtop)
        ensures (qhat + 1) * V > U
    {
        if u2 == vtop {
            assert (qhat + 1) * V == b64() * V by {};
        } else {
            let b1 = base64(n - 1);
            base64_pos(n - 1);
            assert (qhat + 1) * vtop == qhat * vtop + vtop && (qhat + 1) * vtop >= u2 * b64() + u1 + 1 by {};
            mul_le_nn(u2 * b64() + u1 + 1, (qhat + 1) * vtop, b1, b1);
            mul_assoc(qhat + 1, vtop, b1);
            mul_le_nn(0, qhat + 1, 0, v_lo);
            assert (qhat + 1) * V == (qhat + 1) * (vtop * b1) + (qhat + 1) * v_lo && (u2 * b64() + u1 + 1) * b1 == (u2 * b64() + u1) * b1 + b1 by {};
        }
    }

    lemma knuth_qhat_dec_alg(
        u2: int,
        u1: int,
        u0: int,
        u_lo2: int,
        vtop: int,
        vnext: int,
        v_lo2: int,
        qhat: int,
        rhat: int,
        U: int,
        V: int,
        n: int,
    )
        requires n >= 2 && 0 <= u2 && 0 <= u1 && 0 <= u0 && u0 < b64() && 0 <= u_lo2 && u_lo2 < base64(n - 2)
        requires 0 <= v_lo2 && v_lo2 < base64(n - 2) && 1 <= vtop && 0 <= vnext && vnext < b64()
        requires U == ((u2 * b64() + u1) * b64() + u0) * base64(n - 2) + u_lo2
        requires V == (vtop * b64() + vnext) * base64(n - 2) + v_lo2
        requires qhat * vtop + rhat == u2 * b64() + u1 && 0 <= rhat && rhat < b64() && 0 <= qhat && qhat < b64()
        requires qhat * vnext > rhat * b64() + u0
        ensures qhat > 0 && qhat * V > U && (qhat - 1) * vtop + (rhat + vtop) == u2 * b64() + u1
    {
        let b2 = base64(n - 2);
        base64_pos(n - 2);
        assert qhat > 0 by {
            if qhat == 0 {
                mul_le_nn(0, rhat, 0, b64());
            }
        };
        assert (qhat - 1) * vtop + (rhat + vtop) == qhat * vtop + rhat by {};
        mul_eq_r(qhat * vtop + rhat, u2 * b64() + u1, b64());
        mul_assoc(qhat, vtop, b64());
        assert qhat * (vtop * b64() + vnext) == qhat * (vtop * b64()) + qhat * vnext && (u2 * b64() + u1) * b64() + u0 == qhat * vtop * b64() + rhat * b64() + u0 by {};
        assert qhat * (vtop * b64() + vnext) >= (u2 * b64() + u1) * b64() + u0 + 1 by {};
        mul_le_nn((u2 * b64() + u1) * b64() + u0 + 1, qhat * (vtop * b64() + vnext), b2, b2);
        mul_assoc(qhat, vtop * b64() + vnext, b2);
        mul_le_nn(0, qhat, 0, v_lo2);
        assert qhat * V == qhat * ((vtop * b64() + vnext) * b2) + qhat * v_lo2 && ((u2 * b64() + u1) * b64() + u0 + 1) * b2 == ((u2 * b64() + u1) * b64() + u0) * b2 + b2 by {};
    }

    lemma knuth_qhat_bound_alg(
        u2: int,
        u1: int,
        u0: int,
        u_lo2: int,
        vtop: int,
        vnext: int,
        v_lo2: int,
        qhat: int,
        r_ext: int,
        U: int,
        V: int,
        n: int,
        big: bool,
    )
        requires n >= 2 && 0 <= u2 && 0 <= u1 && 0 <= u0 && u0 < b64() && 0 <= u_lo2 && u_lo2 < base64(n - 2)
        requires 0 <= v_lo2 && v_lo2 < base64(n - 2) && 2 <= vtop && 0 <= vnext && vnext < b64()
        requires U == ((u2 * b64() + u1) * b64() + u0) * base64(n - 2) + u_lo2
        requires V == (vtop * b64() + vnext) * base64(n - 2) + v_lo2
        requires qhat * vtop + r_ext == u2 * b64() + u1 && 0 <= r_ext && 0 <= qhat && qhat < b64()
        requires big ==> r_ext >= b64()
        requires !big ==> r_ext < b64() && qhat * vnext <= r_ext * b64() + u0
        ensures qhat * V < U + V
    {
        let b2 = base64(n - 2);
        let b1 = base64(n - 1);
        base64_pos(n - 2);
        base64_pos(n - 1);
        assert b1 == b64() * b2 by {};
        mul_le_nn(0, qhat, 0, v_lo2);
        mul_le_nn(qhat, b64() - 1, v_lo2, b2);
        assert (b64() - 1) * b2 == b64() * b2 - b2 && qhat * v_lo2 < b1 by {};
        assert V >= b1 by {
            mul_le_nn(2, vtop, b64(), b64());
            mul_le_nn(b64(), vtop * b64() + vnext, b2, b2);
        };
        if big {
            mul_eq_r(qhat * vtop + r_ext, u2 * b64() + u1, b64());
            mul_assoc(qhat, vtop, b64());
            mul_le_nn(b64(), r_ext, b64(), b64());
            mul_le_nn(qhat, b64() - 1, vnext, b64() - 1);
            assert qhat * vnext <= (b64() - 1) * (b64() - 1) && (b64() - 1) * (b64() - 1) < b64() * b64() && qhat * vnext < r_ext * b64() by {};
            assert qhat * (vtop * b64() + vnext) == qhat * (vtop * b64()) + qhat * vnext && qhat * (vtop * b64() + vnext) <= (u2 * b64() + u1) * b64() + u0 by {};
            mul_le_nn(qhat * (vtop * b64() + vnext), (u2 * b64() + u1) * b64() + u0, b2, b2);
            mul_assoc(qhat, vtop * b64() + vnext, b2);
            assert qhat * V == qhat * ((vtop * b64() + vnext) * b2) + qhat * v_lo2 && qhat * V < U + b1 by {};
        } else {
            mul_eq_r(qhat * vtop + r_ext, u2 * b64() + u1, b64());
            mul_assoc(qhat, vtop, b64());
            assert qhat * (vtop * b64() + vnext) == qhat * (vtop * b64()) + qhat * vnext && (u2 * b64() + u1) * b64() + u0 == qhat * vtop * b64() + r_ext * b64() + u0 by {};
            assert qhat * (vtop * b64() + vnext) <= (u2 * b64() + u1) * b64() + u0 by {};
            mul_le_nn(qhat * (vtop * b64() + vnext), (u2 * b64() + u1) * b64() + u0, b2, b2);
            mul_assoc(qhat, vtop * b64() + vnext, b2);
            assert qhat * V == qhat * ((vtop * b64() + vnext) * b2) + qhat * v_lo2 && qhat * V < U + b1 by {};
        }
    }

    lemma knuth_sub_limb_bv(t: u64, p: u64, b_in: u64, d1: u64, d2: u64, b_out: u64)
        requires b_in <= 1 && d1 == t.wrapping_sub(p) && d2 == d1.wrapping_sub(b_in) && b_out == ((t < p) as u64 | (d1 < b_in) as u64)
        ensures b_out <= 1 && d2 as int + p as int + b_in as int == t as int + b_out as int * b64()
    {
        wsub_borrow_eq(t, p, d1);
        wsub_borrow_eq(d1, b_in, d2);
        let b1 = (t < p) as u64;
        let b2 = (d1 < b_in) as u64;
        if b1 == 1u64 {
            assert d1 >= 1u64 && b2 == 0u64 && b_out == 1u64 by {};
        } else if b2 == 1u64 {
            assert b_out == 1u64 by {};
        } else {
            assert b_out == 0u64 by {};
        }
    }

    lemma knuth_sub_step_int(
        un_lo: int,
        d2: int,
        vn_lo: int,
        vi: int,
        u0_lo: int,
        t: int,
        qhat: int,
        cb_in: int,
        cb_out: int,
        i: int,
    )
        requires 0 <= i && un_lo + qhat * vn_lo == u0_lo + cb_in * base64(i)
        requires d2 + qhat * vi + cb_in == t + cb_out * b64()
        ensures un_lo + d2 * base64(i) + qhat * (vn_lo + vi * base64(i)) == u0_lo + t * base64(i) + cb_out * base64(
            i + 1,
        )
    {
        let bi = base64(i);
        assert base64(i + 1) == b64() * bi by {};
        mul_eq_r(d2 + qhat * vi + cb_in, t + cb_out * b64(), bi);
        assert (d2 + qhat * vi + cb_in) * bi == d2 * bi + qhat * vi * bi + cb_in * bi && (t + cb_out * b64()) * bi == t * bi + cb_out * b64() * bi by {};
        mul_assoc(cb_out, b64(), bi);
        mul_eq_r(b64() * bi, base64(i + 1), cb_out);
        mul_assoc(qhat, vi, bi);
        assert qhat * (vn_lo + vi * bi) == qhat * vn_lo + qhat * (vi * bi) by {};
    }

    lemma knuth_add_limb_bv(a: u64, v: u64, c_in: u64, s1: u64, s2: u64, c_out: u64)
        requires c_in <= 1 && s1 == a.wrapping_add(v) && s2 == s1.wrapping_add(c_in) && c_out == ((s1 < a) as u64 | (s2 < s1) as u64)
        ensures c_out <= 1 && s2 as int + c_out as int * b64() == a as int + v as int + c_in as int
    {
        wadd_carry_eq(a, v, s1);
        wadd_carry_eq(s1, c_in, s2);
        let c1 = (s1 < a) as u64;
        let c2 = (s2 < s1) as u64;
        if c1 == 1u64 {
            assert s1 <= 0xFFFFFFFFFFFFFFFEu64 && c2 == 0u64 && c_out == 1u64 by {};
        } else if c2 == 1u64 {
            assert c_out == 1u64 by {};
        } else {
            assert c_out == 0u64 by {};
        }
    }

    lemma knuth_add_step_int(
        un_lo: int,
        s2: int,
        u0_lo: int,
        a: int,
        vn_lo: int,
        vi: int,
        c_in: int,
        c_out: int,
        i: int,
    )
        requires 0 <= i && un_lo + c_in * base64(i) == u0_lo + vn_lo && s2 + c_out * b64() == a + vi + c_in
        ensures un_lo + s2 * base64(i) + c_out * base64(i + 1) == u0_lo + a * base64(i) + (vn_lo + vi * base64(i))
    {
        let bi = base64(i);
        assert base64(i + 1) == b64() * bi by {};
        mul_eq_r(s2 + c_out * b64(), a + vi + c_in, bi);
        assert (s2 + c_out * b64()) * bi == s2 * bi + c_out * b64() * bi && (a + vi + c_in) * bi == a * bi + vi * bi + c_in * bi by {};
        mul_assoc(c_out, b64(), bi);
        mul_eq_r(b64() * bi, base64(i + 1), c_out);
    }

    lemma knuth_outer_finish_int(
        u_pref: int,
        u_win_old: int,
        u_win_new: int,
        q_hi1: int,
        qhat: int,
        V: int,
        target: int,
        j: int,
    )
        requires 0 <= j
        requires u_pref + u_win_old * base64(j) + q_hi1 * base64(j + 1) * V == target
        requires u_win_new + qhat * V == u_win_old
        ensures u_pref + u_win_new * base64(j) + (q_hi1 * b64() + qhat) * base64(j) * V == target
    {
        let bj = base64(j);
        assert base64(j + 1) == b64() * bj by {};
        mul_eq_r(u_win_new + qhat * V, u_win_old, bj);
        assert (u_win_new + qhat * V) * bj == u_win_new * bj + qhat * V * bj by {};
        mul_assoc(qhat, V, bj);
        mul_assoc(qhat, bj, V);
        assert V * bj == bj * V by {};
        mul_eq_r(V * bj, bj * V, qhat);
        mul_eq_r(base64(j + 1), b64() * bj, q_hi1);
        mul_assoc(q_hi1, b64(), bj);
        assert (q_hi1 * b64() + qhat) * bj == q_hi1 * b64() * bj + qhat * bj by {};
        assert (q_hi1 * b64() * bj + qhat * bj) * V == q_hi1 * b64() * bj * V + qhat * bj * V by {};
    }

    @always_inline
    const fn set_vn(vn: &mut [u64; (BITS + 63) / 64], idx: usize, v: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize && idx < IntBits::<BITS>::nlimbs()
        ensures vn[idx] == v && forall k in 0..IntBits::<BITS>::nlimbs() { k == idx || vn[k] == old(*vn)[k] }
    {
        set_arr(vn, idx, v);
    }

    @always_inline
    const fn set_un(un: &mut [u64; (BITS + 127) / 64], idx: usize, v: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize && idx < IntBits::<BITS>::nlimbs() + 1
        ensures un[idx] == v && forall k in 0..IntBits::<BITS>::nlimbs() + 1 { k == idx || un[k] == old(*un)[k] }
    {
        assert (BITS as int + 127) / 64 == (BITS as int + 63) / 64 + 1 by {};
        set_arr(un, idx, v);
    }

    lemma knuth_addback_finish_int(
        u_lo: int,
        u_sub_lo: int,
        s_top: int,
        a_top: int,
        c: int,
        c_top: int,
        U: int,
        V: int,
        q_old: int,
        q_new: int,
        bn: int,
        bn1: int,
    )
        requires 0 <= c_top && c_top <= 1 && bn1 == b64() * bn && bn >= 1
        requires 0 <= u_lo + s_top * bn && u_lo + s_top * bn < bn1
        requires u_sub_lo + a_top * bn + q_old * V == U + bn1
        requires u_lo + c * bn == u_sub_lo + V
        requires s_top + c_top * b64() == a_top + c
        requires q_new == q_old - 1 && U < q_old * V && q_old * V < U + V
        ensures u_lo + s_top * bn == U - q_new * V && u_lo + s_top * bn < V
    {
        mul_eq_r(s_top + c_top * b64(), a_top + c, bn);
        assert (s_top + c_top * b64()) * bn == s_top * bn + c_top * b64() * bn by {};
        assert (a_top + c) * bn == a_top * bn + c * bn by {};
        mul_assoc(c_top, b64(), bn);
        mul_eq_r(b64() * bn, bn1, c_top);
        assert (q_new + 1) * V == q_new * V + V by {};
        assert u_lo + s_top * bn + c_top * bn1 == U - q_new * V + bn1 by {};
    }

    lemma un_tail_keep(
        un: &[u64; (BITS + 127) / 64],
        prev: &[u64; (BITS + 127) / 64],
        orig: &[u64; (BITS + 127) / 64],
        j: usize,
        i: usize,
        n: usize,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize && i < n && n <= IntBits::<BITS>::nlimbs() && j <= IntBits::<
            BITS
        >::nlimbs() - n
        requires forall k in 0..IntBits::<BITS>::nlimbs() + 1 { k == i + j || un[k] == prev[k] }
        requires forall k in j + i..j + n { prev[k] == orig[k] }
        ensures forall k in j + (i + 1)..j + n { un[k] == orig[k] }
    {}

    lemma knuth_addback_post(
        un: &[u64; (BITS + 127) / 64],
        prev_un: &[u64; (BITS + 127) / 64],
        un_sub: &[u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        j: usize,
        n: usize,
        qhat_old: u64,
        c: u64,
        a_top: u64,
        s_top: u64,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j <= IntBits::<
            BITS
        >::nlimbs() - n
        requires c <= 1 && qhat_old > 0 && a_top == prev_un[j + n] && a_top == un_sub[j + n] && s_top == a_top.wrapping_add(
            c,
        )
        requires un[j + n] == s_top && forall k in 0..IntBits::<BITS>::nlimbs() + 1 {
            k == j + n || un[k] == prev_un[k]
        }
        requires IntBits::<BITS>::un_val(prev_un, 0, j) == IntBits::<BITS>::un_val(un_sub, 0, j)
        requires IntBits::<BITS>::un_val(un_sub, j, n + 1) < base64((n + 1) as int) && IntBits::<BITS>::un_val(
            un_sub,
            j,
            n + 1,
        ) + IntBits::<BITS>::vn_val(vn, n) > base64((n + 1) as int)
        requires IntBits::<BITS>::un_val(prev_un, j, n) + c as int * base64(n as int) == IntBits::<BITS>::un_val(
            un_sub,
            j,
            n,
        ) + IntBits::<BITS>::vn_val(vn, n)
        ensures IntBits::<BITS>::un_val(un, 0, j) == IntBits::<BITS>::un_val(un_sub, 0, j)
        ensures IntBits::<BITS>::un_val(un, j, n + 1) + base64((n + 1) as int) == IntBits::<BITS>::un_val(
            un_sub,
            j,
            n + 1,
        ) + IntBits::<BITS>::vn_val(vn, n)
        ensures IntBits::<BITS>::un_val(un, j, n + 1) < IntBits::<BITS>::vn_val(vn, n)
    {
        let V = IntBits::<BITS>::vn_val(vn, n);
        IntBits::<BITS>::un_val_step(un_sub, j, n);
        let u_sub_lo = IntBits::<BITS>::un_val(un_sub, j, n);
        let c_top = (s_top < a_top) as int;
        IntBits::<BITS>::knuth_add_limb_bv(a_top, 0u64, c, a_top, s_top, (s_top < a_top) as u64);
        let U = IntBits::<BITS>::un_val(un_sub, j, n + 1) + qhat_old as int * V - base64((n + 1) as int);
        IntBits::<BITS>::un_val_unchanged(un, prev_un, 0, j, j + n);
        IntBits::<BITS>::un_val_unchanged(un, prev_un, j, n, j + n);
        IntBits::<BITS>::un_val_step(un, j, n);
        IntBits::<BITS>::un_val_bounds(un, j, n + 1);
        base64_pos(n as int);
        IntBits::<BITS>::knuth_addback_finish_int(
            IntBits::<BITS>::un_val(un, j, n),
            u_sub_lo,
            s_top as int,
            a_top as int,
            c as int,
            c_top,
            U,
            V,
            qhat_old as int,
            qhat_old as int - 1,
            base64(n as int),
            base64((n + 1) as int),
        );
    }

    @always_inline
    fn knuth_addback(un: &mut [u64; (BITS + 127) / 64], vn: &[u64; (BITS + 63) / 64], j: usize, n: usize, qhat_old: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j <= IntBits::<
            BITS
        >::nlimbs() - n
        requires qhat_old > 0 && IntBits::<BITS>::un_val(un, j, n + 1) < base64((n + 1) as int) && IntBits::<BITS>::un_val(
            un,
            j,
            n + 1,
        ) + IntBits::<BITS>::vn_val(vn, n) > base64((n + 1) as int)
        ensures IntBits::<BITS>::un_val(un, 0, j) == old(IntBits::<BITS>::un_val(un, 0, j))
        ensures IntBits::<BITS>::un_val(un, j, n + 1) + base64((n + 1) as int) == old(IntBits::<BITS>::un_val(
            un,
            j,
            n + 1,
        )) + IntBits::<BITS>::vn_val(vn, n)
        ensures IntBits::<BITS>::un_val(un, j, n + 1) < IntBits::<BITS>::vn_val(vn, n)
    {
        ghost let un_sub = *un;
        ghost let u_pref = IntBits::<BITS>::un_val(&un_sub, 0, j);
        ghost let V = IntBits::<BITS>::vn_val(vn, n);
        IntBits::<BITS>::un_val_step(&un_sub, j, n);
        ghost let u_sub_lo = IntBits::<BITS>::un_val(&un_sub, j, n);
        ghost let a_sub_top = un_sub[j + n];
        let mut c: u64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant 0 <= i && i <= n && c <= 1
            invariant IntBits::<BITS>::un_val(un, 0, j) == u_pref
            invariant un[j + n] == a_sub_top
            invariant forall k in j + i..j + n { un[k] == un_sub[k] }
            invariant IntBits::<BITS>::un_val(un, j, i) + c as int * base64(i as int) == IntBits::<BITS>::un_val(
                &un_sub,
                j,
                i,
            ) + IntBits::<BITS>::vn_val(vn, i)
            decreases n - i
        {
            let ij = i + j;
            let a = unsafe un[ij];
            let vi = unsafe vn[i];
            assert ij == j + i && a == un_sub[j + i] by {};
            let s1 = a.wrapping_add(vi);
            let s2 = s1.wrapping_add(c);
            ghost let c_in = c;
            c = (s1 < a) as u64 | (s2 < s1) as u64;
            IntBits::<BITS>::knuth_add_limb_bv(a, vi, c_in, s1, s2, c);
            ghost let prev_un = *un;
            IntBits::<BITS>::set_un(un, ij, s2);
            assert IntBits::<BITS>::un_val(un, 0, j) == u_pref by {
                IntBits::<BITS>::un_val_unchanged(un, &prev_un, 0, j, ij);
            };
            IntBits::<BITS>::un_tail_keep(un, &prev_un, &un_sub, j, i, n);
            assert (i + 1) as int == i as int + 1 && un[j + i] == s2 by {};

            assert IntBits::<BITS>::un_val(un, j, i + 1) + c as int * base64((i + 1) as int) == IntBits::<BITS>::un_val(
                &un_sub,
                j,
                i + 1,
            ) + IntBits::<BITS>::vn_val(vn, i + 1) by {
                IntBits::<BITS>::un_val_unchanged(un, &prev_un, j, i, ij);
                IntBits::<BITS>::un_val_step(un, j, i);
                IntBits::<BITS>::un_val_step(&un_sub, j, i);
                IntBits::<BITS>::vn_val_step(vn, i);
                mul_eq_r(un[j + i] as int, s2 as int, base64(i as int));
                mul_eq_r(un_sub[j + i] as int, a as int, base64(i as int));
                mul_eq_r(vn[i] as int, vi as int, base64(i as int));
                IntBits::<BITS>::knuth_add_step_int(
                    IntBits::<BITS>::un_val(un, j, i),
                    s2 as int,
                    IntBits::<BITS>::un_val(&un_sub, j, i),
                    a as int,
                    IntBits::<BITS>::vn_val(vn, i),
                    vi as int,
                    c_in as int,
                    c as int,
                    i as int,
                );
                mul_eq_r(base64((i + 1) as int), base64(i as int + 1), c as int);
            };
            i = i + 1;
        }
        assert i == n && IntBits::<BITS>::un_val(un, j, n) + c as int * base64(n as int) == u_sub_lo + V by {
            mul_eq_r(base64(i as int), base64(n as int), c as int);
        };
        let a_top = unsafe un[j + n];
        let s_top = a_top.wrapping_add(c);
        ghost let prev_un_a = *un;
        IntBits::<BITS>::set_un(un, j + n, s_top);
        IntBits::<BITS>::knuth_addback_post(un, &prev_un_a, &un_sub, vn, j, n, qhat_old, c, a_top, s_top);
    }

    @always_inline
    fn knuth_sub_loop(un: &mut [u64; (BITS + 127) / 64], vn: &[u64; (BITS + 63) / 64], j: usize, n: usize, qhat: u64) (
        u64,
        u64
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j <= IntBits::<
            BITS
        >::nlimbs() - n
        ensures |r| r.1 <= 1 && un[j + n] == old(un[j + n])
        ensures |r| IntBits::<BITS>::un_val(un, 0, j) == old(IntBits::<BITS>::un_val(un, 0, j))
        ensures |r| IntBits::<BITS>::un_val(un, j, n) + qhat as int * IntBits::<BITS>::vn_val(vn, n) == old(IntBits::<
            BITS
        >::un_val(un, j, n)) + (r.0 as int + r.1 as int) * base64(n as int)
    {
        ghost let un_before = *un;
        ghost let u_pref = IntBits::<BITS>::un_val(&un_before, 0, j);
        let mut carry: u64 = 0;
        let mut borrow: u64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant 0 <= i && i <= n && borrow <= 1
            invariant IntBits::<BITS>::un_val(un, 0, j) == u_pref
            invariant un[j + n] == un_before[j + n]
            invariant forall k in j + i..j + n { un[k] == un_before[k] }
            invariant IntBits::<BITS>::un_val(un, j, i) + qhat as int * IntBits::<BITS>::vn_val(vn, i) == IntBits::<
                BITS
            >::un_val(&un_before, j, i) + (carry as int + borrow as int) * base64(i as int)
            decreases n - i
        {
            let mut ph_raw: u64 = 0;
            let vi = unsafe vn[i];
            let pl = mul_wide(qhat, vi, &mut ph_raw);
            let ph = ph_raw;
            let p = pl.wrapping_add(carry);
            ghost let c_in = carry;
            ghost let b_in = borrow;
            IntBits::<BITS>::mul_add_limb(qhat, vi, c_in, pl, ph, p);
            carry = ph + (p < pl) as u64;
            let t = unsafe un[i + j];
            assert i + j == j + i && t == un_before[j + i] by {};
            let d1 = t.wrapping_sub(p);
            let d2 = d1.wrapping_sub(borrow);
            borrow = (t < p) as u64 | (d1 < borrow) as u64;
            IntBits::<BITS>::knuth_sub_limb_bv(t, p, b_in, d1, d2, borrow);
            ghost let prev_un = *un;
            IntBits::<BITS>::set_un(un, i + j, d2);
            assert IntBits::<BITS>::un_val(un, 0, j) == u_pref by {
                IntBits::<BITS>::un_val_unchanged(un, &prev_un, 0, j, i + j);
            };
            IntBits::<BITS>::un_tail_keep(un, &prev_un, &un_before, j, i, n);
            assert (i + 1) as int == i as int + 1 && un[j + i] == d2 by {};

            assert IntBits::<BITS>::un_val(un, j, i + 1) + qhat as int * IntBits::<BITS>::vn_val(vn, i + 1) == IntBits::<
                BITS
            >::un_val(&un_before, j, i + 1) + (carry as int + borrow as int) * base64((i + 1) as int) by {
                IntBits::<BITS>::un_val_unchanged(un, &prev_un, j, i, i + j);
                IntBits::<BITS>::un_val_step(un, j, i);
                IntBits::<BITS>::un_val_step(&un_before, j, i);
                IntBits::<BITS>::vn_val_step(vn, i);
                mul_eq_r(un[j + i] as int, d2 as int, base64(i as int));
                mul_eq_r(un_before[j + i] as int, t as int, base64(i as int));
                mul_eq_r(vn[i] as int, vi as int, base64(i as int));
                mul_eq_r(
                    IntBits::<BITS>::vn_val(vn, i + 1),
                    IntBits::<BITS>::vn_val(vn, i) + vi as int * base64(i as int),
                    qhat as int,
                );
                IntBits::<BITS>::knuth_sub_step_int(
                    IntBits::<BITS>::un_val(un, j, i),
                    d2 as int,
                    IntBits::<BITS>::vn_val(vn, i),
                    vi as int,
                    IntBits::<BITS>::un_val(&un_before, j, i),
                    t as int,
                    qhat as int,
                    c_in as int + b_in as int,
                    carry as int + borrow as int,
                    i as int,
                );
                mul_eq_r(base64((i + 1) as int), base64(i as int + 1), carry as int + borrow as int);
            };
            i = i + 1;
        }
        assert i == n by {};
        mul_eq_r(IntBits::<BITS>::vn_val(vn, i), IntBits::<BITS>::vn_val(vn, n), qhat as int);
        mul_eq_r(base64(i as int), base64(n as int), carry as int + borrow as int);
        return (carry, borrow);
    }

    @always_inline
    fn knuth_sub_addback(
        un: &mut [u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        j: usize,
        n: usize,
        qhat_in: u64,
    ) u64
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j <= IntBits::<
            BITS
        >::nlimbs() - n
        requires (qhat_in as int + 1) * IntBits::<BITS>::vn_val(vn, n) > IntBits::<BITS>::un_val(un, j, n + 1)
        requires qhat_in as int * IntBits::<BITS>::vn_val(vn, n) < IntBits::<BITS>::un_val(un, j, n + 1) + IntBits::<
            BITS
        >::vn_val(vn, n)
        ensures |qh| IntBits::<BITS>::un_val(un, 0, j) == old(IntBits::<BITS>::un_val(un, 0, j))
        ensures |qh| un[j + n] == 0 && IntBits::<BITS>::un_val(un, j, n) < IntBits::<BITS>::vn_val(vn, n)
        ensures |qh| IntBits::<BITS>::un_val(un, j, n) + qh as int * IntBits::<BITS>::vn_val(vn, n) == old(IntBits::<
            BITS
        >::un_val(un, j, n + 1))
    {
        ghost let un_before = *un;
        ghost let u_pref = IntBits::<BITS>::un_val(&un_before, 0, j);
        ghost let U = IntBits::<BITS>::un_val(&un_before, j, n + 1);
        ghost let V = IntBits::<BITS>::vn_val(vn, n);
        let mut qhat = qhat_in;
        let (carry, borrow) = IntBits::<BITS>::knuth_sub_loop(un, vn, j, n, qhat);
        let t = unsafe un[j + n];
        let d1 = t.wrapping_sub(carry);
        let d2 = d1.wrapping_sub(borrow);
        ghost let neg = t < carry || d1 < borrow;
        ghost let prev_un_top = *un;
        IntBits::<BITS>::set_un(un, j + n, d2);
        assert base64((n + 1) as int) == b64() * base64(n as int) by {};

        assert IntBits::<BITS>::un_val(un, 0, j) == u_pref && IntBits::<BITS>::un_val(un, j, n + 1) + qhat as int * V == U + neg as int * base64(
            (n + 1) as int,
        ) by {
            IntBits::<BITS>::knuth_sub_limb_bv(t, carry, borrow, d1, d2, (t < carry) as u64 | (d1 < borrow) as u64);
            IntBits::<BITS>::un_val_unchanged(un, &prev_un_top, 0, j, j + n);
            IntBits::<BITS>::un_val_unchanged(un, &prev_un_top, j, n, j + n);
            IntBits::<BITS>::un_val_step(un, j, n);
            IntBits::<BITS>::un_val_step(&un_before, j, n);
            let bn = base64(n as int);
            mul_eq_r(d2 as int + carry as int + borrow as int, t as int + neg as int * b64(), bn);
            mul_assoc(neg as int, b64(), bn);
            mul_eq_r(b64() * bn, base64((n + 1) as int), neg as int);
        };
        if unlikely(t < carry || d1 < borrow) {
            // qhat was one too large: add the divisor back.
            assert neg && neg as int == 1 by {};
            mul_eq_r(neg as int, 1, base64((n + 1) as int));
            assert qhat > 0 && U < qhat as int * V by {
                IntBits::<BITS>::un_val_bounds(un, j, n + 1);
                IntBits::<BITS>::un_val_bounds(&un_before, j, n + 1);
                IntBits::<BITS>::vn_val_bounds(vn, n);
            };
            IntBits::<BITS>::knuth_addback(un, vn, j, n, qhat);
            qhat = qhat - 1;
            assert (qhat as int + 1) * V == qhat as int * V + V by {};
        } else {
            mul_eq_r(neg as int, 0, base64((n + 1) as int));
        }
        assert un[j + n] == 0 && IntBits::<BITS>::un_val(un, j, n) < V && IntBits::<BITS>::un_val(un, j, n) + qhat as int * V == U by {
            IntBits::<BITS>::un_val_step(un, j, n);
            IntBits::<BITS>::un_val_bounds(un, j, n);
            IntBits::<BITS>::vn_val_bounds(vn, n);
            base64_pos(n as int);
            if un[j + n] != 0 {
                mul_le_nn(1, un[j + n] as int, base64(n as int), base64(n as int));
            }
        };
        return qhat;
    }

    @always_inline
    fn knuth_norm_v(divisor: &IntBits<BITS>, vn: &mut [u64; (BITS + 63) / 64], n: usize, s: u64)
        requires divisor.valid() && 2 <= n && n <= IntBits::<BITS>::nlimbs() && s < 64
        requires divisor.limbs[n - 1] != 0 && divisor.uval() == divisor.limbs_val(n)
        requires divisor.limbs[n - 1] << s >= 0x8000000000000000u64 && divisor.limbs[n - 1] << s >> s == divisor.limbs[n - 1]
        ensures IntBits::<BITS>::vn_val(vn, n) == divisor.uval() * pow_int(2, s as int)
        ensures vn[n - 1] >= 0x8000000000000000u64
    {
        let nl = IntBits::<BITS>::nlimbs();
        ghost let ps = pow_int(2, s as int);
        clz_norm_pow2(divisor.limbs[n - 1], s);
        for i in 0..n
            invariant 0 <= i && i <= n && n <= nl && nl == IntBits::<BITS>::nlimbs()
            invariant IntBits::<BITS>::vn_val(vn, i) + if s == 0 || i == 0 {
                0u64
            } else {
                divisor.limbs[i - 1] >> 64 - s
            } as int * base64(i as int) == divisor.limbs_val(i) * ps
            invariant i == n ==> vn[n - 1] >= 0x8000000000000000u64
        {
            let lo = if s == 0 || i == 0 {
                0u64
            } else {
                unsafe divisor.limbs[i - 1] >> 64 - s
            };
            let vi = unsafe divisor.limbs[i] << s | lo;
            ghost let prev_vn = *vn;
            IntBits::<BITS>::set_vn(vn, i, vi);

            assert IntBits::<BITS>::vn_val(vn, i + 1) + if s == 0 {
                0u64
            } else {
                divisor.limbs[i] >> 64 - s
            } as int * base64((i + 1) as int) == divisor.limbs_val(i + 1) * ps by {
                IntBits::<BITS>::vn_val_unchanged(vn, &prev_vn, i, i);
                IntBits::<BITS>::vn_val_step(vn, i);
                divisor.limbs_val_step(i);
                mul_eq_r(
                    divisor.limbs_val(i + 1),
                    divisor.limbs_val(i) + divisor.limbs[i] as int * base64(i as int),
                    ps,
                );
                IntBits::<BITS>::div_limb_u0_bv(
                    divisor.limbs[i],
                    if i > 0 {
                        divisor.limbs[i - 1]
                    } else {
                        0u64
                    },
                    s,
                    i > 0,
                );
                IntBits::<BITS>::norm_step_int(
                    IntBits::<BITS>::vn_val(vn, i),
                    vi as int,
                    divisor.limbs_val(i),
                    divisor.limbs[i] as int,
                    lo as int,
                    if s == 0 {
                        0u64
                    } else {
                        divisor.limbs[i] >> 64 - s
                    } as int,
                    ps,
                    i as int,
                );
            };
            if i + 1 == n {
                bor_ge_left(unsafe divisor.limbs[n - 1] << s, lo);
                assert vi >= 0x8000000000000000u64 by {};
            }
        }
        assert IntBits::<BITS>::vn_val(vn, n) == divisor.uval() * ps by {
            if s != 0 {
                shr_compl_zero(divisor.limbs[n - 1], s);
            }
        };
    }

    @always_inline
    fn knuth_norm_u_copy(self: &IntBits<BITS>, un: &mut [u64; (BITS + 127) / 64], m: usize)
        requires self.valid() && 2 <= m && m <= IntBits::<BITS>::nlimbs()
        requires self.uval() == self.limbs_val(m)
        ensures IntBits::<BITS>::un_val(un, 0, m + 1) == self.uval() && un[m] == 0u64
    {
        for i in 0..m
            invariant 0 <= i && i <= m && m <= IntBits::<BITS>::nlimbs()
            invariant IntBits::<BITS>::un_val(un, 0, i) == self.limbs_val(i)
        {
            let si = unsafe self.limbs[i];
            ghost let prev_un = *un;
            IntBits::<BITS>::set_un(un, i, si);
            assert IntBits::<BITS>::un_val(un, 0, i + 1) == self.limbs_val(i + 1) by {
                IntBits::<BITS>::un_val_unchanged(un, &prev_un, 0, i, i);
                IntBits::<BITS>::un_val_step(un, 0, i);
                self.limbs_val_step(i);
            };
        }
        ghost let prev_un = *un;
        IntBits::<BITS>::set_un(un, m, 0u64);
        assert IntBits::<BITS>::un_val(un, 0, m + 1) == self.uval() && un[m] == 0u64 by {
            IntBits::<BITS>::un_val_unchanged(un, &prev_un, 0, m, m);
            IntBits::<BITS>::un_val_step(un, 0, m);
        };
    }

    @always_inline
    fn knuth_norm_u_shift(self: &IntBits<BITS>, un: &mut [u64; (BITS + 127) / 64], m: usize, s: u64)
        requires self.valid() && 2 <= m && m <= IntBits::<BITS>::nlimbs() && 1 <= s && s < 64
        requires self.limbs[m - 1] != 0 && self.uval() == self.limbs_val(m)
        ensures IntBits::<BITS>::un_val(un, 0, m + 1) == self.uval() * pow_int(2, s as int)
        ensures un[m] == self.limbs[m - 1] >> 64 - s
    {
        let nl = IntBits::<BITS>::nlimbs();
        ghost let ps = pow_int(2, s as int);
        for i in 0..m
            invariant 0 <= i && i <= m && m <= nl && nl == IntBits::<BITS>::nlimbs()
            invariant IntBits::<BITS>::un_val(un, 0, i) + if i == 0 {
                0u64
            } else {
                self.limbs[i - 1] >> 64 - s
            } as int * base64(i as int) == self.limbs_val(i) * ps
        {
            let lo = if i == 0 {
                0u64
            } else {
                unsafe self.limbs[i - 1] >> 64 - s
            };
            let si = unsafe self.limbs[i];
            let ui = si << s | lo;
            ghost let prev_un = *un;
            IntBits::<BITS>::set_un(un, i, ui);

            assert IntBits::<BITS>::un_val(un, 0, i + 1) + (si >> 64 - s) as int * base64((i + 1) as int) == self.limbs_val(
                i + 1,
            ) * ps by {
                IntBits::<BITS>::un_val_unchanged(un, &prev_un, 0, i, i);
                IntBits::<BITS>::un_val_step(un, 0, i);
                IntBits::<BITS>::div_limb_u0_bv(
                    si,
                    if i > 0 {
                        self.limbs[i - 1]
                    } else {
                        0u64
                    },
                    s,
                    i > 0,
                );
                self.limbs_val_step(i);
                mul_eq_r(self.limbs_val(i + 1), self.limbs_val(i) + si as int * base64(i as int), ps);
                IntBits::<BITS>::norm_step_int(
                    IntBits::<BITS>::un_val(un, 0, i),
                    ui as int,
                    self.limbs_val(i),
                    si as int,
                    lo as int,
                    (si >> 64 - s) as int,
                    ps,
                    i as int,
                );
            };
        }
        let hi = unsafe self.limbs[m - 1] >> 64 - s;
        ghost let prev_un = *un;
        IntBits::<BITS>::set_un(un, m, hi);
        assert IntBits::<BITS>::un_val(un, 0, m + 1) == self.uval() * ps && un[m] == hi by {
            IntBits::<BITS>::un_val_unchanged(un, &prev_un, 0, m, m);
            IntBits::<BITS>::un_val_step(un, 0, m);
            mul_eq_r(un[m] as int, hi as int, base64(m as int));
        };
    }

    @always_inline
    fn knuth_norm_u(self: &IntBits<BITS>, un: &mut [u64; (BITS + 127) / 64], m: usize, s: u64)
        requires self.valid() && 2 <= m && m <= IntBits::<BITS>::nlimbs() && s < 64
        requires self.limbs[m - 1] != 0 && self.uval() == self.limbs_val(m)
        ensures IntBits::<BITS>::un_val(un, 0, m + 1) == self.uval() * pow_int(2, s as int)
        ensures un[m] == if s == 0 {
            0u64
        } else {
            self.limbs[m - 1] >> 64 - s
        }
    {
        if s == 0 {
            pow2_1();
            self.knuth_norm_u_copy(un, m);
        } else {
            self.knuth_norm_u_shift(un, m, s);
        }
    }

    lemma knuth_qhat_le_int(qhat: u64, vnext: u64, ph: u64, pl: u64, rhat: u64, u0: u64)
        requires pl as int + ph as int * b64() == qhat as int * vnext as int
        requires ph < rhat || ph == rhat && pl <= u0
        ensures qhat as int * vnext as int <= rhat as int * b64() + u0 as int
    {
        if ph < rhat {
            mul_le_nn(ph as int + 1, rhat as int, b64(), b64());
            assert (ph as int + 1) * b64() == ph as int * b64() + b64() by {};
        }
    }

    lemma knuth_qhat_gt_int(qhat: u64, vnext: u64, ph: u64, pl: u64, rhat: u64, u0: u64)
        requires pl as int + ph as int * b64() == qhat as int * vnext as int
        requires !(ph < rhat || ph == rhat && pl <= u0)
        ensures qhat as int * vnext as int > rhat as int * b64() + u0 as int
    {
        if ph > rhat {
            mul_le_nn(rhat as int + 1, ph as int, b64(), b64());
            assert (rhat as int + 1) * b64() == rhat as int * b64() + b64() by {};
        }
    }

    @always_inline
    fn knuth_qhat_refine(
        un: &[u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        j: usize,
        n: usize,
        vtop: u64,
        vnext: u64,
        qhat_in: u64,
        rhat_in: u64,
        big_in: bool,
    ) u64
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j <= IntBits::<
            BITS
        >::nlimbs() - n
        requires vtop == vn[n - 1] && vnext == vn[n - 2] && vtop >= 0x8000000000000000u64
        requires (qhat_in as int + 1) * IntBits::<BITS>::vn_val(vn, n) > IntBits::<BITS>::un_val(un, j, n + 1)
        requires un[j + n] as int * b64() + un[j + n - 1] as int - qhat_in as int * vtop as int >= 0
        requires big_in == un[j + n] as int * b64() + un[j + n - 1] as int - qhat_in as int * vtop as int >= b64()
        requires !big_in ==> un[j + n] as int * b64() + un[j + n - 1] as int - qhat_in as int * vtop as int == rhat_in as int
        ensures |qh| (qh as int + 1) * IntBits::<BITS>::vn_val(vn, n) > IntBits::<BITS>::un_val(un, j, n + 1)
        ensures |qh| qh as int * IntBits::<BITS>::vn_val(vn, n) < IntBits::<BITS>::un_val(un, j, n + 1) + IntBits::<
            BITS
        >::vn_val(vn, n)
    {
        let u2 = unsafe un[j + n];
        let u1 = unsafe un[j + n - 1];
        let u0 = unsafe un[j + n - 2];
        ghost let U = IntBits::<BITS>::un_val(un, j, n + 1);
        ghost let V = IntBits::<BITS>::vn_val(vn, n);
        let mut qhat = qhat_in;
        let mut rhat = rhat_in;
        let mut big = big_in;
        ghost let mut r_ext: int = u2 as int * b64() + u1 as int - qhat as int * vtop as int;
        ghost let mut qhat_le = false;
        while !big
            invariant r_ext >= 0 && qhat as int * vtop as int + r_ext == u2 as int * b64() + u1 as int
            invariant big == r_ext >= b64() && (!big ==> r_ext == rhat as int)
            invariant (qhat as int + 1) * V > U
            invariant qhat_le ==> !big && qhat as int * vnext as int <= r_ext * b64() + u0 as int
            decreases qhat
        {
            assert rhat as int == r_ext && rhat as int * b64() == r_ext * b64() by {
                mul_eq_r(rhat as int, r_ext, b64());
            };
            let mut ph: u64 = 0;
            let pl = mul_wide(qhat, vnext, &mut ph);
            if likely(ph < rhat || ph == rhat && pl <= u0) {
                IntBits::<BITS>::knuth_qhat_le_int(qhat, vnext, ph, pl, rhat, u0);
                ghost qhat_le = true;
                break;
            }
            IntBits::<BITS>::knuth_qhat_gt_int(qhat, vnext, ph, pl, rhat, u0);
            assert qhat > 0 && qhat as int * V > U && (qhat as int - 1) * vtop as int + (rhat as int + vtop as int) == u2 as int * b64() + u1 as int by {
                IntBits::<BITS>::un_val_top3(un, j, n);
                IntBits::<BITS>::un_val_bounds(un, j, n - 2);
                IntBits::<BITS>::vn_val_top2(vn, n);
                IntBits::<BITS>::vn_val_bounds(vn, n - 2);
                IntBits::<BITS>::knuth_qhat_dec_alg(
                    u2 as int,
                    u1 as int,
                    u0 as int,
                    IntBits::<BITS>::un_val(un, j, n - 2),
                    vtop as int,
                    vnext as int,
                    IntBits::<BITS>::vn_val(vn, n - 2),
                    qhat as int,
                    rhat as int,
                    U,
                    V,
                    n as int,
                );
            };
            qhat = qhat - 1;
            let r2 = rhat.wrapping_add(vtop);
            big = r2 < rhat;
            rhat = r2;
            ghost r_ext = r_ext + vtop as int;
        }
        assert qhat as int * V < U + V by {
            IntBits::<BITS>::un_val_top3(un, j, n);
            IntBits::<BITS>::un_val_bounds(un, j, n - 2);
            IntBits::<BITS>::vn_val_top2(vn, n);
            IntBits::<BITS>::vn_val_bounds(vn, n - 2);
            IntBits::<BITS>::knuth_qhat_bound_alg(
                u2 as int,
                u1 as int,
                u0 as int,
                IntBits::<BITS>::un_val(un, j, n - 2),
                vtop as int,
                vnext as int,
                IntBits::<BITS>::vn_val(vn, n - 2),
                qhat as int,
                r_ext,
                U,
                V,
                n as int,
                big,
            );
        };
        return qhat;
    }

    @always_inline
    fn knuth_qhat_est(
        un: &[u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        j: usize,
        n: usize,
        vtop: u64,
        vnext: u64,
        vinv: u64,
    ) u64
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j <= IntBits::<
            BITS
        >::nlimbs() - n
        requires vtop == vn[n - 1] && vnext == vn[n - 2] && vtop >= 0x8000000000000000u64 && recip_ok(vtop, vinv)
        requires IntBits::<BITS>::un_val(un, j, n + 1) < b64() * IntBits::<BITS>::vn_val(vn, n) && un[j + n] <= vtop
        ensures |qh| (qh as int + 1) * IntBits::<BITS>::vn_val(vn, n) > IntBits::<BITS>::un_val(un, j, n + 1)
        ensures |qh| qh as int * IntBits::<BITS>::vn_val(vn, n) < IntBits::<BITS>::un_val(un, j, n + 1) + IntBits::<
            BITS
        >::vn_val(vn, n)
    {
        let u2 = unsafe un[j + n];
        let u1 = unsafe un[j + n - 1];
        ghost let U = IntBits::<BITS>::un_val(un, j, n + 1);
        ghost let V = IntBits::<BITS>::vn_val(vn, n);
        let mut qhat: u64 = 0;
        let mut rhat: u64 = 0;
        let mut big = false; // rhat >= 2^64: the next-limb test cannot fail
        if unlikely(u2 >= vtop) {
            qhat = 0xFFFFFFFFFFFFFFFF;
            rhat = u1.wrapping_add(vtop);
            big = rhat < u1;
        } else {
            qhat = div2by1_pre(u2, u1, vtop, vinv, &mut rhat);
        }
        ghost let r_ext: int = u2 as int * b64() + u1 as int - qhat as int * vtop as int;
        assert u2 >= vtop ==> u2 == vtop && qhat as int == b64() - 1 && r_ext == u1 as int + vtop as int && rhat as int + (rhat < u1) as int * b64() == u1 as int + vtop as int by {};
        assert r_ext >= 0 && big == r_ext >= b64() && (!big ==> r_ext == rhat as int) && (qhat as int + 1) * V > U by {
            IntBits::<BITS>::un_val_top3(un, j, n);
            IntBits::<BITS>::un_val_bounds(un, j, n - 1);
            IntBits::<BITS>::vn_val_top2(vn, n);
            IntBits::<BITS>::vn_val_bounds(vn, n - 1);
            IntBits::<BITS>::knuth_qhat_init_alg(
                u2 as int,
                u1 as int,
                IntBits::<BITS>::un_val(un, j, n - 1),
                vtop as int,
                IntBits::<BITS>::vn_val(vn, n - 1),
                qhat as int,
                r_ext,
                U,
                V,
                n as int,
            );
        };
        return IntBits::<BITS>::knuth_qhat_refine(un, vn, j, n, vtop, vnext, qhat, rhat, big);
    }

    lemma knuth_unshift_top_lt(un: &[u64; (BITS + 127) / 64], n: usize, s: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize && BITS % 64 != 0 && 2 <= n && n == IntBits::<BITS>::nlimbs() && s < 64
        requires IntBits::<BITS>::un_val(un, 0, n) < pow_int(2, BITS as int) * pow_int(2, s as int)
        ensures (un[n - 1] >> s & IntBits::<BITS>::top_mask()) == un[n - 1] >> s
    {
        let ps = pow_int(2, s as int);
        let ri = un[n - 1] >> s;
        let m_bits = BITS % 64;
        nlimbs_split(BITS);
        width_pow2_split(BITS as int);
        IntBits::<BITS>::un_val_step(un, 0, n - 1);
        IntBits::<BITS>::un_val_bounds(un, 0, n - 1);
        base64_pos((n - 1) as int);
        pow2_pos(s as int);
        pow2_pos(m_bits as int);
        assert pow_int(2, BITS as int) == base64((n - 1) as int) * pow_int(2, m_bits as int) by {};
        mul_eq_r(pow_int(2, BITS as int), base64((n - 1) as int) * pow_int(2, m_bits as int), ps);
        mul_assoc(base64((n - 1) as int), pow_int(2, m_bits as int), ps);
        mul_comm(base64((n - 1) as int), pow_int(2, m_bits as int) * ps);
        IntBits::<BITS>::shr_u64_div_pow2(un[n - 1], s);
        if ri as int >= pow_int(2, m_bits as int) {
            mul_le_nn(pow_int(2, m_bits as int), ri as int, ps, ps);
            mul_le_nn(pow_int(2, m_bits as int) * ps, un[n - 1] as int, base64((n - 1) as int), base64((n - 1) as int));
            assert false by {};
        }
        IntBits::<BITS>::mask_top_eq_if_lt(ri);
    }

    @always_inline
    fn knuth_unshift_copy(un: &[u64; (BITS + 127) / 64], n: usize) IntBits<BITS>
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs()
        requires IntBits::<BITS>::un_val(un, 0, n) < pow_int(2, BITS as int)
        ensures |r| r.valid() && r.uval() == IntBits::<BITS>::un_val(un, 0, n)
    {
        let nl = IntBits::<BITS>::nlimbs();
        let mut r = IntBits::<BITS>::zero();
        for i in 0..n
            invariant 0 <= i && i <= n && n <= nl && nl == IntBits::<BITS>::nlimbs() && r.valid()
            invariant r.uval() == r.limbs_val(i) && r.limbs_val(i) == IntBits::<BITS>::un_val(un, 0, i)
        {
            let ri = unsafe un[i];
            ghost let prev_r = r;
            r.set(i, ri);
            if i + 1 == nl && BITS % 64 != 0 {
                pow2_1();
                shr_zero(un[n - 1]);
                IntBits::<BITS>::knuth_unshift_top_lt(un, n, 0u64);
            }
            assert r.uval() == r.limbs_val(i + 1) && r.limbs_val(i + 1) == IntBits::<BITS>::un_val(un, 0, i + 1) by {
                prev_r.limbs_val_eq_uval_limb_zero(i);
                r.limbs_val_unchanged(&prev_r, i, i);
                r.limbs_val_update(&prev_r, i);
                r.limbs_val_step(i);
                mul_eq_r(r.limbs[i] as int - prev_r.limbs[i] as int, r.limbs[i] as int, base64(i as int));
                mul_eq_r(r.limbs[i] as int, ri as int, base64(i as int));
                IntBits::<BITS>::un_val_step(un, 0, i);
            };
        }
        return r;
    }

    @always_inline
    fn knuth_unshift_shift(un: &[u64; (BITS + 127) / 64], n: usize, s: u64) IntBits<BITS>
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && 1 <= s && s < 64
        requires un[n] == 0 && IntBits::<BITS>::un_val(un, 0, n) < pow_int(2, BITS as int) * pow_int(2, s as int)
        requires (un[0] & (1u64 << s) - 1) == 0
        ensures |r| r.valid() && r.uval() * pow_int(2, s as int) == IntBits::<BITS>::un_val(un, 0, n)
    {
        let nl = IntBits::<BITS>::nlimbs();
        ghost let ps = pow_int(2, s as int);
        ghost let mask: u64 = (1u64 << s) - 1;
        pow2_pos(s as int);
        let mut r = IntBits::<BITS>::zero();
        let mut i: usize = 0;
        while i < n
            invariant 0 <= i && i <= n && n <= nl && nl == IntBits::<BITS>::nlimbs() && r.valid()
            invariant r.uval() == r.limbs_val(i)
            invariant r.limbs_val(i) * ps == IntBits::<BITS>::un_val(un, 0, i) + if i == n {
                0u64
            } else {
                un[i] & mask
            } as int * base64(i as int)
            decreases n - i
        {
            let hi = unsafe un[i + 1] << 64 - s;
            let ri = unsafe un[i] >> s | hi;
            ghost let prev_r = r;
            r.set(i, ri);
            if i + 1 == nl && BITS % 64 != 0 {
                assert i + 1 == n && i == n - 1 && un[i + 1] == 0u64 && un[i] == un[n - 1] by {};
                zero_shl(64 - s);
                u64_bor_zero(un[i] >> s);
                assert hi == 0u64 && ri == un[n - 1] >> s by {};
                IntBits::<BITS>::knuth_unshift_top_lt(un, n, s);
            }
            assert r.limbs[i] == ri by {};
            ghost let r_next: u64 = if i + 1 == n {
                0u64
            } else {
                un[i + 1] & mask
            };
            assert (i + 1) as int == i as int + 1 by {};

            assert r.uval() == r.limbs_val(i + 1) && r.limbs_val(i + 1) * ps == IntBits::<BITS>::un_val(un, 0, i + 1) + r_next as int * base64(
                (i + 1) as int,
            ) by {
                prev_r.limbs_val_eq_uval_limb_zero(i);
                r.limbs_val_unchanged(&prev_r, i, i);
                mul_eq_r(r.limbs_val(i), prev_r.limbs_val(i), ps);
                r.limbs_val_update(&prev_r, i);
                r.limbs_val_step(i);
                mul_eq_r(r.limbs[i] as int - prev_r.limbs[i] as int, r.limbs[i] as int, base64(i as int));
                mul_eq_r(r.limbs[i] as int, ri as int, base64(i as int));
                IntBits::<BITS>::un_val_step(un, 0, i);
                IntBits::<BITS>::shr_limb_ident_hi(un[i], un[i + 1], s, hi, ri, mask, r_next);
                IntBits::<BITS>::div_pow2_step_int(
                    r.limbs_val(i),
                    ri as int,
                    IntBits::<BITS>::un_val(un, 0, i),
                    un[i] as int,
                    0,
                    (un[i] & mask) as int,
                    r_next as int,
                    ps,
                    i as int,
                );
                mul_eq_r(r.limbs_val(i + 1), r.limbs_val(i) + ri as int * base64(i as int), ps);
                mul_eq_r(base64((i + 1) as int), base64(i as int + 1), r_next as int);
            };
            i = i + 1;
        }
        assert i == n && r.uval() == r.limbs_val(i) by {};
        mul_eq_r(r.uval(), r.limbs_val(i), ps);
        return r;
    }

    @always_inline
    fn knuth_unshift(un: &[u64; (BITS + 127) / 64], n: usize, s: u64) IntBits<BITS>
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && s < 64
        requires un[n] == 0 && IntBits::<BITS>::un_val(un, 0, n) < pow_int(2, BITS as int) * pow_int(2, s as int)
        requires s != 0 ==> (un[0] & (1u64 << s) - 1) == 0
        ensures |r| r.valid() && r.uval() * pow_int(2, s as int) == IntBits::<BITS>::un_val(un, 0, n)
    {
        if s == 0 {
            pow2_1();
            return IntBits::<BITS>::knuth_unshift_copy(un, n);
        }
        return IntBits::<BITS>::knuth_unshift_shift(un, n, s);
    }

    lemma divmod_knuth_step_prep(
        un: &[u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        j: usize,
        n: usize,
        vtop: u64,
    )
        requires BITS >= 1 && BITS <= isize::MAX as usize && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j <= IntBits::<
            BITS
        >::nlimbs() - n
        requires vtop == vn[n - 1] && IntBits::<BITS>::un_val(un, j + 1, n) < IntBits::<BITS>::vn_val(vn, n)
        ensures IntBits::<BITS>::un_val(un, j, n + 1) < b64() * IntBits::<BITS>::vn_val(vn, n)
        ensures un[j + n] <= vtop
        ensures IntBits::<BITS>::un_val(un, 0, j + n + 1) == IntBits::<BITS>::un_val(un, 0, j) + IntBits::<BITS>::un_val(
            un,
            j,
            n + 1,
        ) * base64(j as int)
    {
        let V = IntBits::<BITS>::vn_val(vn, n);
        IntBits::<BITS>::un_val_split(un, 0, j, j + n + 1);
        IntBits::<BITS>::un_val_split(un, j, 1, n + 1);
        IntBits::<BITS>::un_val_bounds(un, j, 1);
        base64_small();
        let uhi = IntBits::<BITS>::un_val(un, j + 1, n);
        IntBits::<BITS>::un_val_bounds(un, j + 1, n);
        mul_eq_r(base64(1), b64(), uhi);
        mul_le_nn(uhi + 1, V, b64(), b64());
        assert (uhi + 1) * b64() == uhi * b64() + b64() by {};
        mul_comm(b64(), V);
        IntBits::<BITS>::un_val_step(un, j + 1, n - 1);
        IntBits::<BITS>::un_val_bounds(un, j + 1, n - 1);
        IntBits::<BITS>::vn_val_step(vn, n - 1);
        IntBits::<BITS>::vn_val_bounds(vn, n - 1);
        base64_pos((n - 1) as int);
        if un[j + n] > vtop {
            mul_le_nn(vtop as int + 1, un[j + n] as int, base64((n - 1) as int), base64((n - 1) as int));
        }
    }

    lemma divmod_knuth_post_prep(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        q: &IntBits<BITS>,
        un: &[u64; (BITS + 127) / 64],
        n: usize,
        s: u64,
        V: int,
    )
        requires self.valid() && divisor.valid() && q.valid() && 2 <= n && n <= IntBits::<BITS>::nlimbs() && s < 64
        requires V == divisor.uval() * pow_int(2, s as int)
        requires IntBits::<BITS>::un_val(un, 0, n) + q.limbs_val_hi(0) * base64(0) * V == self.uval() * pow_int(
            2,
            s as int,
        )
        requires IntBits::<BITS>::un_val(un, 0, n) < V
        ensures IntBits::<BITS>::un_val(un, 0, n) == (self.uval() - q.uval() * divisor.uval()) * pow_int(2, s as int)
        ensures IntBits::<BITS>::un_val(un, 0, n) < pow_int(2, BITS as int) * pow_int(2, s as int)
        ensures s != 0 ==> (un[0] & (1u64 << s) - 1) == 0
    {
        let ps = pow_int(2, s as int);
        pow2_pos(s as int);
        base64_small();
        divisor.uval_bounds();
        mul_le_nn(divisor.uval(), pow_int(2, BITS as int), ps, ps);
        q.limbs_val_hi_0();
        mul_eq_r(base64(0), 1, q.limbs_val_hi(0));
        mul_eq_r(q.limbs_val_hi(0) * base64(0), q.uval(), V);
        mul_eq_r(V, divisor.uval() * ps, q.uval());
        mul_assoc(q.uval(), divisor.uval(), ps);
        sub_mul_r(self.uval(), q.uval() * divisor.uval(), ps);
        if s != 0 {
            let k = self.uval() - q.uval() * divisor.uval();
            IntBits::<BITS>::un_val_split(un, 0, 1, n);
            IntBits::<BITS>::un_val_step(un, 0, 0);
            mul_eq_r(base64(0), 1, un[0] as int);
            let u_hi = IntBits::<BITS>::un_val(un, 1, n - 1);
            pow2_add(s as int, (64 - s) as int);
            pow2_64();
            let pr = pow_int(2, (64 - s) as int);
            mul_comm(ps, pr);
            mul_assoc(u_hi, pr, ps);
            mul_eq_r(b64(), pr * ps, u_hi);
            mul_eq_r(base64(1), b64(), u_hi);
            sub_mul_r(k, u_hi * pr, ps);
            mask_pow2_mod(un[0], s);
            div_mod_unique(un[0] as int, ps, k - u_hi * pr, 0);
        }
    }

    lemma divmod_knuth_post_done(su: int, du: int, qu: int, ru: int, un_rem: int, ps: int)
        requires ps >= 1 && un_rem < du * ps && un_rem == (su - qu * du) * ps && ru * ps == un_rem
        ensures ru < du && qu * du + ru == su
    {
        let rhs = su - qu * du;
        sub_mul_r(ru, rhs, ps);
        if ru > rhs {
            mul_le_nn(1, ru - rhs, 1, ps);
        }
        if rhs > ru {
            mul_le_nn(1, rhs - ru, 1, ps);
        }
        if ru >= du {
            mul_le_nn(du, ru, ps, ps);
        }
    }

    lemma divmod_knuth_init_ok(
        self: &IntBits<BITS>,
        q: &IntBits<BITS>,
        un: &[u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        m: usize,
        n: usize,
        s: u64,
    )
        requires self.valid() && q.valid() && q.uval() == 0 && 2 <= n && n <= m && m <= IntBits::<BITS>::nlimbs() && s < 64
        requires vn[n - 1] >= 0x8000000000000000u64
        requires un[m] == if s == 0 {
            0u64
        } else {
            self.limbs[m - 1] >> 64 - s
        }
        ensures IntBits::<BITS>::un_val(un, m - n + 1, n) < IntBits::<BITS>::vn_val(vn, n)
        ensures q.limbs_val(m - n + 1) == 0 && q.limbs_val_hi(m - n + 1) == 0
    {
        let vtop = vn[n - 1];
        if s != 0 {
            IntBits::<BITS>::shr_hi_lt_topbit(self.limbs[m - 1], s);
        }
        assert un[m] < vtop by {};
        IntBits::<BITS>::un_val_step(un, m - n + 1, n - 1);
        IntBits::<BITS>::un_val_bounds(un, m - n + 1, n - 1);
        IntBits::<BITS>::vn_val_step(vn, n - 1);
        IntBits::<BITS>::vn_val_bounds(vn, n - 1);
        base64_pos((n - 1) as int);
        mul_le_nn(un[m] as int + 1, vtop as int, base64((n - 1) as int), base64((n - 1) as int));

        assert (un[m] as int + 1) * base64((n - 1) as int) == un[m] as int * base64((n - 1) as int) + base64(
            (n - 1) as int,
        ) by {};
        q.limbs_val_split(m - n + 1);
        q.limbs_val_bounds(m - n + 1);
        q.limbs_val_hi_nonneg(m - n + 1);
        base64_pos((m - n + 1) as int);
        if q.limbs_val_hi(m - n + 1) > 0 {
            mul_le_nn(1, q.limbs_val_hi(m - n + 1), 1, base64((m - n + 1) as int));
        }
    }

    lemma divmod_knuth_step_finish(
        prev_q: &IntBits<BITS>,
        q: &IntBits<BITS>,
        un: &[u64; (BITS + 127) / 64],
        j: usize,
        n: usize,
        qhat: u64,
        u_pref: int,
        U: int,
        V: int,
        target: int,
    )
        requires prev_q.valid() && q.valid() && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j < IntBits::<BITS>::nlimbs() - n + 1
        requires prev_q.limbs[j] == 0 && prev_q.limbs_val(j) == 0 && q.limbs[j] == qhat
        requires forall k in 0..IntBits::<BITS>::nlimbs() { k == j || q.limbs[k] == prev_q.limbs[k] }
        requires IntBits::<BITS>::un_val(un, 0, j) == u_pref && IntBits::<BITS>::un_val(un, j, n) + qhat as int * V == U
        requires u_pref + U * base64(j as int) + prev_q.limbs_val_hi(j + 1) * base64((j + 1) as int) * V == target
        ensures q.limbs_val(j) == 0
        ensures IntBits::<BITS>::un_val(un, 0, j + n) + q.limbs_val_hi(j) * base64(j as int) * V == target
    {
        q.limbs_val_unchanged(prev_q, j, j);
        q.limbs_val_hi_set_zero_slot(prev_q, j);
        IntBits::<BITS>::un_val_split(un, 0, j, j + n);
        assert (j + 1) as int == j as int + 1 by {};
        mul_eq_r(base64((j + 1) as int), base64(j as int + 1), prev_q.limbs_val_hi(j + 1));
        mul_eq_r(
            prev_q.limbs_val_hi(j + 1) * base64((j + 1) as int),
            prev_q.limbs_val_hi(j + 1) * base64(j as int + 1),
            V,
        );
        IntBits::<BITS>::knuth_outer_finish_int(
            u_pref,
            U,
            IntBits::<BITS>::un_val(un, j, n),
            prev_q.limbs_val_hi(j + 1),
            qhat as int,
            V,
            target,
            j as int,
        );
        mul_eq_r(q.limbs_val_hi(j), prev_q.limbs_val_hi(j + 1) * b64() + qhat as int, base64(j as int));
        mul_eq_r(
            q.limbs_val_hi(j) * base64(j as int),
            (prev_q.limbs_val_hi(j + 1) * b64() + qhat as int) * base64(j as int),
            V,
        );
    }

    lemma divmod_knuth_q_slot_ok(prev_q: &IntBits<BITS>, q: &IntBits<BITS>, j: usize, qhat: u64)
        requires prev_q.valid() && j < IntBits::<BITS>::nlimbs() && j + 1 < IntBits::<BITS>::nlimbs() && prev_q.limbs_val(
            j + 1,
        ) == 0
        requires q.limbs[j] == qhat && forall k in 0..IntBits::<BITS>::nlimbs() {
            k == j || q.limbs[k] == prev_q.limbs[k]
        }
        ensures prev_q.limbs[j] == 0 && prev_q.limbs_val(j) == 0 && q.valid()
    {
        let nl = IntBits::<BITS>::nlimbs();
        prev_q.limbs_val_step(j);
        prev_q.limbs_val_bounds(j);
        base64_pos(j as int);
        if prev_q.limbs[j] != 0 {
            mul_le_nn(1, prev_q.limbs[j] as int, base64(j as int), base64(j as int));
        }
        if BITS % 64 != 0 {
            nlimbs_split(BITS);
            assert BITS / 64 == nl - 1 && j != BITS / 64 && q.limbs[BITS / 64] == prev_q.limbs[BITS / 64] by {};
        }
    }

    @inline
    fn divmod_knuth_loop(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        q: &mut IntBits<BITS>,
        un: &mut [u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        m: usize,
        n: usize,
        s: u64,
        vtop: u64,
        vnext: u64,
        vinv: u64,
    )
        requires self.valid() && divisor.valid() && q.valid()
        requires 2 <= n && n <= m && m <= IntBits::<BITS>::nlimbs() && s < 64
        requires IntBits::<BITS>::vn_val(vn, n) == divisor.uval() * pow_int(2, s as int)
        requires vtop == vn[n - 1] && vnext == vn[n - 2] && vtop >= 0x8000000000000000u64 && recip_ok(vtop, vinv)
        requires IntBits::<BITS>::un_val(un, 0, m + 1) + q.limbs_val_hi(m - n + 1) * base64((m - n + 1) as int) * IntBits::<
            BITS
        >::vn_val(vn, n) == self.uval() * pow_int(2, s as int)
        requires IntBits::<BITS>::un_val(un, m - n + 1, n) < IntBits::<BITS>::vn_val(vn, n)
        requires q.limbs_val(m - n + 1) == 0
        ensures q.valid() && un[n] == 0
        ensures IntBits::<BITS>::un_val(un, 0, n) < IntBits::<BITS>::vn_val(vn, n)
        ensures IntBits::<BITS>::un_val(un, 0, n) + q.limbs_val_hi(0) * base64(0) * IntBits::<BITS>::vn_val(vn, n) == self.uval() * pow_int(
            2,
            s as int,
        )
    {
        let nl = IntBits::<BITS>::nlimbs();
        ghost let ps = pow_int(2, s as int);
        ghost let V = IntBits::<BITS>::vn_val(vn, n);
        let mut j = m - n + 1;
        while j > 0
            invariant 0 <= j && j <= m - n + 1 && 2 <= n && n <= m && m <= nl && nl == IntBits::<BITS>::nlimbs()
            invariant V == IntBits::<BITS>::vn_val(vn, n) && V == divisor.uval() * ps && vtop == vn[n - 1] && vnext == vn[n - 2] && vtop >= 0x8000000000000000u64 && recip_ok(
                vtop,
                vinv,
            )
            invariant IntBits::<BITS>::un_val(un, 0, j + n) + q.limbs_val_hi(j) * base64(j as int) * V == self.uval() * ps
            invariant IntBits::<BITS>::un_val(un, j, n) < V
            invariant q.limbs_val(j) == 0 && q.valid()
            invariant j == 0 ==> un[n] == 0
            decreases j
        {
            ghost let j_old = j;
            ghost let q_hi_old = q.limbs_val_hi(j_old);
            j = j - 1;

            assert j + 1 == j_old && j + n + 1 == j_old + n && base64((j + 1) as int) == base64(j_old as int) && q.limbs_val_hi(
                j + 1,
            ) == q_hi_old && IntBits::<BITS>::un_val(un, 0, j + n + 1) + q.limbs_val_hi(j + 1) * base64((j + 1) as int) * V == self.uval() * ps by {
                mul_eq_r(q.limbs_val_hi(j + 1), q_hi_old, base64(j_old as int));
                mul_eq_r(base64((j + 1) as int), base64(j_old as int), q.limbs_val_hi(j + 1));
                mul_eq_r(q.limbs_val_hi(j + 1) * base64((j + 1) as int), q_hi_old * base64(j_old as int), V);
            };
            ghost let U = IntBits::<BITS>::un_val(un, j, n + 1);
            ghost let u_pref = IntBits::<BITS>::un_val(un, 0, j);
            IntBits::<BITS>::divmod_knuth_step_prep(un, vn, j, n, vtop);
            let mut qhat = IntBits::<BITS>::knuth_qhat_est(un, vn, j, n, vtop, vnext, vinv);
            qhat = IntBits::<BITS>::knuth_sub_addback(un, vn, j, n, qhat);
            assert j == 0 ==> j + n == n && un[n] == 0 by {};
            ghost let prev_q = *q;
            q.set_limb_raw(j, qhat);
            IntBits::<BITS>::divmod_knuth_q_slot_ok(&prev_q, q, j, qhat);

            assert prev_q.limbs_val_hi(j + 1) == q_hi_old && u_pref + U * base64(j as int) + prev_q.limbs_val_hi(j + 1) * base64(
                (j + 1) as int,
            ) * V == self.uval() * ps by {};
            IntBits::<BITS>::divmod_knuth_step_finish(&prev_q, q, un, j, n, qhat, u_pref, U, V, self.uval() * ps);
        }

        assert j == 0 && j + n == n && base64(j as int) == base64(0) && q.limbs_val_hi(j) == q.limbs_val_hi(0) && IntBits::<
            BITS
        >::un_val(un, 0, n) == IntBits::<BITS>::un_val(un, j, n) by {};
        mul_eq_r(q.limbs_val_hi(j), q.limbs_val_hi(0), base64(j as int));
        mul_eq_r(base64(j as int), base64(0), q.limbs_val_hi(0));
        mul_eq_r(q.limbs_val_hi(j) * base64(j as int), q.limbs_val_hi(0) * base64(0), V);
    }

    fn divmod_knuth(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        m: usize,
        n: usize,
        quot: &mut IntBits<BITS>,
        rem: &mut IntBits<BITS>,
    )
        requires self.valid() && divisor.valid()
        requires 2 <= n && n <= m && m <= IntBits::<BITS>::nlimbs()
        requires divisor.limbs[n - 1] != 0 && divisor.uval() == divisor.limbs_val(n)
        requires self.limbs[m - 1] != 0 && self.uval() == self.limbs_val(m)
        ensures quot.valid() && rem.valid()
        ensures rem.uval() < divisor.uval()
        ensures quot.uval() * divisor.uval() + rem.uval() == self.uval()
    {
        let mut q = IntBits::<BITS>::zero();
        // Normalized copies: the divisor in n limbs, the dividend in m + 1.
        let (s, _) = norm_u64(divisor.get(n - 1));
        let mut vn: [u64; (BITS + 63) / 64] = [0; (BITS + 63) / 64];
        let mut un: [u64; (BITS + 127) / 64] = [0; (BITS + 127) / 64];
        ghost let ps = pow_int(2, s as int);
        pow2_pos(s as int);
        IntBits::<BITS>::knuth_norm_v(divisor, &mut vn, n, s);
        self.knuth_norm_u(&mut un, m, s);
        let vtop = unsafe vn[n - 1];
        ghost let V = IntBits::<BITS>::vn_val(&vn, n);
        self.divmod_knuth_init_ok(&q, &un, &vn, m, n, s);
        let vinv = reciprocal(vtop);
        let vnext = unsafe vn[n - 2];
        self.divmod_knuth_loop(divisor, &mut q, &mut un, &vn, m, n, s, vtop, vnext, vinv);
        // The remainder: the low n limbs, shifted back.
        self.divmod_knuth_post_prep(divisor, &q, &un, n, s, V);
        let r = IntBits::<BITS>::knuth_unshift(&un, n, s);
        IntBits::<BITS>::divmod_knuth_post_done(
            self.uval(),
            divisor.uval(),
            q.uval(),
            r.uval(),
            IntBits::<BITS>::un_val(&un, 0, n),
            ps,
        );
        *quot = q;
        *rem = r;
    }

    @always_inline
    fn divmod_unsigned_1limb(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        quot: &mut IntBits<BITS>,
        rem: &mut IntBits<BITS>,
    )
        requires self.valid() && divisor.valid()
        requires divisor.limbs[0] != 0 && self.uval() == self.limbs_val(1) && divisor.uval() == divisor.limbs_val(1)
        ensures quot.valid() && rem.valid()
        ensures rem.uval() < divisor.uval() && quot.uval() * divisor.uval() + rem.uval() == self.uval()
    {
        let mut q = IntBits::<BITS>::zero();
        let mut r = IntBits::<BITS>::zero();
        let a0 = unsafe self.limbs[0];
        let d0 = unsafe divisor.limbs[0];
        let q0 = a0 / d0;
        let r0 = a0 % d0;
        u64_div_props(a0, d0);
        ghost let q_z = q;
        ghost let r_z = r;
        q.set_limb_raw(0, q0);
        r.set_limb_raw(0, r0);
        assert d0 >= 1 && q0 <= a0 && r0 < d0 && self.uval() == a0 as int && divisor.uval() == d0 as int by {
            self.limbs_val_1();
            divisor.limbs_val_1();
        };
        assert base64(0) == 1 && q.valid() && r.valid() by {
            if BITS < 64 {
                self.limb0_lt_pow2();
                divisor.limb0_lt_pow2();
            } else if BITS % 64 != 0 {
                nlimbs_split(BITS);
            }
        };
        assert q_z.limbs[0] == 0 && r_z.limbs[0] == 0 by {};
        assert r.uval() < divisor.uval() && q.uval() * divisor.uval() + r.uval() == self.uval() by {
            q.limbs_val_update(&q_z, 0);
            r.limbs_val_update(&r_z, 0);
            mul_eq_r(base64(0), 1, q.limbs[0] as int - q_z.limbs[0] as int);
            mul_eq_r(base64(0), 1, r.limbs[0] as int - r_z.limbs[0] as int);
            mul_eq_r(q.uval(), q0 as int, divisor.uval());
            mul_eq_r(divisor.uval(), d0 as int, q0 as int);
        };
        *quot = q;
        *rem = r;
    }

    @inline
    fn divmod_unsigned_128(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        quot: &mut IntBits<BITS>,
        rem: &mut IntBits<BITS>,
    )
        requires BITS == 128 && self.valid() && divisor.valid() && divisor.uval() != 0
        ensures quot.valid() && rem.valid()
        ensures rem.uval() < divisor.uval() && quot.uval() * divisor.uval() + rem.uval() == self.uval()
    {
        divisor.uval_bounds();
        let mut ql: u64 = 0;
        let mut qh: u64 = 0;
        let mut rl: u64 = 0;
        let mut rh: u64 = 0;
        assert divisor.limbs[0] != 0 || unsafe divisor.limbs[1] != 0 by {
            divisor.limbs_val_2();
            base64_small();
        };
        let a0 = self.get(0);
        let a1 = self.get(1);
        let d0 = divisor.get(0);
        let d1 = divisor.get(1);
        assert a0 == self.limbs[0] && a1 == unsafe self.limbs[1] && d0 == divisor.limbs[0] && d1 == unsafe divisor.limbs[1] by {};
        unsafe sc_i128_divmod(a0, a1, d0, d1, &mut ql, &mut qh, &mut rl, &mut rh);
        let ql_v = ql;
        let qh_v = qh;
        let rl_v = rl;
        let rh_v = rh;
        let mut q = IntBits::<BITS>::zero();
        q.set_limbs_2(ql_v, qh_v);
        let mut r = IntBits::<BITS>::zero();
        r.set_limbs_2(rl_v, rh_v);
        assert r.uval() < divisor.uval() && q.uval() * divisor.uval() + r.uval() == self.uval() by {
            q.limbs_val_2();
            r.limbs_val_2();
            self.limbs_val_2();
            divisor.limbs_val_2();
            base64_small();
            mul_eq_r((unsafe q.limbs[1]) as int, qh_v as int, b64());
            mul_eq_r((unsafe r.limbs[1]) as int, rh_v as int, b64());
            mul_eq_r(a1 as int, (unsafe self.limbs[1]) as int, b64());
            mul_eq_r(d1 as int, (unsafe divisor.limbs[1]) as int, b64());
            mul_eq_r(
                d0 as int + d1 as int * b64(),
                divisor.limbs[0] as int + (unsafe divisor.limbs[1]) as int * b64(),
                ql_v as int + qh_v as int * b64(),
            );
            mul_eq_r(
                q.uval(),
                ql_v as int + qh_v as int * b64(),
                divisor.limbs[0] as int + (unsafe divisor.limbs[1]) as int * b64(),
            );
            mul_eq_r(divisor.uval(), divisor.limbs[0] as int + (unsafe divisor.limbs[1]) as int * b64(), q.uval());
        };
        *quot = q;
        *rem = r;
    }

    // Long division by whole limbs: Knuth's Algorithm D (TAOCP vol. 2, 4.3.1; Hacker's Delight 9-2) in
    // base 2^64. The divisor is normalized (its top limb's high bit set) so each quotient limb's estimate
    // from the top two remainder limbs is at most 2 too large; a test against the next limb removes almost
    // every such case, and the rare one left shows as a borrow and is added back.
    fn divmod_unsigned(self: &IntBits<BITS>, divisor: &IntBits<BITS>, quot: &mut IntBits<BITS>, rem: &mut IntBits<BITS>)
        requires self.valid() && divisor.valid()
        panics if divisor.uval() == 0
        ensures quot.valid() && rem.valid()
        ensures divisor.uval() > 0 ==> rem.uval() < divisor.uval() && quot.uval() * divisor.uval() + rem.uval() == self.uval()
    {
        if divisor.is_zero() {
            unsafe sc_int_div_zero("attempt to divide by zero".ptr());
        }
        if BITS == 128 && use_i128() {
            self.divmod_unsigned_128(divisor, quot, rem);
            return;
        }
        let nl = IntBits::<BITS>::nlimbs();
        // Significant limbs of the divisor (at least 1) and of the dividend.
        let mut n = nl;
        while divisor.get(n - 1) == 0
            invariant 1 <= n && n <= nl && nl == IntBits::<BITS>::nlimbs() && divisor.uval() == divisor.limbs_val(n)
            decreases n
        {
            assert n > 1 && divisor.uval() == divisor.limbs_val(n - 1) by {
                divisor.limbs_val_step(n - 1);
                if n == 1 {
                    divisor.limbs_val_1();
                }
            };
            n = n - 1;
        }
        assert divisor.limbs[n - 1] != 0 by {};
        let mut m = nl;
        while m > 0 && self.get(m - 1) == 0
            invariant 0 <= m && m <= nl && nl == IntBits::<BITS>::nlimbs() && self.uval() == self.limbs_val(m)
            decreases m
        {
            assert self.uval() == self.limbs_val(m - 1) by {
                self.limbs_val_step(m - 1);
            };
            m = m - 1;
        }
        if m < n {
            let q = IntBits::<BITS>::zero();
            assert self.uval() < divisor.uval() by {
                self.limbs_val_bounds(m);
                divisor.uval_ge_limb(n - 1);
                base64_pos((n - 1) as int);
                mul_le_nn(1, divisor.limbs[n - 1] as int, base64((n - 1) as int), base64((n - 1) as int));
                base64_add(m as int, (n - 1 - m) as int);
                base64_pos(m as int);
                base64_pos((n - 1 - m) as int);
                mul_le_nn(base64(m as int), base64(m as int), 1, base64((n - 1 - m) as int));
            };
            *quot = q;
            *rem = *self;
            return;
        }
        // One limb each: one machine division.
        if m == 1 {
            self.divmod_unsigned_1limb(divisor, quot, rem);
            return;
        }
        // Single-limb divisor fast paths: d == 1, power of 2, or streaming 1-limb division without normalizing arrays.
        if n == 1 {
            self.divmod_one_limb(divisor, m, quot, rem);
            return;
        }
        self.divmod_knuth(divisor, m, n, quot, rem);
    }

    lemma divmod_pow2_step_ok(
        self: &IntBits<BITS>,
        prev_q: &IntBits<BITS>,
        q: &IntBits<BITS>,
        i: usize,
        qi: u64,
        d0: u64,
        sh: u64,
        r0: u64,
        mask: u64,
        r_next: u64,
    )
        requires self.valid() && prev_q.valid() && q.valid() && i < IntBits::<BITS>::nlimbs() && 1 <= sh && sh < 64
        requires d0 as int == pow_int(2, sh as int) && prev_q.uval() == prev_q.limbs_val(i)
        requires q.limbs[i] == qi && forall k in 0..IntBits::<BITS>::nlimbs() {
            k == i || q.limbs[k] == prev_q.limbs[k]
        }
        requires prev_q.limbs_val(i) * d0 as int + r0 as int == self.limbs_val(i) + (self.limbs[i] & mask) as int * base64(
            i as int,
        )
        requires qi as int * pow_int(2, sh as int) + (self.limbs[i] & mask) as int == self.limbs[i] as int + r_next as int * b64()
        ensures q.uval() == q.limbs_val(i + 1)
        ensures q.limbs_val(i + 1) * d0 as int + r0 as int == self.limbs_val(i + 1) + r_next as int * base64(
            (i + 1) as int,
        )
    {
        prev_q.limbs_val_eq_uval_limb_zero(i);
        q.limbs_val_unchanged(prev_q, i, i);
        mul_eq_r(q.limbs_val(i), prev_q.limbs_val(i), d0 as int);
        q.limbs_val_update(prev_q, i);
        q.limbs_val_step(i);
        mul_eq_r(q.limbs[i] as int - prev_q.limbs[i] as int, q.limbs[i] as int, base64(i as int));
        mul_eq_r(q.limbs[i] as int, qi as int, base64(i as int));
        self.limbs_val_step(i);
        mul_eq_r(d0 as int, pow_int(2, sh as int), qi as int);
        assert (i + 1) as int == i as int + 1 by {};
        IntBits::<BITS>::div_pow2_step_int(
            q.limbs_val(i),
            qi as int,
            self.limbs_val(i),
            self.limbs[i] as int,
            r0 as int,
            (self.limbs[i] & mask) as int,
            r_next as int,
            d0 as int,
            i as int,
        );
        mul_eq_r(q.limbs_val(i + 1), q.limbs_val(i) + qi as int * base64(i as int), d0 as int);
        mul_eq_r(base64((i + 1) as int), base64(i as int + 1), r_next as int);
    }

    lemma divmod_pow2_top_ok(self: &IntBits<BITS>, q: &IntBits<BITS>, i: usize, m: usize, sh: u64, hi: u64, qi: u64)
        requires self.valid() && i < m && m <= IntBits::<BITS>::nlimbs() && 1 <= sh && sh < 64
        requires i + 1 >= m ==> hi == 0u64
        requires qi == (self.limbs[i] >> sh | hi)
        requires q.limbs[i] == if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            qi & IntBits::<BITS>::top_mask()
        } else {
            qi
        }
        ensures q.limbs[i] == qi
    {
        if i + 1 == IntBits::<BITS>::nlimbs() && BITS % 64 != 0 {
            nlimbs_split(BITS);
            u64_bor_zero(self.limbs[i] >> sh);
            shr_le(self.limbs[i], sh);

            assert hi == 0u64 && qi == self.limbs[i] >> sh && i == BITS / 64 && self.limbs[i] == self.limbs[BITS / 64] && qi <= self.limbs[BITS / 64] && qi as int < pow_int(
                2,
                (BITS % 64) as int,
            ) by {};
            IntBits::<BITS>::mask_top_eq_if_lt(qi);
        }
    }

    @always_inline
    fn divmod_one_limb_pow2_shift(self: &IntBits<BITS>, m: usize, d0: u64, sh: u64, r0: u64) IntBits<BITS>
        requires self.valid() && 1 <= m && m <= IntBits::<BITS>::nlimbs() && 1 <= sh && sh < 64
        requires d0 == 1u64 << sh && d0 as int == pow_int(2, sh as int) && r0 == (self.limbs[0] & d0 - 1)
        requires self.uval() == self.limbs_val(m)
        ensures |q| q.valid() && q.uval() * d0 as int + r0 as int == self.uval()
    {
        let nl = IntBits::<BITS>::nlimbs();
        let mut q = IntBits::<BITS>::zero();
        pow2_1();
        pow2_mono(1, sh as int);
        assert d0 >= 2u64 by {};
        ghost let mask: u64 = d0 - 1;
        assert mask == (1u64 << sh) - 1 && base64(0) == 1 by {};
        assert q.limbs_val(0) * d0 as int + r0 as int == self.limbs_val(0) + (self.limbs[0] & mask) as int * base64(0) by {
            mul_eq_r(base64(0), 1, r0 as int);
        };
        let mut i: usize = 0;
        while i < m
            invariant 0 <= i && i <= m && m <= nl && q.valid() && q.uval() == q.limbs_val(i)
            invariant q.limbs_val(i) * d0 as int + r0 as int == self.limbs_val(i) + if i < m {
                self.limbs[i] & mask
            } else {
                0u64
            } as int * base64(i as int)
            decreases m - i
        {
            let mut next_l: u64 = 0;
            let mut hi: u64 = 0;
            if i + 1 < m {
                next_l = self.get(i + 1);
                hi = next_l << 64 - sh;
            }
            let ai = self.get(i);
            let qi = ai >> sh | hi;
            assert ai == self.limbs[i] && (i + 1 < m ==> next_l == self.limbs[i + 1]) by {};
            ghost let prev_q = q;
            q.set(i, qi);
            self.divmod_pow2_top_ok(&q, i, m, sh, hi, qi);
            ghost let r_next: u64 = if i + 1 < m {
                self.limbs[i + 1] & mask
            } else {
                0u64
            };
            IntBits::<BITS>::shr_limb_ident_hi(ai, next_l, sh, hi, qi, mask, r_next);
            assert qi as int * pow_int(2, sh as int) + (self.limbs[i] & mask) as int == self.limbs[i] as int + r_next as int * b64() by {};
            self.divmod_pow2_step_ok(&prev_q, &q, i, qi, d0, sh, r0, mask, r_next);
            i = i + 1;
        }
        assert i == m && q.uval() == q.limbs_val(i) by {};
        mul_eq_r(q.uval(), q.limbs_val(i), d0 as int);
        return q;
    }

    @always_inline
    fn divmod_one_limb_pow2(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        m: usize,
        d0: u64,
        quot: &mut IntBits<BITS>,
        rem: &mut IntBits<BITS>,
    )
        requires self.valid() && divisor.valid() && 1 <= m && m <= IntBits::<BITS>::nlimbs()
        requires d0 == divisor.limbs[0] && d0 >= 1 && (d0 & d0 - 1) == 0
        requires divisor.uval() == d0 as int && self.uval() == self.limbs_val(m)
        ensures quot.valid() && rem.valid()
        ensures rem.uval() < divisor.uval() && quot.uval() * divisor.uval() + rem.uval() == self.uval()
    {
        let mut r = IntBits::<BITS>::zero();
        let sh = d0.trailing_zeros() as u64;
        IntBits::<BITS>::pow2_ctz_ident(d0, sh);
        let r0 = self.get(0) & d0 - 1;
        band_le_right(self.get(0), d0 - 1);
        ghost let r_z = r;
        r.set(0, r0);
        assert base64(0) == 1 && r_z.limbs[0] == 0 && r0 < d0 by {};
        assert r.uval() == r0 as int && r0 < d0 by {
            if BITS < 64 {
                divisor.limb0_lt_pow2();
                IntBits::<BITS>::mask_top_eq_if_lt(r0);
            }
            r.limbs_val_update(&r_z, 0);
            mul_eq_r(base64(0), 1, r.limbs[0] as int - r_z.limbs[0] as int);
        };
        if sh == 0 {
            pow2_1();
            mul_eq_r(divisor.uval(), 1, self.uval());
            *quot = *self;
        } else {
            *quot = self.divmod_one_limb_pow2_shift(m, d0, sh, r0);
        }
        *rem = r;
    }

    @inline
    fn divmod_one_limb_gen(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        d0: u64,
        quot: &mut IntBits<BITS>,
        rem: &mut IntBits<BITS>,
    )
        requires self.valid() && divisor.valid() && d0 == divisor.limbs[0] && d0 >= 2 && divisor.uval() == d0 as int
        ensures quot.valid() && rem.valid()
        ensures rem.uval() < divisor.uval() && quot.uval() * divisor.uval() + rem.uval() == self.uval()
    {
        let mut q = IntBits::<BITS>::zero();
        let mut r = IntBits::<BITS>::zero();
        let (s, vtop) = norm_u64(d0);
        let vinv = reciprocal(vtop);
        let r0 = self.divmod_limb(s, vtop, vinv, &mut q);
        ghost let r_z = r;
        r.set(0, r0);
        IntBits::<BITS>::bits_width_ok();
        nlimbs_split(BITS);
        if BITS < 64 {
            divisor.limb0_lt_pow2();
            IntBits::<BITS>::mask_top_eq_if_lt(r0);
        }
        assert base64(0) == 1 && r_z.limbs[0] == 0 && r.limbs[0] == r0 by {};
        r.limbs_val_update(&r_z, 0);
        mul_eq_r(base64(0), 1, r.limbs[0] as int - r_z.limbs[0] as int);
        mul_eq_r((vtop >> s) as int, divisor.uval(), q.uval());
        assert r.uval() == r0 as int by {};
        assert r.uval() < divisor.uval() by {};
        assert q.uval() * divisor.uval() + r.uval() == self.uval() by {};
        *quot = q;
        *rem = r;
    }

    @always_inline
    fn divmod_one_limb(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        m: usize,
        quot: &mut IntBits<BITS>,
        rem: &mut IntBits<BITS>,
    )
        requires self.valid() && divisor.valid()
        requires 1 <= m && m <= IntBits::<BITS>::nlimbs()
        requires divisor.limbs[0] != 0 && divisor.uval() == divisor.limbs_val(1) && self.uval() == self.limbs_val(m)
        ensures quot.valid() && rem.valid()
        ensures rem.uval() < divisor.uval() && quot.uval() * divisor.uval() + rem.uval() == self.uval()
    {
        let d0 = unsafe divisor.limbs[0];
        assert divisor.uval() == d0 as int && d0 >= 1 by {
            divisor.limbs_val_1();
        };
        if d0 == 1 {
            mul_eq_r(divisor.uval(), 1, self.uval());
            *quot = *self;
            *rem = IntBits::<BITS>::zero();
            return;
        }
        if (d0 & d0 - 1) == 0 {
            self.divmod_one_limb_pow2(divisor, m, d0, quot, rem);
            return;
        }
        self.divmod_one_limb_gen(divisor, d0, quot, rem);
    }

    lemma limbs_val_hi_step_down(self: &IntBits<BITS>, k: usize)
        requires k < IntBits::<BITS>::nlimbs()
        ensures self.limbs_val_hi(k) == self.limbs_val_hi(k + 1) * b64() + self.limbs[k] as int
    {
        self.limbs_val_split(k);
        self.limbs_val_split(k + 1);
        self.limbs_val_step(k);
        base64_pos(k as int);
        let bk = base64(k as int);
        let h1 = self.limbs_val_hi(k + 1);
        assert base64((k + 1) as int) == b64() * bk by {};
        mul_eq_r(base64((k + 1) as int), b64() * bk, h1);
        mul_assoc(h1, b64(), bk);
        let rhs = h1 * b64() + self.limbs[k] as int;
        assert rhs * bk == h1 * b64() * bk + self.limbs[k] as int * bk && (self.limbs_val_hi(k) - rhs) * bk == 0 by {};
        if self.limbs_val_hi(k) > rhs {
            mul_le_nn(1, self.limbs_val_hi(k) - rhs, 1, bk);
        }
        if rhs > self.limbs_val_hi(k) {
            mul_le_nn(1, rhs - self.limbs_val_hi(k), 1, bk);
        }
    }

    lemma limbs_val_hi_set_zero_slot(self: &IntBits<BITS>, prev: &IntBits<BITS>, k: usize)
        requires k < IntBits::<BITS>::nlimbs() && prev.limbs[k] == 0
        requires forall j in 0..IntBits::<BITS>::nlimbs() { j == k || self.limbs[j] == prev.limbs[j] }
        ensures self.limbs_val_hi(k) == prev.limbs_val_hi(k + 1) * b64() + self.limbs[k] as int
    {
        self.limbs_val_update(prev, k);
        self.limbs_val_unchanged(prev, k, k);
        self.limbs_val_split(k);
        prev.limbs_val_split(k);
        prev.limbs_val_hi_step_down(k);
        base64_pos(k as int);
        let bk = base64(k as int);
        let rhs = prev.limbs_val_hi(k) + self.limbs[k] as int;
        assert rhs * bk == prev.limbs_val_hi(k) * bk + self.limbs[k] as int * bk && (self.limbs_val_hi(k) - rhs) * bk == 0 by {};
        if self.limbs_val_hi(k) > rhs {
            mul_le_nn(1, self.limbs_val_hi(k) - rhs, 1, bk);
        }
        if rhs > self.limbs_val_hi(k) {
            mul_le_nn(1, rhs - self.limbs_val_hi(k), 1, bk);
        }
    }

    lemma shr_hi_lt_topbit(x: u64, s: u64)
        requires 1 <= s && s < 64
        ensures x >> 64 - s < 0x8000000000000000u64
        ensures (x >> 64 - s) as int < pow_int(2, s as int)
    {
        shl_u64_split(x, s);
        pow2_mono(s as int, 63);
        pow2_64();
        assert pow_int(2, 64) == 2 * pow_int(2, 63) && pow_int(2, 63) == 0x8000000000000000u64 as int by {};
    }

    lemma div_limb_u0_bv(x: u64, lo_src: u64, s: u64, has_lo: bool)
        requires s < 64
        ensures if s != 0 && has_lo {
            x << s | lo_src >> 64 - s
        } else {
            x << s
        } as int + if s == 0 {
            0u64
        } else {
            x >> 64 - s
        } as int * b64() == x as int * pow_int(2, s as int) + if s != 0 && has_lo {
            lo_src >> 64 - s
        } else {
            0u64
        } as int
    {
        if s == 0 {
            assert pow_int(2, 0) == 1 && x << 0u64 == x by {};
        } else {
            shl_u64_split(x, s);
            if has_lo {
                shl_u64_split(lo_src, s);
                or_shl_add(x, s, lo_src >> 64 - s);
            }
        }
    }

    lemma shr_u64_div_pow2(rem: u64, s: u64)
        requires s < 64
        ensures (rem >> s) as int == rem as int / pow_int(2, s as int)
        ensures (rem >> s) as int * pow_int(2, s as int) <= rem as int && rem as int < ((rem >> s) as int + 1) * pow_int(
            2,
            s as int,
        )
    {
        if s == 0 {
            assert pow_int(2, 0) == 1 && rem >> 0u64 == rem by {};
        } else {
            mask_pow2_mod(rem, s);
        }
    }

    lemma div_limb_step_int(
        s_hi1: int,
        s_limb: int,
        c_hi: int,
        c_lo: int,
        q_hi1: int,
        q_k: int,
        rem_old: int,
        rem_new: int,
        u0: int,
        dn: int,
        ps: int,
    )
        requires s_hi1 * ps + c_hi == q_hi1 * dn + rem_old
        requires u0 + c_hi * b64() == s_limb * ps + c_lo
        requires q_k * dn + rem_new == rem_old * b64() + u0
        ensures (s_hi1 * b64() + s_limb) * ps + c_lo == (q_hi1 * b64() + q_k) * dn + rem_new
    {
        mul_eq_r(s_hi1 * ps + c_hi, q_hi1 * dn + rem_old, b64());
        assert (s_hi1 * ps + c_hi) * b64() == s_hi1 * ps * b64() + c_hi * b64() && (q_hi1 * dn + rem_old) * b64() == q_hi1 * dn * b64() + rem_old * b64() by {};
        mul_assoc(s_hi1, ps, b64());
        mul_assoc(s_hi1, b64(), ps);
        assert ps * b64() == b64() * ps by {};
        mul_eq_r(ps * b64(), b64() * ps, s_hi1);
        mul_assoc(q_hi1, dn, b64());
        mul_assoc(q_hi1, b64(), dn);
        assert dn * b64() == b64() * dn by {};
        mul_eq_r(dn * b64(), b64() * dn, q_hi1);
        assert (s_hi1 * b64() + s_limb) * ps == s_hi1 * b64() * ps + s_limb * ps && (q_hi1 * b64() + q_k) * dn == q_hi1 * b64() * dn + q_k * dn by {};
    }

    lemma div_limb_finish_int(su: int, qu: int, d: int, dn: int, rem: int, r_shr: int, ps: int)
        requires ps >= 1 && d >= 1 && dn == d * ps && 0 <= rem && rem < dn && 0 <= su && 0 <= qu
        requires su * ps == qu * dn + rem
        requires r_shr == rem / ps
        ensures r_shr < d && qu * d + r_shr == su && r_shr * ps == rem
    {
        mul_eq_r(dn, d * ps, qu);
        mul_assoc(qu, d, ps);
        assert (su - qu * d) * ps == su * ps - qu * d * ps && rem == (su - qu * d) * ps by {};
        let k = su - qu * d;
        assert 0 <= k && k < d by {
            if k < 0 {
                mul_le_nn(1, -k, 1, ps);
            }
            if k >= d {
                mul_le_nn(d, k, ps, ps);
            }
        };
        div_mod_unique(rem, ps, k, 0);
    }

    lemma valid_from_uval_lt(self: &IntBits<BITS>)
        requires BITS >= 1 && BITS <= isize::MAX as usize && self.uval() < pow_int(2, BITS as int)
        ensures self.valid()
    {
        if BITS % 64 != 0 {
            let ti = BITS / 64;
            let m = BITS % 64;
            width_pow2_split(BITS as int);
            self.uval_ge_limb(ti);
            base64_pos(ti as int);
            pow2_pos(m as int);
            if self.limbs[ti] as int >= pow_int(2, m as int) {
                mul_le_nn(base64(ti as int), base64(ti as int), pow_int(2, m as int), self.limbs[ti] as int);
                assert self.limbs[ti] as int * base64(ti as int) == base64(ti as int) * self.limbs[ti] as int by {};
            }
        }
    }

    lemma divmod_limb_init_ok(self: &IntBits<BITS>, q: &IntBits<BITS>, n: usize, s: u64, dn: u64, rem: u64)
        requires self.valid() && q.valid() && q.uval() == 0 && 1 <= n && n <= IntBits::<BITS>::nlimbs() && s < 64 && dn >= 0x8000000000000000u64
        requires forall k in n..IntBits::<BITS>::nlimbs() { self.limbs[k] == 0 }
        requires rem == if s == 0 {
            0u64
        } else {
            self.limbs[n - 1] >> 64 - s
        }
        ensures rem < dn && self.limbs_val_hi(n) == 0 && q.limbs_val_hi(n) == 0 && q.limbs_val(n) == 0
    {
        let nl = IntBits::<BITS>::nlimbs();
        if s != 0 {
            IntBits::<BITS>::shr_hi_lt_topbit(self.limbs[n - 1], s);
        }
        self.limbs_val_tail_zero(n, nl);
        self.limbs_val_split(n);
        self.limbs_val_hi_nonneg(n);
        q.limbs_val_split(n);
        q.limbs_val_bounds(n);
        q.limbs_val_hi_nonneg(n);
        base64_pos(n as int);
        if self.limbs_val_hi(n) > 0 {
            mul_le_nn(1, self.limbs_val_hi(n), 1, base64(n as int));
        }
        if q.limbs_val_hi(n) > 0 {
            mul_le_nn(1, q.limbs_val_hi(n), 1, base64(n as int));
        }
    }

    lemma divmod_limb_post_ok(self: &IntBits<BITS>, q: &IntBits<BITS>, s: u64, d: u64, dn: u64, rem: u64, r: u64)
        requires self.valid() && s < 64 && dn >= 0x8000000000000000u64 && rem < dn && d == dn >> s && d >= 1u64 && r == rem >> s
        requires d as int * pow_int(2, s as int) == dn as int
        requires self.limbs_val_hi(0) * pow_int(2, s as int) == q.limbs_val_hi(0) * dn as int + rem as int
        ensures q.valid() && r < d && q.uval() * d as int + r as int == self.uval()
    {
        let nl = IntBits::<BITS>::nlimbs();
        self.limbs_val_hi_0();
        q.limbs_val_hi_0();
        mul_eq_r(self.limbs_val_hi(0), self.uval(), pow_int(2, s as int));
        mul_eq_r(q.limbs_val_hi(0), q.uval(), dn as int);
        self.uval_bounds();
        q.limbs_val_bounds(nl);
        IntBits::<BITS>::shr_u64_div_pow2(rem, s);
        IntBits::<BITS>::div_limb_finish_int(
            self.uval(),
            q.uval(),
            d as int,
            dn as int,
            rem as int,
            r as int,
            pow_int(2, s as int),
        );
        mul_le_nn(q.uval(), q.uval(), 1, d as int);
        q.valid_from_uval_lt();
    }

    // Divide by a one-limb divisor d, returning the remainder: the path digit formatting takes. The
    // divisor comes normalized, `dn` = d << s with its top bit set, with `v` its reciprocal, so a caller
    // dividing by one d many times computes them once; each quotient limb is one `div2by1_pre` on the
    // dividend shifted by s, over the limbs up to its top nonzero one.
    fn divmod_limb(self: &IntBits<BITS>, s: u64, dn: u64, v: u64, quot: &mut IntBits<BITS>) u64
        requires self.valid() && s < 64 && dn >= 0x8000000000000000u64
        requires (dn >> s) as int * pow_int(2, s as int) == dn as int
        requires recip_ok(dn, v)
        ensures |r| quot.valid() && r < dn >> s
        ensures |r| quot.uval() * (dn >> s) as int + r as int == self.uval()
    {
        let mut q = IntBits::<BITS>::zero();
        let n = self.len();
        let nl = IntBits::<BITS>::nlimbs();
        ghost let d = dn >> s;
        pow2_pos(s as int);
        assert d >= 1u64 by {
            if d == 0 {
                assert d as int * pow_int(2, s as int) == 0 && dn as int >= 1 by {};
            }
        };
        if n == 0 {
            *quot = q;
            self.limbs_val_tail_zero(0, nl);
            return 0;
        }
        // The shifted dividend's limb past the top: below 2^s, so below dn.
        let mut rem = if s == 0 {
            0u64
        } else {
            unsafe self.limbs[n - 1] >> 64 - s
        };
        self.divmod_limb_init_ok(&q, n, s, dn, rem);
        let mut i = n;
        while i > 0
            invariant 0 <= i && i <= n && n <= nl && nl == IntBits::<BITS>::nlimbs()
            invariant rem < dn && q.limbs_val(i) == 0
            invariant self.limbs_val_hi(i) * pow_int(2, s as int) + if s == 0 || i == 0 {
                0u64
            } else {
                self.limbs[i - 1] >> 64 - s
            } as int == q.limbs_val_hi(i) * dn as int + rem as int
            decreases i
        {
            ghost let i_old = i;
            let rem_old = rem;
            ghost let q_hi1 = q.limbs_val_hi(i_old);
            i = i - 1;

            assert i + 1 == i_old && self.limbs_val_hi(i + 1) * pow_int(2, s as int) + if s == 0 {
                0u64
            } else {
                self.limbs[i] >> 64 - s
            } as int == q_hi1 * dn as int + rem_old as int by {
                mul_eq_r(self.limbs_val_hi(i + 1), self.limbs_val_hi(i_old), pow_int(2, s as int));
            };
            let mut u0 = unsafe self.limbs[i] << s;
            if s != 0 && i > 0 {
                u0 = u0 | unsafe self.limbs[i - 1] >> 64 - s;
            }
            let qi = div2by1_pre(rem_old, u0, dn, v, &mut rem);
            ghost let prev_q = q;
            q.set_limb_raw(i, qi);
            assert prev_q.limbs_val_hi(i + 1) == q_hi1 && prev_q.limbs[i] == 0 && prev_q.limbs_val(i) == 0 by {
                prev_q.limbs_val_step(i);
                prev_q.limbs_val_bounds(i);
                base64_pos(i as int);
                if prev_q.limbs[i] != 0 {
                    mul_le_nn(1, prev_q.limbs[i] as int, base64(i as int), base64(i as int));
                }
            };

            assert q.limbs_val(i) == 0 && self.limbs_val_hi(i) * pow_int(2, s as int) + if s == 0 || i == 0 {
                0u64
            } else {
                self.limbs[i - 1] >> 64 - s
            } as int == q.limbs_val_hi(i) * dn as int + rem as int by {
                q.limbs_val_unchanged(&prev_q, i, i);
                q.limbs_val_hi_set_zero_slot(&prev_q, i);
                self.limbs_val_hi_step_down(i);
                mul_eq_r(prev_q.limbs_val_hi(i + 1), q_hi1, dn as int);
                IntBits::<BITS>::div_limb_u0_bv(
                    self.limbs[i],
                    if i > 0 {
                        self.limbs[i - 1]
                    } else {
                        0u64
                    },
                    s,
                    i > 0,
                );
                IntBits::<BITS>::div_limb_step_int(
                    self.limbs_val_hi(i + 1),
                    self.limbs[i] as int,
                    if s == 0 {
                        0u64
                    } else {
                        self.limbs[i] >> 64 - s
                    } as int,
                    if s != 0 && i > 0 {
                        self.limbs[i - 1] >> 64 - s
                    } else {
                        0u64
                    } as int,
                    prev_q.limbs_val_hi(i + 1),
                    qi as int,
                    rem_old as int,
                    rem as int,
                    u0 as int,
                    dn as int,
                    pow_int(2, s as int),
                );
                mul_eq_r(
                    self.limbs_val_hi(i),
                    self.limbs_val_hi(i + 1) * b64() + self.limbs[i] as int,
                    pow_int(2, s as int),
                );
                mul_eq_r(q.limbs_val_hi(i), prev_q.limbs_val_hi(i + 1) * b64() + qi as int, dn as int);
            };
        }
        let r = rem >> s;
        assert i == 0 && self.limbs_val_hi(i) == self.limbs_val_hi(0) && q.limbs_val_hi(i) == q.limbs_val_hi(0) by {};
        mul_eq_r(self.limbs_val_hi(i), self.limbs_val_hi(0), pow_int(2, s as int));
        mul_eq_r(q.limbs_val_hi(i), q.limbs_val_hi(0), dn as int);
        self.divmod_limb_post_ok(&q, s, d, dn, rem, r);
        *quot = q;
        return r;
    }

    // The limbs in reverse order, each bit-reversed (`bits`) or byte-reversed, then shifted down by the
    // unused top bits: the whole width reversed.
    const fn reversed(self: &IntBits<BITS>, bits: bool) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut r = IntBits::<BITS>::zero();
        for i in 0..n {
            let v = unsafe self.limbs[i];
            unsafe r.limbs[n - 1 - i] = if bits {
                rev64(v)
            } else {
                bswap64(v)
            };
        }
        let a = (n * 64 - BITS) as u64;
        if a != 0 {
            for i in 0..n
                invariant i == n ==> r.limbs[n - 1] as int < pow_int(2, (BITS % 64) as int)
            {
                let cur = unsafe r.limbs[i];
                let hi = if i + 1 < n {
                    unsafe r.limbs[i + 1] << 64 - a
                } else {
                    0u64
                };
                unsafe r.limbs[i] = cur >> a | hi;
                if i + 1 == n {
                    let k = (BITS % 64) as u64;
                    assert a == 64 - k && hi == 0u64 && k as int == (BITS % 64) as int && r.limbs[n - 1] == cur >> a by {};
                    shr_top_lt_pow2(cur, k);
                }
            }
        }
        return r;
    }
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

// UInt<BITS>: the unsigned view.

/// An unsigned integer `BITS` wide. Overflow traps or wraps with the build profile, exactly as in the
/// built-in unsigned types; `wrapping_*`, `checked_*` and `saturating_*` give the other answers.
pub struct UInt<const BITS: usize>
    invariant self.bits.valid()
{
    bits: IntBits<BITS>,
}

extend<const BITS: usize> UInt<BITS> {
    /// Mathematical non-negative integer value of this unsigned wide integer.
    pub spec fn uval(self: &UInt<BITS>) int {
        return self.bits.uval();
    }

    /// The width in bits, bytes and 64-bit limbs. Compile-time constants: each is a `const fn` over the
    /// type's own generic argument, so a call folds to a literal in the emitted C.
    pub const fn bits() usize
        ensures |r| r == BITS
    {
        return BITS;
    }

    /// Bytes needed to hold the value: ceil(BITS / 8).
    pub const fn bytes() usize
        ensures |r| r as int == (BITS as int + 7) / 8
    {
        return BITS / 8 + (BITS % 8 + 7) / 8;
    }

    /// 64-bit limbs of storage: ceil(BITS / 64).
    pub const fn limbs() usize
        ensures |r| r as int == (BITS as int + 63) / 64
    {
        return IntBits::<BITS>::nlimbs();
    }

    // The only places `bits` is named from outside this type's own methods: a wrapper's field belongs
    // to that wrapper, so the signed view goes through these rather than reaching into the unsigned one.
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

    /// The value 0.
    pub const fn zero() UInt<BITS>
        ensures |r| r.uval() == 0
    {
        return UInt::<BITS> { bits: IntBits::<BITS>::zero() };
    }

    /// The value 1.
    pub const fn one() UInt<BITS>
        ensures |r| r.uval() == 1
    {
        let b = IntBits::<BITS>::from_u64(1);
        pow2_1();
        pow2_mono(1, BITS as int);
        div_mod_unique(1, pow_int(2, BITS as int), 0, 1);
        return UInt::<BITS> { bits: b };
    }

    /// The largest value: every bit set.
    pub const fn max() UInt<BITS>
        ensures |r| r.uval() == pow_int(2, BITS as int) - 1
    {
        return UInt::<BITS> { bits: IntBits::<BITS>::zero().bit_not() };
    }

    /// The smallest value (0 for unsigned).
    pub const fn min() UInt<BITS>
        ensures |r| r.uval() == 0
    {
        return UInt::<BITS>::zero();
    }

    /// The value of `v`, truncated to BITS.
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

    /// The low 64 bits, discarding the rest: the `as u64` of a wide value.
    pub const fn to_u64(self: &UInt<BITS>) u64 {
        return unsafe self.bits.limbs[0];
    }

    /// Limb `i`, least significant first; 0 past the top.
    @inline
    pub const fn limb(self: &UInt<BITS>, i: usize) u64
        ensures |r| (i >= UInt::<BITS>::limbs() ==> r == 0) && (i < UInt::<BITS>::limbs() ==> r == self.bits.limbs[i])
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if i >= n {
            return 0;
        }
        return unsafe self.bits.limbs[i];
    }

    /// Overwrite limb `i`; bits past the width are masked off.
    pub const fn set_limb(self: &mut UInt<BITS>, i: usize, v: u64) {
        self.bits.set(i, v);
    }

    /// True when every bit is clear.
    pub const fn is_zero(self: &UInt<BITS>) bool
        ensures |r| r == (self.uval() == 0)
    {
        return self.bits.is_zero();
    }

    /// True when bit `i` (0 = least significant) is set; false for `i >= BITS`.
    pub const fn bit(self: &UInt<BITS>, i: usize) bool {
        return self.bits.bit(i) != 0;
    }

    /// Bits needed to represent the value: 0 for zero, otherwise one past the highest set bit.
    pub const fn bit_length(self: &UInt<BITS>) usize
        ensures |r| r <= BITS && r == 0 == (self.uval() == 0)
    {
        self.bits.uval_bounds();
        let tb = self.bits.top_bit();
        return (tb + 1) as usize;
    }

    /// Zero bits above the most significant set bit (BITS for zero).
    pub const fn leading_zeros(self: &UInt<BITS>) usize
        ensures |r| r <= BITS && r + self.bit_length() == BITS
    {
        return BITS - self.bit_length();
    }

    /// Number of set bits.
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

    /// Number of clear bits.
    pub const fn count_zeros(self: &UInt<BITS>) usize
        ensures |r| r <= BITS
    {
        return BITS - self.count_ones();
    }

    /// Zero bits below the least significant set bit (BITS for zero).
    pub const fn trailing_zeros(self: &UInt<BITS>) usize
        ensures |r| r <= BITS
    {
        let nl = BITS / 64 + (BITS % 64 + 63) / 64;
        for i in 0..nl
            invariant 0 <= i && i <= nl && nl == UInt::<BITS>::limbs()
        {
            let l = unsafe self.bits.limbs[i];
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

    /// Rotation at the type's own width: bits leaving one end come back in at the other, so a partial
    /// width rotates through exactly BITS positions, not through a limb's 64.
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

    /// Bits rotated right by `amount` modulo BITS.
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

    /// Byte order reversed. Bytes are a claim about layout, so this exists only for whole-byte widths.
    pub const fn swap_bytes(self: &UInt<BITS>) UInt<BITS> {
        static_assert(BITS % 8 == 0, "swap_bytes needs a whole number of bytes");
        return UInt::<BITS> { bits: self.bits.reversed(false) };
    }

    /// Bit order reversed over the full width.
    pub const fn reverse_bits(self: &UInt<BITS>) UInt<BITS> {
        return UInt::<BITS> { bits: self.bits.reversed(true) };
    }

    /// True for exactly one set bit.
    pub const fn is_power_of_two(self: &UInt<BITS>) bool {
        return self.count_ones() == 1;
    }

    /// The smallest power of two at or above the value. Panics when that power is 2^BITS, one past the
    /// top of the range: `checked_next_power_of_two` answers None there instead.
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

    /// The smallest power of two not below `self`; None when it does not fit.
    pub fn checked_next_power_of_two(self: &UInt<BITS>) Option<UInt<BITS>>
        ensures |r| self.uval() <= 1 ==> r.is_some()
    {
        let one = UInt::<BITS>::one();
        if self.bits.cmp_unsigned(&one.bits) <= 0 {
            return Some(one);
        }
        // For a value above one, the answer is 1 << bit_length(value - 1): exactly the value when it
        // already is a power of two, the next one otherwise.
        let n = self.wrapping_sub(&one).bit_length();
        if n >= BITS {
            return None;
        }
        return Some(one.shl(n));
    }

    /// Addition modulo 2^BITS.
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

    /// Subtraction modulo 2^BITS.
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

    /// Multiplication modulo 2^BITS.
    pub fn wrapping_mul(self: &UInt<BITS>, other: &UInt<BITS>) UInt<BITS>
        ensures |r| r.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
    {
        let mut o = false;
        return UInt::<BITS> { bits: self.bits.mul_wrap(&other.bits, &mut o) };
    }

    /// Two's-complement negation modulo 2^BITS.
    pub fn wrapping_neg(self: &UInt<BITS>) UInt<BITS>
        ensures |r| (self.uval() == 0 ==> r.uval() == 0) && (self.uval() > 0 ==> r.uval() == pow_int(2, BITS as int) - self.uval())
    {
        return UInt::<BITS> { bits: self.bits.negate() };
    }

    /// The low and high halves of the full product: `hi` receives the top `BITS`, the low ones are
    /// returned. Nothing is lost, and no wider type has to exist for it.
    pub fn widening_mul(self: &UInt<BITS>, other: &UInt<BITS>, hi: &mut UInt<BITS>) UInt<BITS>
        ensures |lo| lo.uval() + hi.uval() * pow_int(2, BITS as int) == self.uval() * other.uval()
    {
        IntBits::<{BITS * 2}>::bits_width_ok();
        let mut h = IntBits::<BITS>::zero();
        let lo = self.bits.mul_full(&other.bits, &mut h);
        *hi = UInt::<BITS>::from_bits(h);
        return UInt::<BITS>::from_bits(lo);
    }

    /// The widening conversion between widths: a `UInt<M>` read as a `UInt<BITS>` at least as wide. The
    /// compiler applies it implicitly wherever a `UInt<BITS>` is expected, exactly as a narrower built-in
    /// integer widens to a wider one; a narrowing M is rejected where the copy would lose limbs.
    pub const fn widen<const M: usize>(v: &UInt<M>) UInt<BITS> {
        static_assert(M <= BITS, "widen: the target must be at least as wide as the source");
        let mut r = UInt::<BITS>::zero();
        for i in 0..UInt::<M>::limbs() {
            r.set_limb(i, v.limb(i));
        }
        return r;
    }

    /// The value as a double, rounded ONCE: the top 64 bits are taken with a sticky bit; any dropped
    /// low bit ORed into the bottom, so the single u64 conversion rounds exactly as converting the
    /// full value would. Accumulating limb by limb instead would round at every step. Values past f64's
    /// range become infinity, as the built-in conversions do: the scaling by powers of two after the one
    /// rounding is exact up to that overflow. A scale of 2^1100 from u >= 2^63 is past 2^1024 already,
    /// so at most 18 steps scale.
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

    /// The same, to f32: the u64 carrier holds every bit that can matter for a 24-bit mantissa too, and
    /// past 2^128 the result is infinite.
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

    /// The integer part of a double, SATURATING: NaN and everything below zero give zero, values at or
    /// past 2^BITS give max(). The top limb k comes from four halvings of the range (a finite double is
    /// below 2^1024, so k <= 15); then each limb from the top, p = 2^(64 j), is floor(rest / p), and rest -
    /// limb p is exact, because the limb's bits are bits of rest. 53 significant bits span at most two
    /// limbs, so the steps end at a zero rest.
    pub const fn from_f64(v: f64) UInt<BITS> {
        if !(v == v) || v < 1.0 {
            return UInt::<BITS>::zero();
        }
        if v > 1.7976931348623157e308 {
            // Infinity, past every width.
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

    /// What `expr as uN` means for these types, with exactly C's cast semantics: truncate when the
    /// target is narrower, extend when wider: by zero here, and by the sign in `cast_signed`, because
    /// extension follows the SOURCE's signedness. `as` dispatches to whichever the operand fits; the pair
    /// is named by source rather than overloaded so the two monomorphize to distinct symbols. Not applied
    /// implicitly: an implicit conversion must be lossless, and these deliberately are not.
    pub const fn cast_unsigned<const M: usize>(v: &UInt<M>) UInt<BITS> {
        let mut r = UInt::<BITS>::zero();
        for i in 0..UInt::<BITS>::limbs() {
            if i < UInt::<M>::limbs() {
                r.set_limb(i, v.limb(i));
            }
        }
        return r;
    }

    /// Sign-extend or truncate an Int<M> into this width.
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
        // A source width that ends inside a limb keeps its own top bits zero, so the sign must also
        // fill the rest of that boundary limb.
        if fill != 0 && M % 64 != 0 && M < BITS {
            r.set_limb(M / 64, v.limb(M / 64) | fill << (M % 64) as u64);
        }
        return r;
    }

    /// The same full product as ONE value twice as wide. `{BITS * 2}` is a const-generic EXPRESSION: the
    /// result's width is computed from the receiver's when the call is monomorphized. The wider type is
    /// instantiated because this call asks for it, not because the method exists: otherwise every width
    /// would demand the next one without end.
    pub fn full_mul(self: &UInt<BITS>, other: &UInt<BITS>) UInt<{BITS * 2}>
        ensures |r| r.uval() == self.uval() * other.uval()
    {
        IntBits::<{BITS * 2}>::bits_width_ok();
        return UInt::<{BITS * 2}>::from_bits(self.bits.mul_double(&other.bits));
    }

    /// The sum, or None on overflow.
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

    /// The difference, or None on overflow.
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

    /// The product, or None on overflow.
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

    /// The sum, clamped to the range.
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

    /// The difference, clamped to the range.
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

    /// The product, clamped to the range.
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

    /// The wrapped sum and whether it overflowed.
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

    /// The wrapped difference and whether it overflowed.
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

    /// The wrapped product and whether it overflowed.
    pub fn overflowing_mul(self: &UInt<BITS>, other: &UInt<BITS>) (UInt<BITS>, bool)
        ensures |r| r.1 == self.uval() * other.uval() >= pow_int(2, BITS as int)
        ensures |r| r.0.uval() == self.uval() * other.uval() % pow_int(2, BITS as int)
    {
        let mut o = false;
        let r = UInt::<BITS> { bits: self.bits.mul_wrap(&other.bits, &mut o) };
        return (r, o);
    }

    /// Exponentiation by squaring. Overflow traps or wraps like the operators; `checked_pow` reports it
    /// instead.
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

    /// Exponentiation by squaring modulo 2^BITS.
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

    /// `self` to the power `exp`, or None on overflow.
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
                // The last squaring feeds nothing: its overflow would be a false alarm.
                break;
            }
            base = base.mul_wrap(&base, &mut over);
            if over {
                return None;
            }
        }
        return Some(UInt::<BITS> { bits: acc });
    }

    /// |self - other|: the smaller subtracted from the larger, which wrapping arithmetic makes exact.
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

    /// Quotient and remainder in one pass: the division routine runs once, which `div` and `rem`
    /// separately would not.
    pub fn divmod(self: &UInt<BITS>, other: &UInt<BITS>, rem: &mut UInt<BITS>) UInt<BITS>
        panics if other.uval() == 0
        ensures |q| other.uval() > 0 ==> rem.uval() < other.uval() && q.uval() * other.uval() + rem.uval() == self.uval()
    {
        other.bits.uval_bounds();
        let mut q = IntBits::<BITS>::zero();
        let mut r = IntBits::<BITS>::zero();
        self.bits.divmod_unsigned(&other.bits, &mut q, &mut r);
        *rem = UInt::<BITS> { bits: r };
        return UInt::<BITS> { bits: q };
    }

    /// The quotient, or None for a zero divisor.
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
        let q = self.divmod(other, &mut r);
        r.bits.uval_bounds();
        assert (q.uval() + 1) * other.uval() == q.uval() * other.uval() + other.uval() by {};
        return Some(q);
    }

    /// The remainder, or None for a zero divisor.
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
        let _ = self.divmod(other, &mut r);
        return Some(r);
    }

    // Serialization at the value's own width: bytes() = (BITS + 7) / 8 bytes, a partial top byte
    // carrying the remaining bits. Slices rather than fixed arrays, so any buffer serves; `to_*`
    // panics on one too short (a silent truncation would be a wrong VALUE), `from_*` reads at most
    // bytes() and masks anything past the width, so a round-trip is exact.

    /// Write the value little-endian into `out`, which must hold `bytes()` bytes.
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

    /// The value of little-endian bytes `b` (short input is zero-extended, extra bytes ignored).
    pub const fn from_le_bytes(b: []u8) UInt<BITS> {
        let mut nb = UInt::<BITS>::bytes();
        if b.len() < nb {
            // Missing high bytes read as the zeros they are.
            nb = b.len();
        }
        let mut r = UInt::<BITS>::zero();
        for i in 0..nb {
            let li = i / 8;
            r.bits.set(li, r.bits.get(li) | b[i] as u64 << (i % 8 * 8) as u64);
        }
        return r;
    }

    /// Write the value big-endian into `out`, which must hold `bytes()` bytes.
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

    /// The value of big-endian bytes `b` (short input is zero-extended, extra bytes ignored).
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

    /// Decimal digits. Repeated division by a single limb, which is the cheap path through the divider.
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
        // 10^19 has its top bit set (`leading_zeros() == 0`), so no normalization shift is needed.
        const BIG: u64 = 10000000000000000000;
        let v = reciprocal(BIG);
        // `log10(2) < 1/3`, so `BITS / 3 + 2` strictly exceeds the decimal digit count of `2^BITS - 1`.
        // Rounding up to a multiple of 19 guarantees `pos >= 19` on every chunk, including the top one.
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
        out.push_bytes(unsafe Slice::<u8> { ptr: unsafe (p + pos), len: cap - pos });
    }

    // Append the digits in `radix` (2..=36, `a`-`z` past 9) to `out`: written from the end of a buffer of
    // BITS + 1 bytes (a BITS-bit value has at most BITS digits in a radix of 2 or more, zero one), so they
    // come out most significant first, then appended with one exact reservation. Each division is by the
    // largest power of the radix one limb holds (10^19 for decimal), so one pass over the limbs yields
    // that many digits, in u64 arithmetic.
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
        // Every byte the copy reads is written first.
        let mut buf = Uninit::<[u8; BITS + 1]> { none: 0 };
        let mut cur = self.bits;
        // The current chunk's remainder, its digits written (k: none started), and whether it is the top.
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
            // A chunk below the top one is k digits, its leading zeros included; the top one stops at
            // its top nonzero digit.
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
        out.push_bytes(unsafe Slice::<u8> { ptr: unsafe (p + (BITS + 1 - n)), len: n });
    }

    /// Parse decimal digits. `None` on an empty string, a non-digit, or a value too wide to represent.
    pub fn from_str(s: str) Option<UInt<BITS>> {
        // Radix 10 rejects every letter, as a decimal parse must.
        return UInt::<BITS>::from_str_radix(s, 10);
    }

    /// Digits in any radix from 2 to 36, `a`-`z` past 9; repeated single-limb division, like `to_string`.
    /// Panics on a radix outside that range: the caller wrote it, so it is a bug, not an input.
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

    /// Parse digits in any radix from 2 to 36, either letter case. `None` on an empty string, a digit
    /// outside the radix, a radix outside the range, or a value too wide to represent.
    pub fn from_str_radix(s: str, radix: u32) Option<UInt<BITS>> {
        if radix < 2 || radix > 36 || s.len() == 0 {
            return None;
        }
        // Digits gather in a u64 `c`, `m` the radix to their count, and fold into the wide value once m
        // could not take another digit, or at the end: one pass over the limbs per limb of digits. The value
        // only grows, so an overflow at a fold is an overflow of the whole.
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

// Operators. `+`, `-` and `*` trap or wrap on overflow with the build profile, and `/` and `%` panic on a
// zero divisor, which is what the built-in unsigned types do. The contract prover reads `from`, `eq`,
// `cmp`, the arithmetic, bit and shift operators of `UInt` and `Int` as these integer operations
// (`wide_kind` in src/prove/prove.spc): a change of their meaning changes what it proves.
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

/// `From<u64>` is what lets a `UInt<BITS>` stand where the built-in integers do: an integer literal or a
/// `u64` value converts implicitly at an assignment, an argument or an operand, exactly as a narrower
/// built-in widens to a wider one.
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

/// Logical right shift: the only kind an unsigned value has.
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
        let _ = self.divmod(other, &mut r);
        return r;
    }
}

extend<const BITS: usize> UInt<BITS> as Eq {
    /// The same encoding.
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

// The chunks of limbs `0..n` of `b`, each as a `u64`: what a wide integer's `hash_into` writes.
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

    /// Every limb, least significant first.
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

// Int<BITS>: the signed view.

/// A two's-complement signed integer `BITS` wide. Overflow traps or wraps with the build profile, exactly
/// as in the built-in signed types; `wrapping_*`, `checked_*` and `saturating_*` give the other answers.
pub struct Int<const BITS: usize>
    invariant self.bits.valid()
{
    bits: IntBits<BITS>,
}

extend<const BITS: usize> Int<BITS> {
    /// Mathematical signed two's-complement value of this wide integer.
    pub spec fn sval(self: &Int<BITS>) int {
        return self.bits.sval();
    }

    /// The width in bits.
    pub const fn bits() usize
        ensures |r| r == BITS
    {
        return BITS;
    }

    /// Bytes needed to hold the value: ceil(BITS / 8).
    pub const fn bytes() usize
        ensures |r| r as int == (BITS as int + 7) / 8
    {
        return BITS / 8 + (BITS % 8 + 7) / 8;
    }

    /// 64-bit limbs of storage: ceil(BITS / 64).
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

    /// The value 0.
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

    /// The value 1.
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

    /// The most negative value: the sign bit alone. Its magnitude has no positive counterpart, which is
    /// what makes `MIN.abs()` and `MIN / -1` overflow.
    pub const fn min() Int<BITS> {
        let mut b = IntBits::<BITS>::zero();
        b.set_bit(BITS - 1, true);
        return Int::<BITS> { bits: b };
    }

    /// The largest value.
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

    /// Sign-extended from a 64-bit value, so a negative one stays negative at any width.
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
            unsafe b.limbs[0] = v as u64 & IntBits::<BITS>::top_mask();
            assert b.valid() by {
                mask_pow2_mod(v as u64, (BITS % 64) as u64);
                assert BITS / 64 == 0 && BITS % 64 == BITS && b.limbs[BITS / 64] == b.limbs[0] && IntBits::<BITS>::top_mask() == (1u64 << (BITS % 64) as u64) - 1 by {};
            };
            return Int::<BITS> { bits: b };
        }
        let l0 = v as u64;
        unsafe b.limbs[0] = l0;
        if v < 0 {
            let n = BITS / 64 + (BITS % 64 + 63) / 64;
            if n == 4 && BITS % 64 == 0 {
                unsafe b.limbs[1] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[2] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[3] = 0xFFFFFFFFFFFFFFFF;
                return Int::<BITS> { bits: b };
            }
            if n == 9 && BITS % 64 == 0 {
                unsafe b.limbs[1] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[2] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[3] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[4] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[5] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[6] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[7] = 0xFFFFFFFFFFFFFFFF;
                unsafe b.limbs[8] = 0xFFFFFFFFFFFFFFFF;
                return Int::<BITS> { bits: b };
            }
            if BITS % 64 != 0 {
                assert BITS / 64 >= 1 && BITS / 64 < IntBits::<BITS>::nlimbs() by {
                    nlimbs_split(BITS);
                };
                unsafe b.limbs[BITS / 64] = 0;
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
                    unsafe b.limbs[i] = IntBits::<BITS>::top_mask();
                    if BITS % 64 != 0 {
                        shl1_eq_pow2((BITS % 64) as u64);
                        assert i == BITS / 64 && b.limbs[BITS / 64] as int < pow_int(2, (BITS % 64) as int) by {};
                    }
                } else {
                    if BITS % 64 != 0 {
                        assert i < BITS / 64 && i != BITS / 64 by {};
                    }
                    unsafe b.limbs[i] = 0xFFFFFFFFFFFFFFFF;
                }
            }
            return Int::<BITS> { bits: b };
        }
        if BITS % 64 != 0 {
            assert BITS / 64 >= 1 && BITS / 64 < IntBits::<BITS>::nlimbs() by {
                nlimbs_split(BITS);
            };
            unsafe b.limbs[BITS / 64] = 0;
            assert b.valid() && b.limbs[0] == l0 by {
                pow2_pos((BITS % 64) as int);
            };
        }
        return Int::<BITS> { bits: b };
    }

    /// The low 64 bits as a signed value, discarding the rest; a width below 64 sign-extends from its
    /// own top bit, so the value survives the trip.
    pub const fn to_i64(self: &Int<BITS>) i64 {
        if BITS < 64 {
            let sh = (64 - BITS) as u64;
            return (unsafe self.bits.limbs[0] << sh) as i64 >> sh as i64;
        }
        return (unsafe self.bits.limbs[0]) as i64;
    }

    // Whether the value fits in an `i64`: every limb past the first is the first's sign.
    pub const fn in_i64(self: &Int<BITS>) bool
        ensures |_| true
    {
        let fill = ((unsafe self.bits.limbs[0]) as i64 >> 63) as u64;
        let n = Int::<BITS>::limbs();
        if n == 4 {
            return (unsafe self.bits.limbs[1] ^ fill | unsafe self.bits.limbs[2] ^ fill | unsafe self.bits.limbs[3] ^ fill) == 0;
        }
        if n == 9 {
            return (unsafe self.bits.limbs[1] ^ fill | unsafe self.bits.limbs[2] ^ fill | unsafe self.bits.limbs[3] ^ fill | unsafe self.bits.limbs[4] ^ fill | unsafe self.bits.limbs[5] ^ fill | unsafe self.bits.limbs[6] ^ fill | unsafe self.bits.limbs[7] ^ fill | unsafe self.bits.limbs[8] ^ fill) == 0;
        }
        for i in 1..n {
            if unsafe self.bits.limbs[i] != fill {
                return false;
            }
        }
        return true;
    }

    /// Limb `i` (little-endian); 0 past the top.
    @inline
    pub const fn limb(self: &Int<BITS>, i: usize) u64
        ensures |r| (i >= Int::<BITS>::limbs() ==> r == 0) && (i < Int::<BITS>::limbs() ==> r == self.bits.limbs[i])
    {
        let n = BITS / 64 + (BITS % 64 + 63) / 64;
        if i >= n {
            return 0;
        }
        return unsafe self.bits.limbs[i];
    }

    /// Overwrite limb `i`; bits past the width are masked off.
    pub const fn set_limb(self: &mut Int<BITS>, i: usize, v: u64) {
        self.bits.set(i, v);
    }

    /// True when every bit is clear.
    pub const fn is_zero(self: &Int<BITS>) bool
        ensures |r| r == (self.bits.uval() == 0)
    {
        return self.bits.is_zero();
    }

    /// The sign bit: the top bit of the top limb.
    pub const fn is_negative(self: &Int<BITS>) bool {
        return (unsafe self.bits.limbs[(BITS - 1) / 64] >> ((BITS - 1) % 64) as u64 & 1u64) != 0;
    }

    /// True when bit `i` (0 = least significant) is set; false for `i >= BITS`.
    pub const fn bit(self: &Int<BITS>, i: usize) bool {
        return self.bits.bit(i) != 0;
    }

    /// Number of set bits.
    pub const fn count_ones(self: &Int<BITS>) usize
        ensures |r| r <= BITS
    {
        return self.to_unsigned().count_ones();
    }

    /// Number of clear bits.
    pub const fn count_zeros(self: &Int<BITS>) usize
        ensures |r| r <= BITS
    {
        return BITS - self.count_ones();
    }

    /// Zero bits above the most significant set bit (BITS for zero).
    pub const fn leading_zeros(self: &Int<BITS>) usize
        ensures |r| r <= BITS
    {
        return self.to_unsigned().leading_zeros();
    }

    /// Zero bits below the least significant set bit (BITS for zero).
    pub const fn trailing_zeros(self: &Int<BITS>) usize
        ensures |r| r <= BITS
    {
        let nl = BITS / 64 + (BITS % 64 + 63) / 64;
        for i in 0..nl
            invariant 0 <= i && i <= nl && nl == Int::<BITS>::limbs()
        {
            let l = unsafe self.bits.limbs[i];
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

    /// Bits rotated left by `amount` modulo BITS.
    pub const fn rotate_left(self: &Int<BITS>, amount: usize) Int<BITS> {
        let u = self.to_unsigned().rotate_left(amount);
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Bits rotated right by `amount` modulo BITS.
    pub const fn rotate_right(self: &Int<BITS>, amount: usize) Int<BITS> {
        let u = self.to_unsigned().rotate_right(amount);
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Byte order reversed over the `bytes()` storage bytes.
    pub const fn swap_bytes(self: &Int<BITS>) Int<BITS> {
        let u = self.to_unsigned().swap_bytes();
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Bit order reversed over the full width.
    pub const fn reverse_bits(self: &Int<BITS>) Int<BITS> {
        let u = self.to_unsigned().reverse_bits();
        return Int::<BITS>::from_unsigned(&u);
    }

    /// -1, 0 or 1 by the value's sign.
    pub const fn signum(self: &Int<BITS>) Int<BITS> {
        if self.is_negative() {
            return Int::<BITS>::from_i64(-1);
        }
        if self.is_zero() {
            return Int::<BITS>::zero();
        }
        return Int::<BITS>::one();
    }

    /// |self - other| as the UNSIGNED width: the true distance always fits there, which is exactly
    /// what a signed return could not promise (MIN.abs_diff(MAX) is one past the signed top).
    pub fn abs_diff(self: &Int<BITS>, other: &Int<BITS>) UInt<BITS> {
        if self.cmp(other) >= 0 {
            return self.wrapping_sub(other).to_unsigned();
        }
        return other.wrapping_sub(self).to_unsigned();
    }

    /// The widening conversion between widths, SIGN-EXTENDING: the source's sign fills every limb above
    /// it, so a negative value stays the same number. Applied implicitly, as the built-in signed types are.
    pub const fn widen<const M: usize>(v: &Int<M>) Int<BITS> {
        static_assert(M <= BITS, "widen: the target must be at least as wide as the source");
        let mut r = Int::<BITS>::zero();
        let fill = if v.is_negative() {
            0xFFFFFFFFFFFFFFFFu64
        } else {
            0u64
        };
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

    /// The value as a double, through the magnitude: MIN needs no special case, because negating it
    /// wraps back to itself and its unsigned reading IS the magnitude.
    pub fn to_f64(self: &Int<BITS>) f64 {
        if self.is_negative() {
            return 0.0 - self.wrapping_neg().to_unsigned().to_f64();
        }
        return self.to_unsigned().to_f64();
    }

    /// Nearest f32 (round-to-nearest-even; huge values become infinity).
    pub fn to_f32(self: &Int<BITS>) f32 {
        if self.is_negative() {
            return 0.0f32 - self.wrapping_neg().to_unsigned().to_f32();
        }
        return self.to_unsigned().to_f32();
    }

    /// The integer part of a double, SATURATING at min()/max(); NaN gives zero.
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
            // Magnitude 2^(BITS-1) reads as MIN unsigned, and negating MIN wraps back to MIN: exact.
            return Int::<BITS>::from_unsigned(&mag).wrapping_neg();
        }
        let mag = UInt::<BITS>::from_f64(v);
        if !(mag < lim) {
            return Int::<BITS>::max();
        }
        return Int::<BITS>::from_unsigned(&mag);
    }

    /// `expr as iN`, with C's cast semantics: truncate when narrower, extend per the SOURCE's
    /// signedness when wider. Named by source rather than overloaded so the two monomorphize to
    /// distinct symbols; not applied implicitly.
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

    /// Zero-extend or truncate a UInt<M> into this width.
    pub const fn cast_unsigned<const M: usize>(v: &UInt<M>) Int<BITS> {
        let mut r = Int::<BITS>::zero();
        for i in 0..Int::<BITS>::limbs() {
            if i < UInt::<M>::limbs() {
                r.set_limb(i, v.limb(i));
            }
        }
        return r;
    }

    /// The same bits read as unsigned: a negative value becomes its two's-complement magnitude.
    pub const fn to_unsigned(self: &Int<BITS>) UInt<BITS>
        ensures |r| r.bits == self.bits
    {
        return UInt::<BITS>::from_bits(self.bits);
    }

    /// Reinterpret the bits of a same-width UInt.
    pub const fn from_unsigned(v: &UInt<BITS>) Int<BITS>
        ensures |r| r.bits == v.bits
    {
        return Int::<BITS>::from_bits(v.raw());
    }

    // The limb code is the unsigned one: two's complement makes these bit-identical.

    /// Addition modulo 2^BITS.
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

    /// Subtraction modulo 2^BITS.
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

    /// Multiplication modulo 2^BITS.
    pub fn wrapping_mul(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        ensures |r| r.bits.uval() == self.bits.uval() * other.bits.uval() % pow_int(2, BITS as int)
    {
        let mut o = false;
        return Int::<BITS> { bits: self.bits.mul_wrap(&other.bits, &mut o) };
    }

    /// Two's-complement negation modulo 2^BITS.
    pub fn wrapping_neg(self: &Int<BITS>) Int<BITS>
        ensures |r| (self.bits.uval() == 0 ==> r.bits.uval() == 0) && (self.bits.uval() > 0 ==> r.bits.uval() == pow_int(
            2,
            BITS as int,
        ) - self.bits.uval())
    {
        return Int::<BITS> { bits: self.bits.negate() };
    }

    /// Signed addition overflows exactly when both operands share a sign and the result does not.
    pub fn checked_add(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>> {
        let r = self.wrapping_add(other);
        let sa = self.is_negative();
        let sb = other.is_negative();
        if sa == sb && r.is_negative() != sa {
            return None;
        }
        return Some(r);
    }

    /// And subtraction exactly when the operands' signs differ and the result does not match the first.
    pub fn checked_sub(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>> {
        let r = self.wrapping_sub(other);
        let sa = self.is_negative();
        let sb = other.is_negative();
        if sa != sb && r.is_negative() != sa {
            return None;
        }
        return Some(r);
    }

    /// The negation, or None for MIN.
    pub fn checked_neg(self: &Int<BITS>) Option<Int<BITS>> {
        let mn = Int::<BITS>::min();
        if self.eq(&mn) {
            // MIN has no positive counterpart.
            return None;
        }
        return Some(self.wrapping_neg());
    }

    /// The product, or None on overflow.
    pub fn checked_mul(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>> {
        let mut over = false;
        let r = self.mul_over(other, &mut over);
        if over {
            return None;
        }
        return Some(r);
    }

    // The wrapped product and whether it overflowed, from one multiplication of the magnitudes: their
    // unsigned product must not overflow, and a nonzero result must carry the expected sign (a positive
    // product below 2^(BITS-1), a negative one at most that). The wrapped magnitude product, negated
    // for a negative result, is the wrapped signed product.
    fn mul_over(self: &Int<BITS>, other: &Int<BITS>, overflow: *mut bool) Int<BITS> {
        if BITS > 128 {
            let nl = IntBits::<BITS>::nlimbs();
            let a0 = self.bits.get(0);
            let b0 = other.bits.get(0);
            let a_fill = if a0 >> 63 != 0 {
                0xFFFFFFFFFFFFFFFFu64
            } else {
                0u64
            };
            let b_fill = if b0 >> 63 != 0 {
                0xFFFFFFFFFFFFFFFFu64
            } else {
                0u64
            };
            let mut small = true;
            for i in 1..nl {
                if self.bits.get(i) != a_fill || other.bits.get(i) != b_fill {
                    small = false;
                    break;
                }
            }
            if small {
                let aneg = a_fill != 0;
                let bneg = b_fill != 0;
                let ma = if aneg {
                    0u64.wrapping_sub(a0)
                } else {
                    a0
                };
                let mb = if bneg {
                    0u64.wrapping_sub(b0)
                } else {
                    b0
                };
                let mut hi: u64 = 0;
                let lo = mul_wide(ma, mb, &mut hi);
                let mut r = Int::<BITS>::zero();
                r.bits.set(0, lo);
                r.bits.set(1, hi);
                if aneg != bneg && (lo != 0 || hi != 0) {
                    r = r.wrapping_neg();
                }
                unsafe *overflow = false;
                return r;
            }
        }
        let neg = self.is_negative() != other.is_negative();
        // Two's-complement magnitudes: MIN's is 2^(BITS-1), which the unsigned reading holds exactly.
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

    /// The sum, clamped to the range.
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

    /// The difference, clamped to the range.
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

    /// The product, clamped to the range.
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

    /// The wrapped sum and whether it overflowed.
    pub fn overflowing_add(self: &Int<BITS>, other: &Int<BITS>) (Int<BITS>, bool) {
        let r = self.wrapping_add(other);
        let sa = self.is_negative();
        return (r, sa == other.is_negative() && r.is_negative() != sa);
    }

    /// The wrapped difference and whether it overflowed.
    pub fn overflowing_sub(self: &Int<BITS>, other: &Int<BITS>) (Int<BITS>, bool) {
        let r = self.wrapping_sub(other);
        let sa = self.is_negative();
        return (r, sa != other.is_negative() && r.is_negative() != sa);
    }

    /// The wrapped product and whether it overflowed.
    pub fn overflowing_mul(self: &Int<BITS>, other: &Int<BITS>) (Int<BITS>, bool) {
        let mut over = false;
        let r = self.mul_over(other, &mut over);
        return (r, over);
    }

    /// Exponentiation by squaring. Overflow traps or wraps like the signed operators; `checked_pow`
    /// reports it instead.
    pub fn pow(self: &Int<BITS>, exp: u32) Int<BITS> {
        switch self.checked_pow(exp) {
            Some(v) => {
                return v;
            },
            None => {
                unsafe sc_int_overflow("attempt to multiply with overflow".ptr());
                // Two's complement: the unsigned power has the wrapped bits.
                let u = self.to_unsigned().wrapping_pow(exp);
                return Int::<BITS>::from_unsigned(&u);
            },
        }
    }

    /// `self` to the power `exp`, or None on overflow.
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
                // The last squaring feeds nothing: its overflow would be a false alarm.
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

    /// Magnitude. MIN, whose magnitude is one past the top of the range, overflows as `-MIN` does: a trap
    /// with overflow checks, MIN itself without.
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

    /// Truncating division, with the remainder taking the DIVIDEND's sign: C's rule, and the built-in
    /// signed types'. Panics on a zero divisor, and on MIN / -1, whose quotient is out of range.
    // Inline: a caller that reads one of the two results computes only that one (`/` and `%`).
    @always_inline
    pub fn divmod(self: &Int<BITS>, other: &Int<BITS>, rem: &mut Int<BITS>) Int<BITS>
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        other.bits.uval_bounds();
        if other.is_zero() {
            unsafe sc_int_div_zero("attempt to divide by zero".ptr());
        }
        if self.is_min_by_neg1(other) {
            unsafe sc_int_div_overflow("attempt to divide with overflow".ptr());
        }
        // Both in `i64` (the one overflow there, MIN / -1, is in range here): the machine division.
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
        let mut ur = UInt::<BITS>::zero();
        let uq = ua.divmod(&ub, &mut ur);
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

    // MIN / -1 and MIN % -1: the quotient is out of range.
    const fn is_min_by_neg1(self: &Int<BITS>, other: &Int<BITS>) bool
        ensures |r| r == (self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<BITS>::from_i64(
            -1,
        ).bits.uval())
    {
        let mn = Int::<BITS>::min();
        let neg1 = Int::<BITS>::from_i64(-1);
        return self.bits.eq_bits(&mn.bits) && other.bits.eq_bits(&neg1.bits);
    }

    // The traps of the built-in `%`, whose messages differ from `/`'s (divmod's).
    const fn rem_traps(self: &Int<BITS>, other: &Int<BITS>)
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        if other.is_zero() {
            unsafe sc_int_div_zero("attempt to calculate the remainder with a divisor of zero".ptr());
        }
        if self.is_min_by_neg1(other) {
            unsafe sc_int_div_overflow("attempt to calculate the remainder with overflow".ptr());
        }
    }

    /// The quotient (toward zero), or None for a zero divisor or MIN / -1.
    pub fn checked_div(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>>
        ensures |r| r.is_some() == (other.bits.uval() != 0 && !(self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()))
    {
        if other.is_zero() || self.is_min_by_neg1(other) {
            return None;
        }
        let mut r = Int::<BITS>::zero();
        return Some(self.divmod(other, &mut r));
    }

    /// The remainder (sign of the dividend), or None for a zero divisor or MIN / -1.
    pub fn checked_rem(self: &Int<BITS>, other: &Int<BITS>) Option<Int<BITS>>
        ensures |r| r.is_some() == (other.bits.uval() != 0 && !(self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()))
    {
        if other.is_zero() || self.is_min_by_neg1(other) {
            return None;
        }
        let mut r = Int::<BITS>::zero();
        let _ = self.divmod(other, &mut r);
        return Some(r);
    }

    /// Euclidean division: the remainder is always in [0, |divisor|), so the quotient rounds toward
    /// negative infinity for a positive divisor: what modular index arithmetic wants, and what
    /// truncating `/` refuses to promise for negative operands. Panics exactly where `/` does.
    pub fn div_euclid(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        let mut r = Int::<BITS>::zero();
        let q = self.divmod(other, &mut r);
        if r.is_negative() {
            // The adjusted quotient stays in range: it moves toward zero for a negative divisor, and
            // the one case a +1 could overflow (MIN / -1) already panicked inside divmod.
            let one = Int::<BITS>::one();
            if other.is_negative() {
                return q.wrapping_add(&one);
            }
            return q.wrapping_sub(&one);
        }
        return q;
    }

    /// The non-negative remainder. Panics: zero divisor, MIN % -1.
    pub fn rem_euclid(self: &Int<BITS>, other: &Int<BITS>) Int<BITS>
        panics if other.bits.uval() == 0 || self.bits.uval() == Int::<BITS>::min().bits.uval() && other.bits.uval() == Int::<
            BITS
        >::from_i64(-1).bits.uval()
    {
        self.rem_traps(other);
        let mut r = Int::<BITS>::zero();
        let _ = self.divmod(other, &mut r);
        if r.is_negative() {
            if other.is_negative() {
                return r.wrapping_sub(other);
            }
            return r.wrapping_add(other);
        }
        return r;
    }

    // The unsigned view's serialization over the same two's-complement bits.

    /// Write the value little-endian into `out`, which must hold `bytes()` bytes.
    pub const fn to_le_bytes(self: &Int<BITS>, out: []mut u8)
        panics if out.len() < Int::<BITS>::bytes()
    {
        self.to_unsigned().to_le_bytes(out);
    }

    /// The value of little-endian bytes `b` (short input is zero-extended, extra bytes ignored).
    pub const fn from_le_bytes(b: []u8) Int<BITS> {
        let u = UInt::<BITS>::from_le_bytes(b);
        return Int::<BITS>::from_unsigned(&u);
    }

    /// Write the value big-endian into `out`, which must hold `bytes()` bytes.
    pub const fn to_be_bytes(self: &Int<BITS>, out: []mut u8)
        panics if out.len() < Int::<BITS>::bytes()
    {
        self.to_unsigned().to_be_bytes(out);
    }

    /// The value of big-endian bytes `b` (short input is zero-extended, extra bytes ignored).
    pub const fn from_be_bytes(b: []u8) Int<BITS> {
        let u = UInt::<BITS>::from_be_bytes(b);
        return Int::<BITS>::from_unsigned(&u);
    }

    /// The decimal spelling with a leading `-` when negative.
    pub fn to_string(self: &Int<BITS>) String
        panics if true
    {
        return self.to_string_radix(10);
    }

    /// Parse an optionally signed decimal. `None` on anything else, or on a value out of range.
    pub fn from_str(s: str) Option<Int<BITS>> {
        if s.len() == 0 {
            return None;
        }
        let neg = s.byte_at(0) == b'-';
        let body = if neg || s.byte_at(0) == b'+' {
            s.slice(1, s.len())
        } else {
            s
        };
        switch UInt::<BITS>::from_str(body) {
            Some(u) => {
                let v = Int::<BITS>::from_unsigned(&u);
                if neg {
                    // A magnitude of exactly MIN's is the one negative value with no positive form.
                    let mn = Int::<BITS>::min();
                    if v.is_negative() && !v.eq(&mn) {
                        return None;
                    }
                    return Some(v.wrapping_neg());
                }
                if v.is_negative() {
                    // The magnitude overflowed into the sign bit.
                    return None;
                }
                return Some(v);
            },
            None => {
                return Option::<Int<BITS>>::None;
            },
        }
    }

    /// The magnitude's digits in any radix from 2 to 36, `-`-prefixed when negative.
    pub fn to_string_radix(self: &Int<BITS>, radix: u32) String
        panics if true
    {
        if !self.is_negative() {
            return self.to_unsigned().to_string_radix(radix);
        }
        if radix < 2 || radix > 36 {
            panic("radix must be between 2 and 36");
        }
        // The magnitude through the unsigned view: negating MIN wraps back to MIN, whose unsigned
        // reading is exactly the magnitude wanted, so this needs no case of its own.
        let mut out = String::from_str("-");
        self.wrapping_neg().to_unsigned().push_digits(&mut out, radix);
        return out;
    }

    /// Parse an optionally signed value in any radix from 2 to 36; the same range rules as `from_str`.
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
                    // The magnitude overflowed into the sign bit.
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

// Operators. `+`, `-` and `*` trap or wrap on overflow with the build profile, and `/` and `%` trap on MIN / -1,
// which is what the built-in signed types do.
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

    pub fn mul(self: &Int<BITS>, other: &Int<BITS>) Int<BITS> {
        let mut over = false;
        let r = self.mul_over(other, &mut over);
        if over {
            unsafe sc_int_overflow("attempt to multiply with overflow".ptr());
        }
        return r;
    }
}

/// The signed counterpart: an integer literal or an `i64` value converts implicitly.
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

/// Arithmetic right shift: the sign is what fills the top, so shifting a negative value keeps it negative
/// and rounds toward negative infinity.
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
        let _ = self.divmod(other, &mut r);
        return r;
    }
}

extend<const BITS: usize> Int<BITS> as Eq {
    /// The same encoding.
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
    /// Signed order: a negative value is below every non-negative one, and two of the same sign compare
    /// by their bits.
    pub const fn cmp(self: &Int<BITS>, other: &Int<BITS>) i32 {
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

    /// Every limb of the two's complement encoding, least significant first.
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

// The named widths
// `UInt<BITS>` accepts any whole number of limbs; these are the widths worth a name of their own, and they
// read like the built-in types they extend.

pub type u128 = UInt<128>;
pub type u256 = UInt<256>;
pub type u512 = UInt<512>;
pub type u1024 = UInt<1024>;

pub type i128 = Int<128>;
pub type i256 = Int<256>;
pub type i512 = Int<512>;
pub type i1024 = Int<1024>;
