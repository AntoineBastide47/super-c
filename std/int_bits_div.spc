// `IntBits` reciprocal precomputation and Knuth multi-limb division.
import std::spec::seq as *;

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
    return RECIP_TABLE[i];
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

pub(package) fn reciprocal(d: u64) u64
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

pub(package) lemma mul_eq_r(x: int, y: int, z: int)
    requires x == y
    ensures x * z == y * z && z * x == z * y
{}

pub(package) lemma mul_assoc(a: int, b: int, c: int)
    ensures a * b * c == a * (b * c)
{}

pub(package) lemma mul_comm(a: int, b: int)
    ensures a * b == b * a
{}

pub(package) lemma sq_pred_lt(p: int)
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

pub(package) lemma zero_band(m: u64)
    ensures (0u64 & m) == 0u64
{}

pub(package) lemma zero_shl(s: u64)
    requires s < 64
    ensures 0u64 << s == 0u64
{}

pub(package) lemma u64_bor_zero(a: u64)
    ensures (a | 0u64) == a
{}

pub(package) lemma shl_zero(a: u64)
    ensures a << 0u64 == a
{}

pub(package) lemma shr_zero(a: u64)
    ensures a >> 0u64 == a
{}

lemma shr_le(a: u64, s: u64)
    requires s < 64
    ensures a >> s <= a
{}

lemma band_le_right(a: u64, b: u64)
    ensures (a & b) <= b
{}

pub(package) lemma nlimbs_split(b: usize)
    requires b >= 1 && b <= isize::MAX as usize
    ensures b % 64 == 0 ==> b / 64 + (b % 64 + 63) / 64 == b / 64
    ensures b % 64 != 0 ==> b / 64 + (b % 64 + 63) / 64 == b / 64 + 1
{}

lemma u64_div_props(a: u64, d: u64)
    requires d >= 1
    ensures a / d <= a && a % d < d && (a / d) as int * d as int + (a % d) as int == a as int
{}

pub(package) lemma div64_mul_exact(x: usize)
    requires x % 64 == 0
    ensures 64 * (x / 64) as int == x as int
{}

lemma sub_mul_r(a: int, b: int, c: int)
    ensures (a - b) * c == a * c - b * c
{}

pub(package) lemma mul_swap2(a: int, b: int, c: int, d: int)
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

extend<const BITS: usize> IntBits<BITS> {
    pub(package) lemma pow2_ctz_ident(d0: u64, sh: u64)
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

    pub(package) lemma div_pow2_step_int(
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

    pub(package) lemma norm_step_int(v_lo: int, v_i: int, s_lo: int, s_i: int, c_in: int, c_out: int, ps: int, i: int)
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

    pub(package) spec fn vn_val(vn: &[u64; (BITS + 63) / 64], len: usize) int
        decreases len
    {
        if len == 0 || len > IntBits::<BITS>::nlimbs() {
            return 0;
        }
        return IntBits::<BITS>::vn_val(vn, len - 1) + vn[len - 1] as int * base64((len - 1) as int);
    }

    pub(package) spec fn un_val(un: &[u64; (BITS + 127) / 64], lo: usize, len: usize) int
        decreases len
    {
        if len == 0 || lo > IntBits::<BITS>::nlimbs() + 1 || len > IntBits::<BITS>::nlimbs() + 1 - lo {
            return 0;
        }
        return IntBits::<BITS>::un_val(un, lo, len - 1) + un[lo + len - 1] as int * base64((len - 1) as int);
    }

    pub(package) lemma vn_val_step(vn: &[u64; (BITS + 63) / 64], k: usize)
        requires k < IntBits::<BITS>::nlimbs()
        ensures IntBits::<BITS>::vn_val(vn, k + 1) == IntBits::<BITS>::vn_val(vn, k) + vn[k] as int * base64(k as int)
    {}

    pub(package) lemma vn_val_bounds(vn: &[u64; (BITS + 63) / 64], len: usize)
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

    pub(package) lemma vn_val_unchanged(
        vn: &[u64; (BITS + 63) / 64],
        prev: &[u64; (BITS + 63) / 64],
        len: usize,
        idx: usize,
    )
        requires len <= IntBits::<BITS>::nlimbs() && idx >= len
        requires forall k in 0..IntBits::<BITS>::nlimbs() { k == idx || vn[k] == prev[k] }
        ensures IntBits::<BITS>::vn_val(vn, len) == IntBits::<BITS>::vn_val(prev, len)
        decreases len
    {
        if len > 0 {
            IntBits::<BITS>::vn_val_unchanged(vn, prev, len - 1, idx);
        }
    }

    pub(package) lemma un_val_step(un: &[u64; (BITS + 127) / 64], lo: usize, k: usize)
        requires lo <= IntBits::<BITS>::nlimbs() && k <= IntBits::<BITS>::nlimbs() - lo
        ensures IntBits::<BITS>::un_val(un, lo, k + 1) == IntBits::<BITS>::un_val(un, lo, k) + un[lo + k] as int * base64(
            k as int,
        )
    {}

    pub(package) lemma un_val_bounds(un: &[u64; (BITS + 127) / 64], lo: usize, len: usize)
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

    pub(package) lemma un_val_unchanged(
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

    pub(package) lemma un_val_split(un: &[u64; (BITS + 127) / 64], lo: usize, k: usize, len: usize)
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

    pub(package) lemma un_val_top3(un: &[u64; (BITS + 127) / 64], lo: usize, n: usize)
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

    pub(package) lemma vn_val_top2(vn: &[u64; (BITS + 63) / 64], n: usize)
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

    pub(package) lemma knuth_qhat_init_alg(
        u2: int,
        u1: int,
        u_lo: int,
        vtop: int,
        v_lo: int,
        qhat: int,
        r_ext: int,
        u_val: int,
        v_val: int,
        n: int,
    )
        requires n >= 2 && 0 <= u2 && u2 < b64() && 0 <= u1 && u1 < b64() && 0 <= u_lo && u_lo < base64(n - 1)
        requires 0 <= v_lo && v_lo < base64(n - 1) && 1 <= vtop && vtop < b64()
        requires u_val == (u2 * b64() + u1) * base64(n - 1) + u_lo && v_val == vtop * base64(n - 1) + v_lo
        requires u_val < b64() * v_val && u2 <= vtop
        requires qhat * vtop + r_ext == u2 * b64() + u1 && 0 <= r_ext && 0 <= qhat && qhat < b64()
        requires (u2 == vtop ==> qhat == b64() - 1) && (u2 < vtop ==> r_ext < vtop)
        ensures (qhat + 1) * v_val > u_val
    {
        if u2 == vtop {
            assert (qhat + 1) * v_val == b64() * v_val by {};
        } else {
            let b1 = base64(n - 1);
            base64_pos(n - 1);
            assert (qhat + 1) * vtop == qhat * vtop + vtop && (qhat + 1) * vtop >= u2 * b64() + u1 + 1 by {};
            mul_le_nn(u2 * b64() + u1 + 1, (qhat + 1) * vtop, b1, b1);
            mul_assoc(qhat + 1, vtop, b1);
            mul_le_nn(0, qhat + 1, 0, v_lo);
            assert (qhat + 1) * v_val == (qhat + 1) * (vtop * b1) + (qhat + 1) * v_lo && (u2 * b64() + u1 + 1) * b1 == (u2 * b64() + u1) * b1 + b1 by {};
        }
    }

    pub(package) lemma knuth_qhat_dec_alg(
        u2: int,
        u1: int,
        u0: int,
        u_lo2: int,
        vtop: int,
        vnext: int,
        v_lo2: int,
        qhat: int,
        rhat: int,
        u_val: int,
        v_val: int,
        n: int,
    )
        requires n >= 2 && 0 <= u2 && 0 <= u1 && 0 <= u0 && u0 < b64() && 0 <= u_lo2 && u_lo2 < base64(n - 2)
        requires 0 <= v_lo2 && v_lo2 < base64(n - 2) && 1 <= vtop && 0 <= vnext && vnext < b64()
        requires u_val == ((u2 * b64() + u1) * b64() + u0) * base64(n - 2) + u_lo2
        requires v_val == (vtop * b64() + vnext) * base64(n - 2) + v_lo2
        requires qhat * vtop + rhat == u2 * b64() + u1 && 0 <= rhat && rhat < b64() && 0 <= qhat && qhat < b64()
        requires qhat * vnext > rhat * b64() + u0
        ensures qhat > 0 && qhat * v_val > u_val && (qhat - 1) * vtop + (rhat + vtop) == u2 * b64() + u1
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
        assert qhat * v_val == qhat * ((vtop * b64() + vnext) * b2) + qhat * v_lo2 && ((u2 * b64() + u1) * b64() + u0 + 1) * b2 == ((u2 * b64() + u1) * b64() + u0) * b2 + b2 by {};
    }

    pub(package) lemma knuth_qhat_bound_alg(
        u2: int,
        u1: int,
        u0: int,
        u_lo2: int,
        vtop: int,
        vnext: int,
        v_lo2: int,
        qhat: int,
        r_ext: int,
        u_val: int,
        v_val: int,
        n: int,
        big: bool,
    )
        requires n >= 2 && 0 <= u2 && 0 <= u1 && 0 <= u0 && u0 < b64() && 0 <= u_lo2 && u_lo2 < base64(n - 2)
        requires 0 <= v_lo2 && v_lo2 < base64(n - 2) && 2 <= vtop && 0 <= vnext && vnext < b64()
        requires u_val == ((u2 * b64() + u1) * b64() + u0) * base64(n - 2) + u_lo2
        requires v_val == (vtop * b64() + vnext) * base64(n - 2) + v_lo2
        requires qhat * vtop + r_ext == u2 * b64() + u1 && 0 <= r_ext && 0 <= qhat && qhat < b64()
        requires big ==> r_ext >= b64()
        requires !big ==> r_ext < b64() && qhat * vnext <= r_ext * b64() + u0
        ensures qhat * v_val < u_val + v_val
    {
        let b2 = base64(n - 2);
        let b1 = base64(n - 1);
        base64_pos(n - 2);
        base64_pos(n - 1);
        assert b1 == b64() * b2 by {};
        mul_le_nn(0, qhat, 0, v_lo2);
        mul_le_nn(qhat, b64() - 1, v_lo2, b2);
        assert (b64() - 1) * b2 == b64() * b2 - b2 && qhat * v_lo2 < b1 by {};
        assert v_val >= b1 by {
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
            assert qhat * v_val == qhat * ((vtop * b64() + vnext) * b2) + qhat * v_lo2 && qhat * v_val < u_val + b1 by {};
        } else {
            mul_eq_r(qhat * vtop + r_ext, u2 * b64() + u1, b64());
            mul_assoc(qhat, vtop, b64());
            assert qhat * (vtop * b64() + vnext) == qhat * (vtop * b64()) + qhat * vnext && (u2 * b64() + u1) * b64() + u0 == qhat * vtop * b64() + r_ext * b64() + u0 by {};
            assert qhat * (vtop * b64() + vnext) <= (u2 * b64() + u1) * b64() + u0 by {};
            mul_le_nn(qhat * (vtop * b64() + vnext), (u2 * b64() + u1) * b64() + u0, b2, b2);
            mul_assoc(qhat, vtop * b64() + vnext, b2);
            assert qhat * v_val == qhat * ((vtop * b64() + vnext) * b2) + qhat * v_lo2 && qhat * v_val < u_val + b1 by {};
        }
    }

    pub(package) lemma knuth_sub_limb_bv(t: u64, p: u64, b_in: u64, d1: u64, d2: u64, b_out: u64)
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

    pub(package) lemma knuth_sub_step_int(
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

    pub(package) lemma knuth_add_limb_bv(a: u64, v: u64, c_in: u64, s1: u64, s2: u64, c_out: u64)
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

    pub(package) lemma knuth_add_step_int(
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

    pub(package) lemma knuth_outer_finish_int(
        u_pref: int,
        u_win_old: int,
        u_win_new: int,
        q_hi1: int,
        qhat: int,
        v_val: int,
        target: int,
        j: int,
    )
        requires 0 <= j
        requires u_pref + u_win_old * base64(j) + q_hi1 * base64(j + 1) * v_val == target
        requires u_win_new + qhat * v_val == u_win_old
        ensures u_pref + u_win_new * base64(j) + (q_hi1 * b64() + qhat) * base64(j) * v_val == target
    {
        let bj = base64(j);
        assert base64(j + 1) == b64() * bj by {};
        mul_eq_r(u_win_new + qhat * v_val, u_win_old, bj);
        assert (u_win_new + qhat * v_val) * bj == u_win_new * bj + qhat * v_val * bj by {};
        mul_assoc(qhat, v_val, bj);
        mul_assoc(qhat, bj, v_val);
        assert v_val * bj == bj * v_val by {};
        mul_eq_r(v_val * bj, bj * v_val, qhat);
        mul_eq_r(base64(j + 1), b64() * bj, q_hi1);
        mul_assoc(q_hi1, b64(), bj);
        assert (q_hi1 * b64() + qhat) * bj == q_hi1 * b64() * bj + qhat * bj by {};
        assert (q_hi1 * b64() * bj + qhat * bj) * v_val == q_hi1 * b64() * bj * v_val + qhat * bj * v_val by {};
    }

    @always_inline
    pub(package) const fn set_vn(vn: &mut [u64; (BITS + 63) / 64], idx: usize, v: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize && idx < IntBits::<BITS>::nlimbs()
        ensures vn[idx] == v && forall k in 0..IntBits::<BITS>::nlimbs() { k == idx || vn[k] == old(*vn)[k] }
    {
        set_arr(vn, idx, v);
    }

    @always_inline
    pub(package) const fn set_un(un: &mut [u64; (BITS + 127) / 64], idx: usize, v: u64)
        requires BITS >= 1 && BITS <= isize::MAX as usize && idx < IntBits::<BITS>::nlimbs() + 1
        ensures un[idx] == v && forall k in 0..IntBits::<BITS>::nlimbs() + 1 { k == idx || un[k] == old(*un)[k] }
    {
        assert (BITS as int + 127) / 64 == (BITS as int + 63) / 64 + 1 by {};
        set_arr(un, idx, v);
    }

    pub(package) lemma knuth_addback_finish_int(
        u_lo: int,
        u_sub_lo: int,
        s_top: int,
        a_top: int,
        c: int,
        c_top: int,
        u_val: int,
        v_val: int,
        q_old: int,
        q_new: int,
        bn: int,
        bn1: int,
    )
        requires 0 <= c_top && c_top <= 1 && bn1 == b64() * bn && bn >= 1
        requires 0 <= u_lo + s_top * bn && u_lo + s_top * bn < bn1
        requires u_sub_lo + a_top * bn + q_old * v_val == u_val + bn1
        requires u_lo + c * bn == u_sub_lo + v_val
        requires s_top + c_top * b64() == a_top + c
        requires q_new == q_old - 1 && u_val < q_old * v_val && q_old * v_val < u_val + v_val
        ensures u_lo + s_top * bn == u_val - q_new * v_val && u_lo + s_top * bn < v_val
    {
        mul_eq_r(s_top + c_top * b64(), a_top + c, bn);
        assert (s_top + c_top * b64()) * bn == s_top * bn + c_top * b64() * bn by {};
        assert (a_top + c) * bn == a_top * bn + c * bn by {};
        mul_assoc(c_top, b64(), bn);
        mul_eq_r(b64() * bn, bn1, c_top);
        assert (q_new + 1) * v_val == q_new * v_val + v_val by {};
        assert u_lo + s_top * bn + c_top * bn1 == u_val - q_new * v_val + bn1 by {};
    }

    pub(package) lemma un_tail_keep(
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

    pub(package) lemma knuth_addback_post(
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
        let v_val = IntBits::<BITS>::vn_val(vn, n);
        IntBits::<BITS>::un_val_step(un_sub, j, n);
        let u_sub_lo = IntBits::<BITS>::un_val(un_sub, j, n);
        let c_top = (s_top < a_top) as int;
        IntBits::<BITS>::knuth_add_limb_bv(a_top, 0u64, c, a_top, s_top, (s_top < a_top) as u64);
        let u_val = IntBits::<BITS>::un_val(un_sub, j, n + 1) + qhat_old as int * v_val - base64((n + 1) as int);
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
            u_val,
            v_val,
            qhat_old as int,
            qhat_old as int - 1,
            base64(n as int),
            base64((n + 1) as int),
        );
    }

    @always_inline
    pub(package) fn knuth_addback(
        un: &mut [u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        j: usize,
        n: usize,
        qhat_old: u64,
    )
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
        ghost let v_val = IntBits::<BITS>::vn_val(vn, n);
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
            let a = un[ij];
            let vi = vn[i];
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
        assert i == n && IntBits::<BITS>::un_val(un, j, n) + c as int * base64(n as int) == u_sub_lo + v_val by {
            mul_eq_r(base64(i as int), base64(n as int), c as int);
        };
        let a_top = un[j + n];
        let s_top = a_top.wrapping_add(c);
        ghost let prev_un_a = *un;
        IntBits::<BITS>::set_un(un, j + n, s_top);
        IntBits::<BITS>::knuth_addback_post(un, &prev_un_a, &un_sub, vn, j, n, qhat_old, c, a_top, s_top);
    }

    @always_inline
    pub(package) fn knuth_sub_loop(
        un: &mut [u64; (BITS + 127) / 64],
        vn: &[u64; (BITS + 63) / 64],
        j: usize,
        n: usize,
        qhat: u64,
    ) (u64, u64)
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
            let vi = vn[i];
            let pl = mul_wide(qhat, vi, &mut ph_raw);
            let ph = ph_raw;
            let p = pl.wrapping_add(carry);
            ghost let c_in = carry;
            ghost let b_in = borrow;
            IntBits::<BITS>::mul_add_limb(qhat, vi, c_in, pl, ph, p);
            carry = ph + (p < pl) as u64;
            let t = un[i + j];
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
    pub(package) fn knuth_sub_addback(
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
        ghost let u_val = IntBits::<BITS>::un_val(&un_before, j, n + 1);
        ghost let v_val = IntBits::<BITS>::vn_val(vn, n);
        let mut qhat = qhat_in;
        let (carry, borrow) = IntBits::<BITS>::knuth_sub_loop(un, vn, j, n, qhat);
        let t = un[j + n];
        let d1 = t.wrapping_sub(carry);
        let d2 = d1.wrapping_sub(borrow);
        ghost let neg = t < carry || d1 < borrow;
        ghost let prev_un_top = *un;
        IntBits::<BITS>::set_un(un, j + n, d2);
        assert base64((n + 1) as int) == b64() * base64(n as int) by {};

        assert IntBits::<BITS>::un_val(un, 0, j) == u_pref && IntBits::<BITS>::un_val(un, j, n + 1) + qhat as int * v_val == u_val + neg as int * base64(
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
            assert neg && neg as int == 1 by {};
            mul_eq_r(neg as int, 1, base64((n + 1) as int));
            assert qhat > 0 && u_val < qhat as int * v_val by {
                IntBits::<BITS>::un_val_bounds(un, j, n + 1);
                IntBits::<BITS>::un_val_bounds(&un_before, j, n + 1);
                IntBits::<BITS>::vn_val_bounds(vn, n);
            };
            IntBits::<BITS>::knuth_addback(un, vn, j, n, qhat);
            qhat = qhat - 1;
            assert (qhat as int + 1) * v_val == qhat as int * v_val + v_val by {};
        } else {
            mul_eq_r(neg as int, 0, base64((n + 1) as int));
        }
        assert un[j + n] == 0 && IntBits::<BITS>::un_val(un, j, n) < v_val && IntBits::<BITS>::un_val(un, j, n) + qhat as int * v_val == u_val by {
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
    pub(package) fn knuth_norm_v(divisor: &IntBits<BITS>, vn: &mut [u64; (BITS + 63) / 64], n: usize, s: u64)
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
                divisor.limbs[i - 1] >> 64 - s
            };
            let vi = divisor.limbs[i] << s | lo;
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
                bor_ge_left(divisor.limbs[n - 1] << s, lo);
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
    pub(package) fn knuth_norm_u_copy(self: &IntBits<BITS>, un: &mut [u64; (BITS + 127) / 64], m: usize)
        requires self.valid() && 2 <= m && m <= IntBits::<BITS>::nlimbs()
        requires self.uval() == self.limbs_val(m)
        ensures IntBits::<BITS>::un_val(un, 0, m + 1) == self.uval() && un[m] == 0u64
    {
        for i in 0..m
            invariant 0 <= i && i <= m && m <= IntBits::<BITS>::nlimbs()
            invariant IntBits::<BITS>::un_val(un, 0, i) == self.limbs_val(i)
        {
            let si = self.limbs[i];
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
    pub(package) fn knuth_norm_u_shift(self: &IntBits<BITS>, un: &mut [u64; (BITS + 127) / 64], m: usize, s: u64)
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
                self.limbs[i - 1] >> 64 - s
            };
            let si = self.limbs[i];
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
        let hi = self.limbs[m - 1] >> 64 - s;
        ghost let prev_un = *un;
        IntBits::<BITS>::set_un(un, m, hi);
        assert IntBits::<BITS>::un_val(un, 0, m + 1) == self.uval() * ps && un[m] == hi by {
            IntBits::<BITS>::un_val_unchanged(un, &prev_un, 0, m, m);
            IntBits::<BITS>::un_val_step(un, 0, m);
            mul_eq_r(un[m] as int, hi as int, base64(m as int));
        };
    }

    @always_inline
    pub(package) fn knuth_norm_u(self: &IntBits<BITS>, un: &mut [u64; (BITS + 127) / 64], m: usize, s: u64)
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

    pub(package) lemma knuth_qhat_le_int(qhat: u64, vnext: u64, ph: u64, pl: u64, rhat: u64, u0: u64)
        requires pl as int + ph as int * b64() == qhat as int * vnext as int
        requires ph < rhat || ph == rhat && pl <= u0
        ensures qhat as int * vnext as int <= rhat as int * b64() + u0 as int
    {
        if ph < rhat {
            mul_le_nn(ph as int + 1, rhat as int, b64(), b64());
            assert (ph as int + 1) * b64() == ph as int * b64() + b64() by {};
        }
    }

    pub(package) lemma knuth_qhat_gt_int(qhat: u64, vnext: u64, ph: u64, pl: u64, rhat: u64, u0: u64)
        requires pl as int + ph as int * b64() == qhat as int * vnext as int
        requires !(ph < rhat || ph == rhat && pl <= u0)
        ensures qhat as int * vnext as int > rhat as int * b64() + u0 as int
    {
        if ph > rhat {
            mul_le_nn(rhat as int + 1, ph as int, b64(), b64());
            assert (rhat as int + 1) * b64() == rhat as int * b64() + b64() by {};
        }
    }

    // Refines Knuth Algorithm D trial quotient `qhat_in` against the second-most-significant
    // divisor limb `vnext` until `qhat * vnext <= rhat * 2^64 + u0` (at most 2 decrements),
    // ensuring `qhat` exceeds the true quotient digit by at most 1.
    @always_inline
    pub(package) fn knuth_qhat_refine(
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
        let u2 = un[j + n];
        let u1 = un[j + n - 1];
        let u0 = un[j + n - 2];
        ghost let u_val = IntBits::<BITS>::un_val(un, j, n + 1);
        ghost let v_val = IntBits::<BITS>::vn_val(vn, n);
        let mut qhat = qhat_in;
        let mut rhat = rhat_in;
        let mut big = big_in;
        ghost let mut r_ext: int = u2 as int * b64() + u1 as int - qhat as int * vtop as int;
        ghost let mut qhat_le = false;
        while !big
            invariant r_ext >= 0 && qhat as int * vtop as int + r_ext == u2 as int * b64() + u1 as int
            invariant big == r_ext >= b64() && (!big ==> r_ext == rhat as int)
            invariant (qhat as int + 1) * v_val > u_val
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
            assert qhat > 0 && qhat as int * v_val > u_val && (qhat as int - 1) * vtop as int + (rhat as int + vtop as int) == u2 as int * b64() + u1 as int by {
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
                    u_val,
                    v_val,
                    n as int,
                );
            };
            qhat = qhat - 1;
            let r2 = rhat.wrapping_add(vtop);
            big = r2 < rhat;
            rhat = r2;
            ghost r_ext = r_ext + vtop as int;
        }
        assert qhat as int * v_val < u_val + v_val by {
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
                u_val,
                v_val,
                n as int,
                big,
            );
        };
        return qhat;
    }

    @always_inline
    pub(package) fn knuth_qhat_est(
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
        let u2 = un[j + n];
        let u1 = un[j + n - 1];
        ghost let u_val = IntBits::<BITS>::un_val(un, j, n + 1);
        ghost let v_val = IntBits::<BITS>::vn_val(vn, n);
        let mut qhat: u64 = 0;
        let mut rhat: u64 = 0;
        let mut big = false;
        if unlikely(u2 >= vtop) {
            qhat = 0xFFFFFFFFFFFFFFFF;
            rhat = u1.wrapping_add(vtop);
            big = rhat < u1;
        } else {
            qhat = div2by1_pre(u2, u1, vtop, vinv, &mut rhat);
        }
        ghost let r_ext: int = u2 as int * b64() + u1 as int - qhat as int * vtop as int;
        assert u2 >= vtop ==> u2 == vtop && qhat as int == b64() - 1 && r_ext == u1 as int + vtop as int && rhat as int + (rhat < u1) as int * b64() == u1 as int + vtop as int by {};
        assert r_ext >= 0 && big == r_ext >= b64() && (!big ==> r_ext == rhat as int) && (qhat as int + 1) * v_val > u_val by {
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
                u_val,
                v_val,
                n as int,
            );
        };
        return IntBits::<BITS>::knuth_qhat_refine(un, vn, j, n, vtop, vnext, qhat, rhat, big);
    }

    pub(package) lemma knuth_unshift_top_lt(un: &[u64; (BITS + 127) / 64], n: usize, s: u64)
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
    pub(package) fn knuth_unshift_copy(un: &[u64; (BITS + 127) / 64], n: usize) IntBits<BITS>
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
            let ri = un[i];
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
    pub(package) fn knuth_unshift_shift(un: &[u64; (BITS + 127) / 64], n: usize, s: u64) IntBits<BITS>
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
            let hi = un[i + 1] << 64 - s;
            let ri = un[i] >> s | hi;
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
    pub(package) fn knuth_unshift(un: &[u64; (BITS + 127) / 64], n: usize, s: u64) IntBits<BITS>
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

    pub(package) lemma divmod_knuth_step_prep(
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
        let v_val = IntBits::<BITS>::vn_val(vn, n);
        IntBits::<BITS>::un_val_split(un, 0, j, j + n + 1);
        IntBits::<BITS>::un_val_split(un, j, 1, n + 1);
        IntBits::<BITS>::un_val_bounds(un, j, 1);
        base64_small();
        let uhi = IntBits::<BITS>::un_val(un, j + 1, n);
        IntBits::<BITS>::un_val_bounds(un, j + 1, n);
        mul_eq_r(base64(1), b64(), uhi);
        mul_le_nn(uhi + 1, v_val, b64(), b64());
        assert (uhi + 1) * b64() == uhi * b64() + b64() by {};
        mul_comm(b64(), v_val);
        IntBits::<BITS>::un_val_step(un, j + 1, n - 1);
        IntBits::<BITS>::un_val_bounds(un, j + 1, n - 1);
        IntBits::<BITS>::vn_val_step(vn, n - 1);
        IntBits::<BITS>::vn_val_bounds(vn, n - 1);
        base64_pos((n - 1) as int);
        if un[j + n] > vtop {
            mul_le_nn(vtop as int + 1, un[j + n] as int, base64((n - 1) as int), base64((n - 1) as int));
        }
    }

    pub(package) lemma divmod_knuth_post_prep(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        q: &IntBits<BITS>,
        un: &[u64; (BITS + 127) / 64],
        n: usize,
        s: u64,
        v_val: int,
    )
        requires self.valid() && divisor.valid() && q.valid() && 2 <= n && n <= IntBits::<BITS>::nlimbs() && s < 64
        requires v_val == divisor.uval() * pow_int(2, s as int)
        requires IntBits::<BITS>::un_val(un, 0, n) + q.limbs_val_hi(0) * base64(0) * v_val == self.uval() * pow_int(
            2,
            s as int,
        )
        requires IntBits::<BITS>::un_val(un, 0, n) < v_val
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
        mul_eq_r(q.limbs_val_hi(0) * base64(0), q.uval(), v_val);
        mul_eq_r(v_val, divisor.uval() * ps, q.uval());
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

    pub(package) lemma divmod_knuth_post_done(su: int, du: int, qu: int, ru: int, un_rem: int, ps: int)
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

    pub(package) lemma divmod_knuth_init_ok(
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

    pub(package) lemma divmod_knuth_step_finish(
        prev_q: &IntBits<BITS>,
        q: &IntBits<BITS>,
        un: &[u64; (BITS + 127) / 64],
        j: usize,
        n: usize,
        qhat: u64,
        u_pref: int,
        u_val: int,
        v_val: int,
        target: int,
    )
        requires prev_q.valid() && q.valid() && 2 <= n && n <= IntBits::<BITS>::nlimbs() && j < IntBits::<BITS>::nlimbs() - n + 1
        requires prev_q.limbs[j] == 0 && prev_q.limbs_val(j) == 0 && q.limbs[j] == qhat
        requires forall k in 0..IntBits::<BITS>::nlimbs() { k == j || q.limbs[k] == prev_q.limbs[k] }
        requires IntBits::<BITS>::un_val(un, 0, j) == u_pref && IntBits::<BITS>::un_val(un, j, n) + qhat as int * v_val == u_val
        requires u_pref + u_val * base64(j as int) + prev_q.limbs_val_hi(j + 1) * base64((j + 1) as int) * v_val == target
        ensures q.limbs_val(j) == 0
        ensures IntBits::<BITS>::un_val(un, 0, j + n) + q.limbs_val_hi(j) * base64(j as int) * v_val == target
    {
        q.limbs_val_unchanged(prev_q, j, j);
        q.limbs_val_hi_set_zero_slot(prev_q, j);
        IntBits::<BITS>::un_val_split(un, 0, j, j + n);
        assert (j + 1) as int == j as int + 1 by {};
        mul_eq_r(base64((j + 1) as int), base64(j as int + 1), prev_q.limbs_val_hi(j + 1));
        mul_eq_r(
            prev_q.limbs_val_hi(j + 1) * base64((j + 1) as int),
            prev_q.limbs_val_hi(j + 1) * base64(j as int + 1),
            v_val,
        );
        IntBits::<BITS>::knuth_outer_finish_int(
            u_pref,
            u_val,
            IntBits::<BITS>::un_val(un, j, n),
            prev_q.limbs_val_hi(j + 1),
            qhat as int,
            v_val,
            target,
            j as int,
        );
        mul_eq_r(q.limbs_val_hi(j), prev_q.limbs_val_hi(j + 1) * b64() + qhat as int, base64(j as int));
        mul_eq_r(
            q.limbs_val_hi(j) * base64(j as int),
            (prev_q.limbs_val_hi(j + 1) * b64() + qhat as int) * base64(j as int),
            v_val,
        );
    }

    pub(package) lemma divmod_knuth_q_slot_ok(prev_q: &IntBits<BITS>, q: &IntBits<BITS>, j: usize, qhat: u64)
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
    pub(package) fn divmod_knuth_loop(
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
        ghost let v_val = IntBits::<BITS>::vn_val(vn, n);
        let mut j = m - n + 1;
        while j > 0
            invariant 0 <= j && j <= m - n + 1 && 2 <= n && n <= m && m <= nl && nl == IntBits::<BITS>::nlimbs()
            invariant v_val == IntBits::<BITS>::vn_val(vn, n) && v_val == divisor.uval() * ps && vtop == vn[n - 1] && vnext == vn[n - 2] && vtop >= 0x8000000000000000u64 && recip_ok(
                vtop,
                vinv,
            )
            invariant IntBits::<BITS>::un_val(un, 0, j + n) + q.limbs_val_hi(j) * base64(j as int) * v_val == self.uval() * ps
            invariant IntBits::<BITS>::un_val(un, j, n) < v_val
            invariant q.limbs_val(j) == 0 && q.valid()
            invariant j == 0 ==> un[n] == 0
            decreases j
        {
            ghost let j_old = j;
            ghost let q_hi_old = q.limbs_val_hi(j_old);
            j = j - 1;

            assert j + 1 == j_old && j + n + 1 == j_old + n && base64((j + 1) as int) == base64(j_old as int) && q.limbs_val_hi(
                j + 1,
            ) == q_hi_old && IntBits::<BITS>::un_val(un, 0, j + n + 1) + q.limbs_val_hi(j + 1) * base64((j + 1) as int) * v_val == self.uval() * ps by {
                mul_eq_r(q.limbs_val_hi(j + 1), q_hi_old, base64(j_old as int));
                mul_eq_r(base64((j + 1) as int), base64(j_old as int), q.limbs_val_hi(j + 1));
                mul_eq_r(q.limbs_val_hi(j + 1) * base64((j + 1) as int), q_hi_old * base64(j_old as int), v_val);
            };
            ghost let u_val = IntBits::<BITS>::un_val(un, j, n + 1);
            ghost let u_pref = IntBits::<BITS>::un_val(un, 0, j);
            IntBits::<BITS>::divmod_knuth_step_prep(un, vn, j, n, vtop);
            let mut qhat = IntBits::<BITS>::knuth_qhat_est(un, vn, j, n, vtop, vnext, vinv);
            qhat = IntBits::<BITS>::knuth_sub_addback(un, vn, j, n, qhat);
            assert j == 0 ==> j + n == n && un[n] == 0 by {};
            ghost let prev_q = *q;
            q.set_limb_raw(j, qhat);
            IntBits::<BITS>::divmod_knuth_q_slot_ok(&prev_q, q, j, qhat);

            assert prev_q.limbs_val_hi(j + 1) == q_hi_old && u_pref + u_val * base64(j as int) + prev_q.limbs_val_hi(
                j + 1,
            ) * base64((j + 1) as int) * v_val == self.uval() * ps by {};
            IntBits::<BITS>::divmod_knuth_step_finish(
                &prev_q,
                q,
                un,
                j,
                n,
                qhat,
                u_pref,
                u_val,
                v_val,
                self.uval() * ps,
            );
        }

        assert j == 0 && j + n == n && base64(j as int) == base64(0) && q.limbs_val_hi(j) == q.limbs_val_hi(0) && IntBits::<
            BITS
        >::un_val(un, 0, n) == IntBits::<BITS>::un_val(un, j, n) by {};
        mul_eq_r(q.limbs_val_hi(j), q.limbs_val_hi(0), base64(j as int));
        mul_eq_r(base64(j as int), base64(0), q.limbs_val_hi(0));
        mul_eq_r(q.limbs_val_hi(j) * base64(j as int), q.limbs_val_hi(0) * base64(0), v_val);
    }

    pub(package) fn divmod_knuth(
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
        let (s, _) = norm_u64(divisor.get(n - 1));
        let mut vn: [u64; (BITS + 63) / 64] = [0; (BITS + 63) / 64];
        let mut un: [u64; (BITS + 127) / 64] = [0; (BITS + 127) / 64];
        ghost let ps = pow_int(2, s as int);
        pow2_pos(s as int);
        IntBits::<BITS>::knuth_norm_v(divisor, &mut vn, n, s);
        self.knuth_norm_u(&mut un, m, s);
        let vtop = vn[n - 1];
        ghost let v_val = IntBits::<BITS>::vn_val(&vn, n);
        self.divmod_knuth_init_ok(&q, &un, &vn, m, n, s);
        let vinv = reciprocal(vtop);
        let vnext = vn[n - 2];
        self.divmod_knuth_loop(divisor, &mut q, &mut un, &vn, m, n, s, vtop, vnext, vinv);
        self.divmod_knuth_post_prep(divisor, &q, &un, n, s, v_val);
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
    pub(package) fn divmod_unsigned_1limb(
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
        let a0 = self.limbs[0];
        let d0 = divisor.limbs[0];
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
    pub(package) fn divmod_unsigned_128(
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
            mul_eq_r(q.get(1) as int, qh_v as int, b64());
            mul_eq_r(r.get(1) as int, rh_v as int, b64());
            mul_eq_r(a1 as int, self.get(1) as int, b64());
            mul_eq_r(d1 as int, divisor.get(1) as int, b64());
            mul_eq_r(
                d0 as int + d1 as int * b64(),
                divisor.limbs[0] as int + divisor.get(1) as int * b64(),
                ql_v as int + qh_v as int * b64(),
            );
            mul_eq_r(
                q.uval(),
                ql_v as int + qh_v as int * b64(),
                divisor.limbs[0] as int + divisor.get(1) as int * b64(),
            );
            mul_eq_r(divisor.uval(), divisor.limbs[0] as int + divisor.get(1) as int * b64(), q.uval());
        };
        *quot = q;
        *rem = r;
    }

    pub(package) fn divmod_unsigned_nonzero(
        self: &IntBits<BITS>,
        divisor: &IntBits<BITS>,
        quot: &mut IntBits<BITS>,
        rem: &mut IntBits<BITS>,
    )
        requires self.valid() && divisor.valid() && divisor.uval() != 0
        ensures quot.valid() && rem.valid()
        ensures rem.uval() < divisor.uval() && quot.uval() * divisor.uval() + rem.uval() == self.uval()
    {
        if BITS == 128 && use_i128() {
            self.divmod_unsigned_128(divisor, quot, rem);
            return;
        }
        let nl = IntBits::<BITS>::nlimbs();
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
        if m == 1 {
            self.divmod_unsigned_1limb(divisor, quot, rem);
            return;
        }
        if n == 1 {
            self.divmod_one_limb(divisor, m, quot, rem);
            return;
        }
        self.divmod_knuth(divisor, m, n, quot, rem);
    }

    pub(package) lemma divmod_pow2_step_ok(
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

    pub(package) lemma divmod_pow2_top_ok(
        self: &IntBits<BITS>,
        q: &IntBits<BITS>,
        i: usize,
        m: usize,
        sh: u64,
        hi: u64,
        qi: u64,
    )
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
    pub(package) fn divmod_one_limb_pow2_shift(self: &IntBits<BITS>, m: usize, d0: u64, sh: u64, r0: u64) IntBits<BITS>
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
    pub(package) fn divmod_one_limb_pow2(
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
    pub(package) fn divmod_one_limb_gen(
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
    pub(package) fn divmod_one_limb(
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
        let d0 = divisor.limbs[0];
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

    pub(package) lemma limbs_val_hi_step_down(self: &IntBits<BITS>, k: usize)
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

    pub(package) lemma limbs_val_hi_set_zero_slot(self: &IntBits<BITS>, prev: &IntBits<BITS>, k: usize)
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

    pub(package) lemma shr_hi_lt_topbit(x: u64, s: u64)
        requires 1 <= s && s < 64
        ensures x >> 64 - s < 0x8000000000000000u64
        ensures (x >> 64 - s) as int < pow_int(2, s as int)
    {
        shl_u64_split(x, s);
        pow2_mono(s as int, 63);
        pow2_64();
        assert pow_int(2, 64) == 2 * pow_int(2, 63) && pow_int(2, 63) == 0x8000000000000000u64 as int by {};
    }

    pub(package) lemma div_limb_u0_bv(x: u64, lo_src: u64, s: u64, has_lo: bool)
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

    pub(package) lemma shr_u64_div_pow2(rem: u64, s: u64)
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

    pub(package) lemma div_limb_step_int(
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

    pub(package) lemma div_limb_finish_int(su: int, qu: int, d: int, dn: int, rem: int, r_shr: int, ps: int)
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

    pub(package) lemma valid_from_uval_lt(self: &IntBits<BITS>)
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

    pub(package) lemma divmod_limb_init_ok(self: &IntBits<BITS>, q: &IntBits<BITS>, n: usize, s: u64, dn: u64, rem: u64)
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

    pub(package) lemma divmod_limb_post_ok(
        self: &IntBits<BITS>,
        q: &IntBits<BITS>,
        s: u64,
        d: u64,
        dn: u64,
        rem: u64,
        r: u64,
    )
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

    // Divide `self` by normalized single-limb divisor `d = dn >> s` using precomputed reciprocal `v`
    // (Granlund-Montgomery 2-by-1 limb division), writing the quotient into `*quot` and returning the remainder.
    // Precondition: `dn >= 2^63` (`s = clz(d)`), `recip_ok(dn, v)`.
    pub(package) fn divmod_limb(self: &IntBits<BITS>, s: u64, dn: u64, v: u64, quot: &mut IntBits<BITS>) u64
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
        let mut rem = if s == 0 {
            0u64
        } else {
            self.limbs[n - 1] >> 64 - s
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
            let mut u0 = self.limbs[i] << s;
            if s != 0 && i > 0 {
                u0 = u0 | self.limbs[i - 1] >> 64 - s;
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

    pub(package) const fn reversed(self: &IntBits<BITS>, bits: bool) IntBits<BITS>
        requires self.valid()
        ensures |r| r.valid()
    {
        let n = IntBits::<BITS>::nlimbs();
        let mut r = IntBits::<BITS>::zero();
        for i in 0..n {
            let v = self.limbs[i];
            r.limbs[n - 1 - i] = if bits {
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
                let cur = r.limbs[i];
                let hi = if i + 1 < n {
                    r.limbs[i + 1] << 64 - a
                } else {
                    0u64
                };
                r.limbs[i] = cur >> a | hi;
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
