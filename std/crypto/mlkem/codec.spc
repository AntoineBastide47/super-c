// ML-KEM byte encoding/decoding and coefficient compression.
import std::crypto::mlkem::core as *;
import std::crypto::secret as *;
import std::spec::seq as *;
import std::spec::arith;

spec fn below_from(f: Seq<Secret<u32>>, lo: int, hi: int, p: u32) bool {
    return forall j in lo..hi { f[j].value() < p };
}

lemma below_update(f: Seq<Secret<u32>>, lo: int, hi: int, p: u32, x: Secret<u32>)
    requires below_from(f, lo, hi, p) && 0 <= lo && lo < hi && hi <= f.len()
    ensures below_from(f.update(lo, x), lo + 1, hi, p) && f[lo].value() < p
{}

lemma below_push(f: Seq<Secret<u32>>, lo: int, hi: int, p: u32, x: Secret<u32>)
    requires below_from(f, lo, hi, p) && 0 <= lo && lo <= hi && hi < f.len() && x.value() < p
    ensures below_from(f.update(hi, x), lo, hi + 1, p)
{}

spec fn bbit(b: Seq<Secret<u8>>, bo: int, k: int) u32 {
    return if k < 0 || bo < 0 || bo + k / 8 >= b.len() {
        0
    } else {
        b[bo + k / 8].value() as u32 >> (k % 8) as u32 & 1
    };
}

spec fn dec_bits(b: Seq<Secret<u8>>, bo: int, d: int, i: int) u32 {
    return bbit(b, bo, i * d) | if d > 1 {
        bbit(b, bo, i * d + 1) << 1
    } else {
        0
    } | if d > 2 {
        bbit(b, bo, i * d + 2) << 2
    } else {
        0
    } | if d > 3 {
        bbit(b, bo, i * d + 3) << 3
    } else {
        0
    } | if d > 4 {
        bbit(b, bo, i * d + 4) << 4
    } else {
        0
    } | if d > 5 {
        bbit(b, bo, i * d + 5) << 5
    } else {
        0
    } | if d > 6 {
        bbit(b, bo, i * d + 6) << 6
    } else {
        0
    } | if d > 7 {
        bbit(b, bo, i * d + 7) << 7
    } else {
        0
    } | if d > 8 {
        bbit(b, bo, i * d + 8) << 8
    } else {
        0
    } | if d > 9 {
        bbit(b, bo, i * d + 9) << 9
    } else {
        0
    } | if d > 10 {
        bbit(b, bo, i * d + 10) << 10
    } else {
        0
    } | if d > 11 {
        bbit(b, bo, i * d + 11) << 11
    } else {
        0
    };
}

/// Return coefficient `i` of FIPS 203 `ByteDecode_d` over `b[bo..]` (modulo `q` when `d == 12`).
pub spec fn dec_coeff(b: Seq<Secret<u8>>, bo: int, d: int, i: int) u32 {
    return if d == 12 {
        dec_bits(b, bo, d, i) % 3329
    } else {
        dec_bits(b, bo, d, i)
    };
}

pub(module) spec fn decoded(f: Seq<Secret<u32>>, fo: int, b: Seq<Secret<u8>>, bo: int, d: int, c: int) Seq<Secret<u32>>
    decreases 256 - c
{
    return if c >= 256 || c < 0 || fo < 0 || fo + 256 > f.len() {
        f
    } else {
        decoded(f.update(fo + c, Secret::new(dec_coeff(b, bo, d, c))), fo, b, bo, d, c + 1)
    };
}

lemma decoded_next(
    f: Seq<Secret<u32>>,
    fo: int,
    b: Seq<Secret<u8>>,
    bo: int,
    d: int,
    c: int,
    x: Secret<u32>,
    h: Seq<Secret<u32>>,
)
    requires 0 <= c && c < 256 && 0 <= fo && fo + 256 <= f.len()
    requires x.value() == dec_coeff(b, bo, d, c) && h == f.update(fo + c, x)
    ensures decoded(f, fo, b, bo, d, c) == decoded(h, fo, b, bo, d, c + 1)
{}

lemma bbit_at(b: Seq<Secret<u8>>, bo: int, k: int, p: int, t: int)
    requires 0 <= t && t < 8 && 0 <= bo && bo <= p && p < b.len() && k == (p - bo) * 8 + t
    ensures bbit(b, bo, k) == (b[p].value() as u32 >> t as u32 & 1)
{
    arith::mod_unique(k, p - bo, t, 8);
    bbit_eq(b, bo, k, p, t);
}

lemma bbit_eq(b: Seq<Secret<u8>>, bo: int, k: int, p: int, t: int)
    requires 0 <= t && t < 8 && 0 <= bo && bo <= p && p < b.len() && k / 8 == p - bo && k % 8 == t && k >= 0
    ensures bbit(b, bo, k) == (b[p].value() as u32 >> t as u32 & 1)
{
    assert bo + k / 8 == p by {};
}

@constant_time
fn mod_q12(x: Secret<u32>) Secret<u32>
    requires x.value() < 4096
    ensures |r| r.value() == x.value() % 3329 && r.value() < 3329
{
    return Secret::pick(x.lt(Secret::new(3329u32)), x, x - Secret::new(3329u32));
}

lemma dec1_bits0(x0: u8)
    ensures (x0 as u32 & 1u32) == (x0 as u32 >> 0u32 & 1)
{}

@constant_time
fn dec1_coeff0(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 32 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 1, 8 * g as int + 0) && r.value() < 2
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 1 * (8 * g as int + 0) + 0, (bo + 1 * g + 0) as int, 0);
    dec1_bits0(x0.value());
    return x0.cast::<u32>() & Secret::new(1u32);
}

lemma dec1_bits1(x0: u8)
    ensures (x0 as u32 >> 1u32 & 1u32) == (x0 as u32 >> 1u32 & 1)
{}

@constant_time
fn dec1_coeff1(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 32 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 1, 8 * g as int + 1) && r.value() < 2
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 1 * (8 * g as int + 1) + 0, (bo + 1 * g + 0) as int, 1);
    dec1_bits1(x0.value());
    return x0.cast::<u32>() >> 1 & Secret::new(1u32);
}

lemma dec1_bits2(x0: u8)
    ensures (x0 as u32 >> 2u32 & 1u32) == (x0 as u32 >> 2u32 & 1)
{}

@constant_time
fn dec1_coeff2(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 32 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 1, 8 * g as int + 2) && r.value() < 2
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 1 * (8 * g as int + 2) + 0, (bo + 1 * g + 0) as int, 2);
    dec1_bits2(x0.value());
    return x0.cast::<u32>() >> 2 & Secret::new(1u32);
}

lemma dec1_bits3(x0: u8)
    ensures (x0 as u32 >> 3u32 & 1u32) == (x0 as u32 >> 3u32 & 1)
{}

@constant_time
fn dec1_coeff3(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 32 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 1, 8 * g as int + 3) && r.value() < 2
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 1 * (8 * g as int + 3) + 0, (bo + 1 * g + 0) as int, 3);
    dec1_bits3(x0.value());
    return x0.cast::<u32>() >> 3 & Secret::new(1u32);
}

lemma dec1_bits4(x0: u8)
    ensures (x0 as u32 >> 4u32 & 1u32) == (x0 as u32 >> 4u32 & 1)
{}

@constant_time
fn dec1_coeff4(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 32 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 1, 8 * g as int + 4) && r.value() < 2
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 1 * (8 * g as int + 4) + 0, (bo + 1 * g + 0) as int, 4);
    dec1_bits4(x0.value());
    return x0.cast::<u32>() >> 4 & Secret::new(1u32);
}

lemma dec1_bits5(x0: u8)
    ensures (x0 as u32 >> 5u32 & 1u32) == (x0 as u32 >> 5u32 & 1)
{}

@constant_time
fn dec1_coeff5(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 32 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 1, 8 * g as int + 5) && r.value() < 2
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 1 * (8 * g as int + 5) + 0, (bo + 1 * g + 0) as int, 5);
    dec1_bits5(x0.value());
    return x0.cast::<u32>() >> 5 & Secret::new(1u32);
}

lemma dec1_bits6(x0: u8)
    ensures (x0 as u32 >> 6u32 & 1u32) == (x0 as u32 >> 6u32 & 1)
{}

@constant_time
fn dec1_coeff6(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 32 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 1, 8 * g as int + 6) && r.value() < 2
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 1 * (8 * g as int + 6) + 0, (bo + 1 * g + 0) as int, 6);
    dec1_bits6(x0.value());
    return x0.cast::<u32>() >> 6 & Secret::new(1u32);
}

lemma dec1_bits7(x0: u8)
    ensures (x0 as u32 >> 7u32 & 1u32) == (x0 as u32 >> 7u32 & 1)
{}

@constant_time
fn dec1_coeff7(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 32 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 1, 8 * g as int + 7) && r.value() < 2
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 1 * (8 * g as int + 7) + 0, (bo + 1 * g + 0) as int, 7);
    dec1_bits7(x0.value());
    return x0.cast::<u32>() >> 7 & Secret::new(1u32);
}

@constant_time
fn dec1_part0(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 32 && fo as int + 256 <= f.len() as int && bo as int + 32 <= b.len() as int && reduced(f.view())
    requires below_from(f.view(), fo as int, fo as int + 8 * g as int + 0, 2)
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures below_from(f.view(), fo as int, fo as int + 8 * g as int + 4, 2)
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 1, 8 * g as int + 0) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        1,
        8 * g as int + 4,
    )
{
    ghost let h0 = f.view();
    let r0 = dec1_coeff0(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 0) as int, r0);
    below_push(f.view(), fo as int, (fo + 8 * g + 0) as int, 2, r0);
    f[fo + 8 * g + 0] = r0;
    decoded_next(h0, fo as int, b.view(), bo as int, 1, 8 * g as int + 0, r0, f.view());
    ghost let h1 = f.view();
    let r1 = dec1_coeff1(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 1) as int, r1);
    below_push(f.view(), fo as int, (fo + 8 * g + 1) as int, 2, r1);
    f[fo + 8 * g + 1] = r1;
    decoded_next(h1, fo as int, b.view(), bo as int, 1, 8 * g as int + 1, r1, f.view());
    ghost let h2 = f.view();
    let r2 = dec1_coeff2(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 2) as int, r2);
    below_push(f.view(), fo as int, (fo + 8 * g + 2) as int, 2, r2);
    f[fo + 8 * g + 2] = r2;
    decoded_next(h2, fo as int, b.view(), bo as int, 1, 8 * g as int + 2, r2, f.view());
    ghost let h3 = f.view();
    let r3 = dec1_coeff3(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 3) as int, r3);
    below_push(f.view(), fo as int, (fo + 8 * g + 3) as int, 2, r3);
    f[fo + 8 * g + 3] = r3;
    decoded_next(h3, fo as int, b.view(), bo as int, 1, 8 * g as int + 3, r3, f.view());
}

@constant_time
fn dec1_part4(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 32 && fo as int + 256 <= f.len() as int && bo as int + 32 <= b.len() as int && reduced(f.view())
    requires below_from(f.view(), fo as int, fo as int + 8 * g as int + 4, 2)
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures below_from(f.view(), fo as int, fo as int + 8 * g as int + 8, 2)
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 1, 8 * g as int + 4) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        1,
        8 * g as int + 8,
    )
{
    ghost let h4 = f.view();
    let r4 = dec1_coeff4(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 4) as int, r4);
    below_push(f.view(), fo as int, (fo + 8 * g + 4) as int, 2, r4);
    f[fo + 8 * g + 4] = r4;
    decoded_next(h4, fo as int, b.view(), bo as int, 1, 8 * g as int + 4, r4, f.view());
    ghost let h5 = f.view();
    let r5 = dec1_coeff5(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 5) as int, r5);
    below_push(f.view(), fo as int, (fo + 8 * g + 5) as int, 2, r5);
    f[fo + 8 * g + 5] = r5;
    decoded_next(h5, fo as int, b.view(), bo as int, 1, 8 * g as int + 5, r5, f.view());
    ghost let h6 = f.view();
    let r6 = dec1_coeff6(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 6) as int, r6);
    below_push(f.view(), fo as int, (fo + 8 * g + 6) as int, 2, r6);
    f[fo + 8 * g + 6] = r6;
    decoded_next(h6, fo as int, b.view(), bo as int, 1, 8 * g as int + 6, r6, f.view());
    ghost let h7 = f.view();
    let r7 = dec1_coeff7(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 7) as int, r7);
    below_push(f.view(), fo as int, (fo + 8 * g + 7) as int, 2, r7);
    f[fo + 8 * g + 7] = r7;
    decoded_next(h7, fo as int, b.view(), bo as int, 1, 8 * g as int + 7, r7, f.view());
}

@constant_time
pub(module) fn decode1(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize)
    requires fo as int + 256 <= f.len() as int && bo as int + 32 <= b.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == decoded(
        old(f.view()),
        fo as int,
        b.view(),
        bo as int,
        1,
        0,
    )
    ensures below_from(f.view(), fo as int, fo as int + 256, 2)
{
    for g in 0usize..32
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), fo as int, fo as int + 8 * g as int, 2)
        invariant decoded(f.view(), fo as int, b.view(), bo as int, 1, 8 * g as int) == decoded(
            old(f.view()),
            fo as int,
            b.view(),
            bo as int,
            1,
            0,
        )
    {
        dec1_part0(f, fo, b, bo, g);
        dec1_part4(f, fo, b, bo, g);
    }
    assert decoded(f.view(), fo as int, b.view(), bo as int, 1, 256) == f.view() by {};
}

lemma dec4_bits0(x0: u8)
    ensures (x0 as u32 & 15u32) == (x0 as u32 >> 0u32 & 1 | (x0 as u32 >> 1u32 & 1) << 1 | (x0 as u32 >> 2u32 & 1) << 2 | (x0 as u32 >> 3u32 & 1) << 3)
{}

@constant_time
fn dec4_coeff0(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 128 && bo as int + 128 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 4, 2 * g as int + 0) && r.value() < 16
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 4 * (2 * g as int + 0) + 0, (bo + 1 * g + 0) as int, 0);
    bbit_at(b.view(), bo as int, 4 * (2 * g as int + 0) + 1, (bo + 1 * g + 0) as int, 1);
    bbit_at(b.view(), bo as int, 4 * (2 * g as int + 0) + 2, (bo + 1 * g + 0) as int, 2);
    bbit_at(b.view(), bo as int, 4 * (2 * g as int + 0) + 3, (bo + 1 * g + 0) as int, 3);
    dec4_bits0(x0.value());
    return x0.cast::<u32>() & Secret::new(15u32);
}

lemma dec4_bits1(x0: u8)
    ensures (x0 as u32 >> 4u32 & 15u32) == (x0 as u32 >> 4u32 & 1 | (x0 as u32 >> 5u32 & 1) << 1 | (x0 as u32 >> 6u32 & 1) << 2 | (x0 as u32 >> 7u32 & 1) << 3)
{}

@constant_time
fn dec4_coeff1(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 128 && bo as int + 128 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 4, 2 * g as int + 1) && r.value() < 16
{
    let x0 = b[bo + 1 * g + 0];
    bbit_at(b.view(), bo as int, 4 * (2 * g as int + 1) + 0, (bo + 1 * g + 0) as int, 4);
    bbit_at(b.view(), bo as int, 4 * (2 * g as int + 1) + 1, (bo + 1 * g + 0) as int, 5);
    bbit_at(b.view(), bo as int, 4 * (2 * g as int + 1) + 2, (bo + 1 * g + 0) as int, 6);
    bbit_at(b.view(), bo as int, 4 * (2 * g as int + 1) + 3, (bo + 1 * g + 0) as int, 7);
    dec4_bits1(x0.value());
    return x0.cast::<u32>() >> 4 & Secret::new(15u32);
}

@constant_time
fn dec4_part0(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 128 && fo as int + 256 <= f.len() as int && bo as int + 128 <= b.len() as int && reduced(f.view())
    requires below_from(f.view(), fo as int, fo as int + 2 * g as int + 0, 16)
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures below_from(f.view(), fo as int, fo as int + 2 * g as int + 2, 16)
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 4, 2 * g as int + 0) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        4,
        2 * g as int + 2,
    )
{
    ghost let h0 = f.view();
    let r0 = dec4_coeff0(b, bo, g);
    reduced_update(f.view(), (fo + 2 * g + 0) as int, r0);
    below_push(f.view(), fo as int, (fo + 2 * g + 0) as int, 16, r0);
    f[fo + 2 * g + 0] = r0;
    decoded_next(h0, fo as int, b.view(), bo as int, 4, 2 * g as int + 0, r0, f.view());
    ghost let h1 = f.view();
    let r1 = dec4_coeff1(b, bo, g);
    reduced_update(f.view(), (fo + 2 * g + 1) as int, r1);
    below_push(f.view(), fo as int, (fo + 2 * g + 1) as int, 16, r1);
    f[fo + 2 * g + 1] = r1;
    decoded_next(h1, fo as int, b.view(), bo as int, 4, 2 * g as int + 1, r1, f.view());
}

@constant_time
fn decode4(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize)
    requires fo as int + 256 <= f.len() as int && bo as int + 128 <= b.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == decoded(
        old(f.view()),
        fo as int,
        b.view(),
        bo as int,
        4,
        0,
    )
    ensures below_from(f.view(), fo as int, fo as int + 256, 16)
{
    for g in 0usize..128
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), fo as int, fo as int + 2 * g as int, 16)
        invariant decoded(f.view(), fo as int, b.view(), bo as int, 4, 2 * g as int) == decoded(
            old(f.view()),
            fo as int,
            b.view(),
            bo as int,
            4,
            0,
        )
    {
        dec4_part0(f, fo, b, bo, g);
    }
    assert decoded(f.view(), fo as int, b.view(), bo as int, 4, 256) == f.view() by {};
}

lemma dec5_bits0(x0: u8)
    ensures (x0 as u32 & 31u32) == (x0 as u32 >> 0u32 & 1 | (x0 as u32 >> 1u32 & 1) << 1 | (x0 as u32 >> 2u32 & 1) << 2 | (x0 as u32 >> 3u32 & 1) << 3 | (x0 as u32 >> 4u32 & 1) << 4)
{}

@constant_time
fn dec5_coeff0(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 160 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 5, 8 * g as int + 0) && r.value() < 32
{
    let x0 = b[bo + 5 * g + 0];
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 0) + 0, (bo + 5 * g + 0) as int, 0);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 0) + 1, (bo + 5 * g + 0) as int, 1);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 0) + 2, (bo + 5 * g + 0) as int, 2);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 0) + 3, (bo + 5 * g + 0) as int, 3);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 0) + 4, (bo + 5 * g + 0) as int, 4);
    dec5_bits0(x0.value());
    return x0.cast::<u32>() & Secret::new(31u32);
}

lemma dec5_bits1(x0: u8, x1: u8)
    ensures (x0 as u32 >> 5u32 & 7u32 | (x1 as u32 & 3u32) << 3u32) == (x0 as u32 >> 5u32 & 1 | (x0 as u32 >> 6u32 & 1) << 1 | (x0 as u32 >> 7u32 & 1) << 2 | (x1 as u32 >> 0u32 & 1) << 3 | (x1 as u32 >> 1u32 & 1) << 4)
{}

@constant_time
fn dec5_coeff1(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 160 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 5, 8 * g as int + 1) && r.value() < 32
{
    let x0 = b[bo + 5 * g + 0];
    let x1 = b[bo + 5 * g + 1];
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 1) + 0, (bo + 5 * g + 0) as int, 5);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 1) + 1, (bo + 5 * g + 0) as int, 6);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 1) + 2, (bo + 5 * g + 0) as int, 7);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 1) + 3, (bo + 5 * g + 1) as int, 0);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 1) + 4, (bo + 5 * g + 1) as int, 1);
    dec5_bits1(x0.value(), x1.value());
    return x0.cast::<u32>() >> 5 & Secret::new(7u32) | (x1.cast::<u32>() & Secret::new(3u32)) << 3;
}

lemma dec5_bits2(x1: u8)
    ensures (x1 as u32 >> 2u32 & 31u32) == (x1 as u32 >> 2u32 & 1 | (x1 as u32 >> 3u32 & 1) << 1 | (x1 as u32 >> 4u32 & 1) << 2 | (x1 as u32 >> 5u32 & 1) << 3 | (x1 as u32 >> 6u32 & 1) << 4)
{}

@constant_time
fn dec5_coeff2(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 160 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 5, 8 * g as int + 2) && r.value() < 32
{
    let x1 = b[bo + 5 * g + 1];
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 2) + 0, (bo + 5 * g + 1) as int, 2);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 2) + 1, (bo + 5 * g + 1) as int, 3);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 2) + 2, (bo + 5 * g + 1) as int, 4);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 2) + 3, (bo + 5 * g + 1) as int, 5);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 2) + 4, (bo + 5 * g + 1) as int, 6);
    dec5_bits2(x1.value());
    return x1.cast::<u32>() >> 2 & Secret::new(31u32);
}

lemma dec5_bits3(x1: u8, x2: u8)
    ensures (x1 as u32 >> 7u32 & 1u32 | (x2 as u32 & 15u32) << 1u32) == (x1 as u32 >> 7u32 & 1 | (x2 as u32 >> 0u32 & 1) << 1 | (x2 as u32 >> 1u32 & 1) << 2 | (x2 as u32 >> 2u32 & 1) << 3 | (x2 as u32 >> 3u32 & 1) << 4)
{}

@constant_time
fn dec5_coeff3(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 160 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 5, 8 * g as int + 3) && r.value() < 32
{
    let x1 = b[bo + 5 * g + 1];
    let x2 = b[bo + 5 * g + 2];
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 3) + 0, (bo + 5 * g + 1) as int, 7);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 3) + 1, (bo + 5 * g + 2) as int, 0);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 3) + 2, (bo + 5 * g + 2) as int, 1);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 3) + 3, (bo + 5 * g + 2) as int, 2);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 3) + 4, (bo + 5 * g + 2) as int, 3);
    dec5_bits3(x1.value(), x2.value());
    return x1.cast::<u32>() >> 7 & Secret::new(1u32) | (x2.cast::<u32>() & Secret::new(15u32)) << 1;
}

lemma dec5_bits4(x2: u8, x3: u8)
    ensures (x2 as u32 >> 4u32 & 15u32 | (x3 as u32 & 1u32) << 4u32) == (x2 as u32 >> 4u32 & 1 | (x2 as u32 >> 5u32 & 1) << 1 | (x2 as u32 >> 6u32 & 1) << 2 | (x2 as u32 >> 7u32 & 1) << 3 | (x3 as u32 >> 0u32 & 1) << 4)
{}

@constant_time
fn dec5_coeff4(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 160 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 5, 8 * g as int + 4) && r.value() < 32
{
    let x2 = b[bo + 5 * g + 2];
    let x3 = b[bo + 5 * g + 3];
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 4) + 0, (bo + 5 * g + 2) as int, 4);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 4) + 1, (bo + 5 * g + 2) as int, 5);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 4) + 2, (bo + 5 * g + 2) as int, 6);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 4) + 3, (bo + 5 * g + 2) as int, 7);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 4) + 4, (bo + 5 * g + 3) as int, 0);
    dec5_bits4(x2.value(), x3.value());
    return x2.cast::<u32>() >> 4 & Secret::new(15u32) | (x3.cast::<u32>() & Secret::new(1u32)) << 4;
}

lemma dec5_bits5(x3: u8)
    ensures (x3 as u32 >> 1u32 & 31u32) == (x3 as u32 >> 1u32 & 1 | (x3 as u32 >> 2u32 & 1) << 1 | (x3 as u32 >> 3u32 & 1) << 2 | (x3 as u32 >> 4u32 & 1) << 3 | (x3 as u32 >> 5u32 & 1) << 4)
{}

@constant_time
fn dec5_coeff5(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 160 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 5, 8 * g as int + 5) && r.value() < 32
{
    let x3 = b[bo + 5 * g + 3];
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 5) + 0, (bo + 5 * g + 3) as int, 1);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 5) + 1, (bo + 5 * g + 3) as int, 2);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 5) + 2, (bo + 5 * g + 3) as int, 3);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 5) + 3, (bo + 5 * g + 3) as int, 4);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 5) + 4, (bo + 5 * g + 3) as int, 5);
    dec5_bits5(x3.value());
    return x3.cast::<u32>() >> 1 & Secret::new(31u32);
}

lemma dec5_bits6(x3: u8, x4: u8)
    ensures (x3 as u32 >> 6u32 & 3u32 | (x4 as u32 & 7u32) << 2u32) == (x3 as u32 >> 6u32 & 1 | (x3 as u32 >> 7u32 & 1) << 1 | (x4 as u32 >> 0u32 & 1) << 2 | (x4 as u32 >> 1u32 & 1) << 3 | (x4 as u32 >> 2u32 & 1) << 4)
{}

@constant_time
fn dec5_coeff6(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 160 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 5, 8 * g as int + 6) && r.value() < 32
{
    let x3 = b[bo + 5 * g + 3];
    let x4 = b[bo + 5 * g + 4];
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 6) + 0, (bo + 5 * g + 3) as int, 6);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 6) + 1, (bo + 5 * g + 3) as int, 7);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 6) + 2, (bo + 5 * g + 4) as int, 0);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 6) + 3, (bo + 5 * g + 4) as int, 1);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 6) + 4, (bo + 5 * g + 4) as int, 2);
    dec5_bits6(x3.value(), x4.value());
    return x3.cast::<u32>() >> 6 & Secret::new(3u32) | (x4.cast::<u32>() & Secret::new(7u32)) << 2;
}

lemma dec5_bits7(x4: u8)
    ensures (x4 as u32 >> 3u32 & 31u32) == (x4 as u32 >> 3u32 & 1 | (x4 as u32 >> 4u32 & 1) << 1 | (x4 as u32 >> 5u32 & 1) << 2 | (x4 as u32 >> 6u32 & 1) << 3 | (x4 as u32 >> 7u32 & 1) << 4)
{}

@constant_time
fn dec5_coeff7(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 160 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 5, 8 * g as int + 7) && r.value() < 32
{
    let x4 = b[bo + 5 * g + 4];
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 7) + 0, (bo + 5 * g + 4) as int, 3);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 7) + 1, (bo + 5 * g + 4) as int, 4);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 7) + 2, (bo + 5 * g + 4) as int, 5);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 7) + 3, (bo + 5 * g + 4) as int, 6);
    bbit_at(b.view(), bo as int, 5 * (8 * g as int + 7) + 4, (bo + 5 * g + 4) as int, 7);
    dec5_bits7(x4.value());
    return x4.cast::<u32>() >> 3 & Secret::new(31u32);
}

@constant_time
fn dec5_part0(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 32 && fo as int + 256 <= f.len() as int && bo as int + 160 <= b.len() as int && reduced(f.view())
    requires below_from(f.view(), fo as int, fo as int + 8 * g as int + 0, 32)
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures below_from(f.view(), fo as int, fo as int + 8 * g as int + 4, 32)
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 5, 8 * g as int + 0) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        5,
        8 * g as int + 4,
    )
{
    ghost let h0 = f.view();
    let r0 = dec5_coeff0(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 0) as int, r0);
    below_push(f.view(), fo as int, (fo + 8 * g + 0) as int, 32, r0);
    f[fo + 8 * g + 0] = r0;
    decoded_next(h0, fo as int, b.view(), bo as int, 5, 8 * g as int + 0, r0, f.view());
    ghost let h1 = f.view();
    let r1 = dec5_coeff1(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 1) as int, r1);
    below_push(f.view(), fo as int, (fo + 8 * g + 1) as int, 32, r1);
    f[fo + 8 * g + 1] = r1;
    decoded_next(h1, fo as int, b.view(), bo as int, 5, 8 * g as int + 1, r1, f.view());
    ghost let h2 = f.view();
    let r2 = dec5_coeff2(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 2) as int, r2);
    below_push(f.view(), fo as int, (fo + 8 * g + 2) as int, 32, r2);
    f[fo + 8 * g + 2] = r2;
    decoded_next(h2, fo as int, b.view(), bo as int, 5, 8 * g as int + 2, r2, f.view());
    ghost let h3 = f.view();
    let r3 = dec5_coeff3(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 3) as int, r3);
    below_push(f.view(), fo as int, (fo + 8 * g + 3) as int, 32, r3);
    f[fo + 8 * g + 3] = r3;
    decoded_next(h3, fo as int, b.view(), bo as int, 5, 8 * g as int + 3, r3, f.view());
}

@constant_time
fn dec5_part4(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 32 && fo as int + 256 <= f.len() as int && bo as int + 160 <= b.len() as int && reduced(f.view())
    requires below_from(f.view(), fo as int, fo as int + 8 * g as int + 4, 32)
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures below_from(f.view(), fo as int, fo as int + 8 * g as int + 8, 32)
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 5, 8 * g as int + 4) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        5,
        8 * g as int + 8,
    )
{
    ghost let h4 = f.view();
    let r4 = dec5_coeff4(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 4) as int, r4);
    below_push(f.view(), fo as int, (fo + 8 * g + 4) as int, 32, r4);
    f[fo + 8 * g + 4] = r4;
    decoded_next(h4, fo as int, b.view(), bo as int, 5, 8 * g as int + 4, r4, f.view());
    ghost let h5 = f.view();
    let r5 = dec5_coeff5(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 5) as int, r5);
    below_push(f.view(), fo as int, (fo + 8 * g + 5) as int, 32, r5);
    f[fo + 8 * g + 5] = r5;
    decoded_next(h5, fo as int, b.view(), bo as int, 5, 8 * g as int + 5, r5, f.view());
    ghost let h6 = f.view();
    let r6 = dec5_coeff6(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 6) as int, r6);
    below_push(f.view(), fo as int, (fo + 8 * g + 6) as int, 32, r6);
    f[fo + 8 * g + 6] = r6;
    decoded_next(h6, fo as int, b.view(), bo as int, 5, 8 * g as int + 6, r6, f.view());
    ghost let h7 = f.view();
    let r7 = dec5_coeff7(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 7) as int, r7);
    below_push(f.view(), fo as int, (fo + 8 * g + 7) as int, 32, r7);
    f[fo + 8 * g + 7] = r7;
    decoded_next(h7, fo as int, b.view(), bo as int, 5, 8 * g as int + 7, r7, f.view());
}

@constant_time
fn decode5(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize)
    requires fo as int + 256 <= f.len() as int && bo as int + 160 <= b.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == decoded(
        old(f.view()),
        fo as int,
        b.view(),
        bo as int,
        5,
        0,
    )
    ensures below_from(f.view(), fo as int, fo as int + 256, 32)
{
    for g in 0usize..32
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), fo as int, fo as int + 8 * g as int, 32)
        invariant decoded(f.view(), fo as int, b.view(), bo as int, 5, 8 * g as int) == decoded(
            old(f.view()),
            fo as int,
            b.view(),
            bo as int,
            5,
            0,
        )
    {
        dec5_part0(f, fo, b, bo, g);
        dec5_part4(f, fo, b, bo, g);
    }
    assert decoded(f.view(), fo as int, b.view(), bo as int, 5, 256) == f.view() by {};
}

lemma dec10_bits0(x0: u8, x1: u8)
    ensures (x0 as u32 | (x1 as u32 & 3u32) << 8u32) == (x0 as u32 >> 0u32 & 1 | (x0 as u32 >> 1u32 & 1) << 1 | (x0 as u32 >> 2u32 & 1) << 2 | (x0 as u32 >> 3u32 & 1) << 3 | (x0 as u32 >> 4u32 & 1) << 4 | (x0 as u32 >> 5u32 & 1) << 5 | (x0 as u32 >> 6u32 & 1) << 6 | (x0 as u32 >> 7u32 & 1) << 7 | (x1 as u32 >> 0u32 & 1) << 8 | (x1 as u32 >> 1u32 & 1) << 9)
{}

@constant_time
fn dec10_coeff0(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 64 && bo as int + 320 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 10, 4 * g as int + 0) && r.value() < 1024
{
    let x0 = b[bo + 5 * g + 0];
    let x1 = b[bo + 5 * g + 1];
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 0, (bo + 5 * g + 0) as int, 0);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 1, (bo + 5 * g + 0) as int, 1);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 2, (bo + 5 * g + 0) as int, 2);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 3, (bo + 5 * g + 0) as int, 3);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 4, (bo + 5 * g + 0) as int, 4);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 5, (bo + 5 * g + 0) as int, 5);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 6, (bo + 5 * g + 0) as int, 6);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 7, (bo + 5 * g + 0) as int, 7);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 8, (bo + 5 * g + 1) as int, 0);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 0) + 9, (bo + 5 * g + 1) as int, 1);
    dec10_bits0(x0.value(), x1.value());
    return x0.cast::<u32>() | (x1.cast::<u32>() & Secret::new(3u32)) << 8;
}

lemma dec10_bits1(x1: u8, x2: u8)
    ensures (x1 as u32 >> 2u32 & 63u32 | (x2 as u32 & 15u32) << 6u32) == (x1 as u32 >> 2u32 & 1 | (x1 as u32 >> 3u32 & 1) << 1 | (x1 as u32 >> 4u32 & 1) << 2 | (x1 as u32 >> 5u32 & 1) << 3 | (x1 as u32 >> 6u32 & 1) << 4 | (x1 as u32 >> 7u32 & 1) << 5 | (x2 as u32 >> 0u32 & 1) << 6 | (x2 as u32 >> 1u32 & 1) << 7 | (x2 as u32 >> 2u32 & 1) << 8 | (x2 as u32 >> 3u32 & 1) << 9)
{}

@constant_time
fn dec10_coeff1(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 64 && bo as int + 320 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 10, 4 * g as int + 1) && r.value() < 1024
{
    let x1 = b[bo + 5 * g + 1];
    let x2 = b[bo + 5 * g + 2];
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 0, (bo + 5 * g + 1) as int, 2);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 1, (bo + 5 * g + 1) as int, 3);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 2, (bo + 5 * g + 1) as int, 4);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 3, (bo + 5 * g + 1) as int, 5);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 4, (bo + 5 * g + 1) as int, 6);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 5, (bo + 5 * g + 1) as int, 7);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 6, (bo + 5 * g + 2) as int, 0);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 7, (bo + 5 * g + 2) as int, 1);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 8, (bo + 5 * g + 2) as int, 2);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 1) + 9, (bo + 5 * g + 2) as int, 3);
    dec10_bits1(x1.value(), x2.value());
    return x1.cast::<u32>() >> 2 & Secret::new(63u32) | (x2.cast::<u32>() & Secret::new(15u32)) << 6;
}

lemma dec10_bits2(x2: u8, x3: u8)
    ensures (x2 as u32 >> 4u32 & 15u32 | (x3 as u32 & 63u32) << 4u32) == (x2 as u32 >> 4u32 & 1 | (x2 as u32 >> 5u32 & 1) << 1 | (x2 as u32 >> 6u32 & 1) << 2 | (x2 as u32 >> 7u32 & 1) << 3 | (x3 as u32 >> 0u32 & 1) << 4 | (x3 as u32 >> 1u32 & 1) << 5 | (x3 as u32 >> 2u32 & 1) << 6 | (x3 as u32 >> 3u32 & 1) << 7 | (x3 as u32 >> 4u32 & 1) << 8 | (x3 as u32 >> 5u32 & 1) << 9)
{}

@constant_time
fn dec10_coeff2(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 64 && bo as int + 320 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 10, 4 * g as int + 2) && r.value() < 1024
{
    let x2 = b[bo + 5 * g + 2];
    let x3 = b[bo + 5 * g + 3];
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 0, (bo + 5 * g + 2) as int, 4);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 1, (bo + 5 * g + 2) as int, 5);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 2, (bo + 5 * g + 2) as int, 6);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 3, (bo + 5 * g + 2) as int, 7);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 4, (bo + 5 * g + 3) as int, 0);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 5, (bo + 5 * g + 3) as int, 1);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 6, (bo + 5 * g + 3) as int, 2);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 7, (bo + 5 * g + 3) as int, 3);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 8, (bo + 5 * g + 3) as int, 4);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 2) + 9, (bo + 5 * g + 3) as int, 5);
    dec10_bits2(x2.value(), x3.value());
    return x2.cast::<u32>() >> 4 & Secret::new(15u32) | (x3.cast::<u32>() & Secret::new(63u32)) << 4;
}

lemma dec10_bits3(x3: u8, x4: u8)
    ensures (x3 as u32 >> 6u32 & 3u32 | x4 as u32 << 2u32) == (x3 as u32 >> 6u32 & 1 | (x3 as u32 >> 7u32 & 1) << 1 | (x4 as u32 >> 0u32 & 1) << 2 | (x4 as u32 >> 1u32 & 1) << 3 | (x4 as u32 >> 2u32 & 1) << 4 | (x4 as u32 >> 3u32 & 1) << 5 | (x4 as u32 >> 4u32 & 1) << 6 | (x4 as u32 >> 5u32 & 1) << 7 | (x4 as u32 >> 6u32 & 1) << 8 | (x4 as u32 >> 7u32 & 1) << 9)
{}

@constant_time
fn dec10_coeff3(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 64 && bo as int + 320 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 10, 4 * g as int + 3) && r.value() < 1024
{
    let x3 = b[bo + 5 * g + 3];
    let x4 = b[bo + 5 * g + 4];
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 0, (bo + 5 * g + 3) as int, 6);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 1, (bo + 5 * g + 3) as int, 7);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 2, (bo + 5 * g + 4) as int, 0);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 3, (bo + 5 * g + 4) as int, 1);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 4, (bo + 5 * g + 4) as int, 2);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 5, (bo + 5 * g + 4) as int, 3);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 6, (bo + 5 * g + 4) as int, 4);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 7, (bo + 5 * g + 4) as int, 5);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 8, (bo + 5 * g + 4) as int, 6);
    bbit_at(b.view(), bo as int, 10 * (4 * g as int + 3) + 9, (bo + 5 * g + 4) as int, 7);
    dec10_bits3(x3.value(), x4.value());
    return x3.cast::<u32>() >> 6 & Secret::new(3u32) | x4.cast::<u32>() << 2;
}

@constant_time
fn dec10_part0(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 64 && fo as int + 256 <= f.len() as int && bo as int + 320 <= b.len() as int && reduced(f.view())
    requires below_from(f.view(), fo as int, fo as int + 4 * g as int + 0, 1024)
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures below_from(f.view(), fo as int, fo as int + 4 * g as int + 4, 1024)
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 10, 4 * g as int + 0) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        10,
        4 * g as int + 4,
    )
{
    ghost let h0 = f.view();
    let r0 = dec10_coeff0(b, bo, g);
    reduced_update(f.view(), (fo + 4 * g + 0) as int, r0);
    below_push(f.view(), fo as int, (fo + 4 * g + 0) as int, 1024, r0);
    f[fo + 4 * g + 0] = r0;
    decoded_next(h0, fo as int, b.view(), bo as int, 10, 4 * g as int + 0, r0, f.view());
    ghost let h1 = f.view();
    let r1 = dec10_coeff1(b, bo, g);
    reduced_update(f.view(), (fo + 4 * g + 1) as int, r1);
    below_push(f.view(), fo as int, (fo + 4 * g + 1) as int, 1024, r1);
    f[fo + 4 * g + 1] = r1;
    decoded_next(h1, fo as int, b.view(), bo as int, 10, 4 * g as int + 1, r1, f.view());
    ghost let h2 = f.view();
    let r2 = dec10_coeff2(b, bo, g);
    reduced_update(f.view(), (fo + 4 * g + 2) as int, r2);
    below_push(f.view(), fo as int, (fo + 4 * g + 2) as int, 1024, r2);
    f[fo + 4 * g + 2] = r2;
    decoded_next(h2, fo as int, b.view(), bo as int, 10, 4 * g as int + 2, r2, f.view());
    ghost let h3 = f.view();
    let r3 = dec10_coeff3(b, bo, g);
    reduced_update(f.view(), (fo + 4 * g + 3) as int, r3);
    below_push(f.view(), fo as int, (fo + 4 * g + 3) as int, 1024, r3);
    f[fo + 4 * g + 3] = r3;
    decoded_next(h3, fo as int, b.view(), bo as int, 10, 4 * g as int + 3, r3, f.view());
}

@constant_time
fn decode10(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize)
    requires fo as int + 256 <= f.len() as int && bo as int + 320 <= b.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == decoded(
        old(f.view()),
        fo as int,
        b.view(),
        bo as int,
        10,
        0,
    )
    ensures below_from(f.view(), fo as int, fo as int + 256, 1024)
{
    for g in 0usize..64
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), fo as int, fo as int + 4 * g as int, 1024)
        invariant decoded(f.view(), fo as int, b.view(), bo as int, 10, 4 * g as int) == decoded(
            old(f.view()),
            fo as int,
            b.view(),
            bo as int,
            10,
            0,
        )
    {
        dec10_part0(f, fo, b, bo, g);
    }
    assert decoded(f.view(), fo as int, b.view(), bo as int, 10, 256) == f.view() by {};
}

lemma dec11_bits0(x0: u8, x1: u8)
    ensures (x0 as u32 | (x1 as u32 & 7u32) << 8u32) == (x0 as u32 >> 0u32 & 1 | (x0 as u32 >> 1u32 & 1) << 1 | (x0 as u32 >> 2u32 & 1) << 2 | (x0 as u32 >> 3u32 & 1) << 3 | (x0 as u32 >> 4u32 & 1) << 4 | (x0 as u32 >> 5u32 & 1) << 5 | (x0 as u32 >> 6u32 & 1) << 6 | (x0 as u32 >> 7u32 & 1) << 7 | (x1 as u32 >> 0u32 & 1) << 8 | (x1 as u32 >> 1u32 & 1) << 9 | (x1 as u32 >> 2u32 & 1) << 10)
{}

@constant_time
fn dec11_coeff0(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 352 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 11, 8 * g as int + 0) && r.value() < 2048
{
    let x0 = b[bo + 11 * g + 0];
    let x1 = b[bo + 11 * g + 1];
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 0, (bo + 11 * g + 0) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 1, (bo + 11 * g + 0) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 2, (bo + 11 * g + 0) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 3, (bo + 11 * g + 0) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 4, (bo + 11 * g + 0) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 5, (bo + 11 * g + 0) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 6, (bo + 11 * g + 0) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 7, (bo + 11 * g + 0) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 8, (bo + 11 * g + 1) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 9, (bo + 11 * g + 1) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 0) + 10, (bo + 11 * g + 1) as int, 2);
    dec11_bits0(x0.value(), x1.value());
    return x0.cast::<u32>() | (x1.cast::<u32>() & Secret::new(7u32)) << 8;
}

lemma dec11_bits1(x1: u8, x2: u8)
    ensures (x1 as u32 >> 3u32 & 31u32 | (x2 as u32 & 63u32) << 5u32) == (x1 as u32 >> 3u32 & 1 | (x1 as u32 >> 4u32 & 1) << 1 | (x1 as u32 >> 5u32 & 1) << 2 | (x1 as u32 >> 6u32 & 1) << 3 | (x1 as u32 >> 7u32 & 1) << 4 | (x2 as u32 >> 0u32 & 1) << 5 | (x2 as u32 >> 1u32 & 1) << 6 | (x2 as u32 >> 2u32 & 1) << 7 | (x2 as u32 >> 3u32 & 1) << 8 | (x2 as u32 >> 4u32 & 1) << 9 | (x2 as u32 >> 5u32 & 1) << 10)
{}

@constant_time
fn dec11_coeff1(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 352 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 11, 8 * g as int + 1) && r.value() < 2048
{
    let x1 = b[bo + 11 * g + 1];
    let x2 = b[bo + 11 * g + 2];
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 0, (bo + 11 * g + 1) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 1, (bo + 11 * g + 1) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 2, (bo + 11 * g + 1) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 3, (bo + 11 * g + 1) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 4, (bo + 11 * g + 1) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 5, (bo + 11 * g + 2) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 6, (bo + 11 * g + 2) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 7, (bo + 11 * g + 2) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 8, (bo + 11 * g + 2) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 9, (bo + 11 * g + 2) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 1) + 10, (bo + 11 * g + 2) as int, 5);
    dec11_bits1(x1.value(), x2.value());
    return x1.cast::<u32>() >> 3 & Secret::new(31u32) | (x2.cast::<u32>() & Secret::new(63u32)) << 5;
}

lemma dec11_bits2(x2: u8, x3: u8, x4: u8)
    ensures (x2 as u32 >> 6u32 & 3u32 | x3 as u32 << 2u32 | (x4 as u32 & 1u32) << 10u32) == (x2 as u32 >> 6u32 & 1 | (x2 as u32 >> 7u32 & 1) << 1 | (x3 as u32 >> 0u32 & 1) << 2 | (x3 as u32 >> 1u32 & 1) << 3 | (x3 as u32 >> 2u32 & 1) << 4 | (x3 as u32 >> 3u32 & 1) << 5 | (x3 as u32 >> 4u32 & 1) << 6 | (x3 as u32 >> 5u32 & 1) << 7 | (x3 as u32 >> 6u32 & 1) << 8 | (x3 as u32 >> 7u32 & 1) << 9 | (x4 as u32 >> 0u32 & 1) << 10)
{}

@constant_time
fn dec11_coeff2(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 352 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 11, 8 * g as int + 2) && r.value() < 2048
{
    let x2 = b[bo + 11 * g + 2];
    let x3 = b[bo + 11 * g + 3];
    let x4 = b[bo + 11 * g + 4];
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 0, (bo + 11 * g + 2) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 1, (bo + 11 * g + 2) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 2, (bo + 11 * g + 3) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 3, (bo + 11 * g + 3) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 4, (bo + 11 * g + 3) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 5, (bo + 11 * g + 3) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 6, (bo + 11 * g + 3) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 7, (bo + 11 * g + 3) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 8, (bo + 11 * g + 3) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 9, (bo + 11 * g + 3) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 2) + 10, (bo + 11 * g + 4) as int, 0);
    dec11_bits2(x2.value(), x3.value(), x4.value());
    return x2.cast::<u32>() >> 6 & Secret::new(3u32) | x3.cast::<u32>() << 2 | (x4.cast::<u32>() & Secret::new(1u32)) << 10;
}

lemma dec11_bits3(x4: u8, x5: u8)
    ensures (x4 as u32 >> 1u32 & 127u32 | (x5 as u32 & 15u32) << 7u32) == (x4 as u32 >> 1u32 & 1 | (x4 as u32 >> 2u32 & 1) << 1 | (x4 as u32 >> 3u32 & 1) << 2 | (x4 as u32 >> 4u32 & 1) << 3 | (x4 as u32 >> 5u32 & 1) << 4 | (x4 as u32 >> 6u32 & 1) << 5 | (x4 as u32 >> 7u32 & 1) << 6 | (x5 as u32 >> 0u32 & 1) << 7 | (x5 as u32 >> 1u32 & 1) << 8 | (x5 as u32 >> 2u32 & 1) << 9 | (x5 as u32 >> 3u32 & 1) << 10)
{}

@constant_time
fn dec11_coeff3(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 352 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 11, 8 * g as int + 3) && r.value() < 2048
{
    let x4 = b[bo + 11 * g + 4];
    let x5 = b[bo + 11 * g + 5];
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 0, (bo + 11 * g + 4) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 1, (bo + 11 * g + 4) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 2, (bo + 11 * g + 4) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 3, (bo + 11 * g + 4) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 4, (bo + 11 * g + 4) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 5, (bo + 11 * g + 4) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 6, (bo + 11 * g + 4) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 7, (bo + 11 * g + 5) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 8, (bo + 11 * g + 5) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 9, (bo + 11 * g + 5) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 3) + 10, (bo + 11 * g + 5) as int, 3);
    dec11_bits3(x4.value(), x5.value());
    return x4.cast::<u32>() >> 1 & Secret::new(127u32) | (x5.cast::<u32>() & Secret::new(15u32)) << 7;
}

lemma dec11_bits4(x5: u8, x6: u8)
    ensures (x5 as u32 >> 4u32 & 15u32 | (x6 as u32 & 127u32) << 4u32) == (x5 as u32 >> 4u32 & 1 | (x5 as u32 >> 5u32 & 1) << 1 | (x5 as u32 >> 6u32 & 1) << 2 | (x5 as u32 >> 7u32 & 1) << 3 | (x6 as u32 >> 0u32 & 1) << 4 | (x6 as u32 >> 1u32 & 1) << 5 | (x6 as u32 >> 2u32 & 1) << 6 | (x6 as u32 >> 3u32 & 1) << 7 | (x6 as u32 >> 4u32 & 1) << 8 | (x6 as u32 >> 5u32 & 1) << 9 | (x6 as u32 >> 6u32 & 1) << 10)
{}

@constant_time
fn dec11_coeff4(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 352 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 11, 8 * g as int + 4) && r.value() < 2048
{
    let x5 = b[bo + 11 * g + 5];
    let x6 = b[bo + 11 * g + 6];
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 0, (bo + 11 * g + 5) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 1, (bo + 11 * g + 5) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 2, (bo + 11 * g + 5) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 3, (bo + 11 * g + 5) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 4, (bo + 11 * g + 6) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 5, (bo + 11 * g + 6) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 6, (bo + 11 * g + 6) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 7, (bo + 11 * g + 6) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 8, (bo + 11 * g + 6) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 9, (bo + 11 * g + 6) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 4) + 10, (bo + 11 * g + 6) as int, 6);
    dec11_bits4(x5.value(), x6.value());
    return x5.cast::<u32>() >> 4 & Secret::new(15u32) | (x6.cast::<u32>() & Secret::new(127u32)) << 4;
}

lemma dec11_bits5(x6: u8, x7: u8, x8: u8)
    ensures (x6 as u32 >> 7u32 & 1u32 | x7 as u32 << 1u32 | (x8 as u32 & 3u32) << 9u32) == (x6 as u32 >> 7u32 & 1 | (x7 as u32 >> 0u32 & 1) << 1 | (x7 as u32 >> 1u32 & 1) << 2 | (x7 as u32 >> 2u32 & 1) << 3 | (x7 as u32 >> 3u32 & 1) << 4 | (x7 as u32 >> 4u32 & 1) << 5 | (x7 as u32 >> 5u32 & 1) << 6 | (x7 as u32 >> 6u32 & 1) << 7 | (x7 as u32 >> 7u32 & 1) << 8 | (x8 as u32 >> 0u32 & 1) << 9 | (x8 as u32 >> 1u32 & 1) << 10)
{}

@constant_time
fn dec11_coeff5(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 352 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 11, 8 * g as int + 5) && r.value() < 2048
{
    let x6 = b[bo + 11 * g + 6];
    let x7 = b[bo + 11 * g + 7];
    let x8 = b[bo + 11 * g + 8];
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 0, (bo + 11 * g + 6) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 1, (bo + 11 * g + 7) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 2, (bo + 11 * g + 7) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 3, (bo + 11 * g + 7) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 4, (bo + 11 * g + 7) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 5, (bo + 11 * g + 7) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 6, (bo + 11 * g + 7) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 7, (bo + 11 * g + 7) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 8, (bo + 11 * g + 7) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 9, (bo + 11 * g + 8) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 5) + 10, (bo + 11 * g + 8) as int, 1);
    dec11_bits5(x6.value(), x7.value(), x8.value());
    return x6.cast::<u32>() >> 7 & Secret::new(1u32) | x7.cast::<u32>() << 1 | (x8.cast::<u32>() & Secret::new(3u32)) << 9;
}

lemma dec11_bits6(x8: u8, x9: u8)
    ensures (x8 as u32 >> 2u32 & 63u32 | (x9 as u32 & 31u32) << 6u32) == (x8 as u32 >> 2u32 & 1 | (x8 as u32 >> 3u32 & 1) << 1 | (x8 as u32 >> 4u32 & 1) << 2 | (x8 as u32 >> 5u32 & 1) << 3 | (x8 as u32 >> 6u32 & 1) << 4 | (x8 as u32 >> 7u32 & 1) << 5 | (x9 as u32 >> 0u32 & 1) << 6 | (x9 as u32 >> 1u32 & 1) << 7 | (x9 as u32 >> 2u32 & 1) << 8 | (x9 as u32 >> 3u32 & 1) << 9 | (x9 as u32 >> 4u32 & 1) << 10)
{}

@constant_time
fn dec11_coeff6(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 352 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 11, 8 * g as int + 6) && r.value() < 2048
{
    let x8 = b[bo + 11 * g + 8];
    let x9 = b[bo + 11 * g + 9];
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 0, (bo + 11 * g + 8) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 1, (bo + 11 * g + 8) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 2, (bo + 11 * g + 8) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 3, (bo + 11 * g + 8) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 4, (bo + 11 * g + 8) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 5, (bo + 11 * g + 8) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 6, (bo + 11 * g + 9) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 7, (bo + 11 * g + 9) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 8, (bo + 11 * g + 9) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 9, (bo + 11 * g + 9) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 6) + 10, (bo + 11 * g + 9) as int, 4);
    dec11_bits6(x8.value(), x9.value());
    return x8.cast::<u32>() >> 2 & Secret::new(63u32) | (x9.cast::<u32>() & Secret::new(31u32)) << 6;
}

lemma dec11_bits7(x9: u8, x10: u8)
    ensures (x9 as u32 >> 5u32 & 7u32 | x10 as u32 << 3u32) == (x9 as u32 >> 5u32 & 1 | (x9 as u32 >> 6u32 & 1) << 1 | (x9 as u32 >> 7u32 & 1) << 2 | (x10 as u32 >> 0u32 & 1) << 3 | (x10 as u32 >> 1u32 & 1) << 4 | (x10 as u32 >> 2u32 & 1) << 5 | (x10 as u32 >> 3u32 & 1) << 6 | (x10 as u32 >> 4u32 & 1) << 7 | (x10 as u32 >> 5u32 & 1) << 8 | (x10 as u32 >> 6u32 & 1) << 9 | (x10 as u32 >> 7u32 & 1) << 10)
{}

@constant_time
fn dec11_coeff7(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 32 && bo as int + 352 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 11, 8 * g as int + 7) && r.value() < 2048
{
    let x9 = b[bo + 11 * g + 9];
    let x10 = b[bo + 11 * g + 10];
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 0, (bo + 11 * g + 9) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 1, (bo + 11 * g + 9) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 2, (bo + 11 * g + 9) as int, 7);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 3, (bo + 11 * g + 10) as int, 0);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 4, (bo + 11 * g + 10) as int, 1);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 5, (bo + 11 * g + 10) as int, 2);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 6, (bo + 11 * g + 10) as int, 3);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 7, (bo + 11 * g + 10) as int, 4);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 8, (bo + 11 * g + 10) as int, 5);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 9, (bo + 11 * g + 10) as int, 6);
    bbit_at(b.view(), bo as int, 11 * (8 * g as int + 7) + 10, (bo + 11 * g + 10) as int, 7);
    dec11_bits7(x9.value(), x10.value());
    return x9.cast::<u32>() >> 5 & Secret::new(7u32) | x10.cast::<u32>() << 3;
}

@constant_time
fn dec11_part0(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 32 && fo as int + 256 <= f.len() as int && bo as int + 352 <= b.len() as int && reduced(f.view())
    requires below_from(f.view(), fo as int, fo as int + 8 * g as int + 0, 2048)
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures below_from(f.view(), fo as int, fo as int + 8 * g as int + 4, 2048)
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 11, 8 * g as int + 0) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        11,
        8 * g as int + 4,
    )
{
    ghost let h0 = f.view();
    let r0 = dec11_coeff0(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 0) as int, r0);
    below_push(f.view(), fo as int, (fo + 8 * g + 0) as int, 2048, r0);
    f[fo + 8 * g + 0] = r0;
    decoded_next(h0, fo as int, b.view(), bo as int, 11, 8 * g as int + 0, r0, f.view());
    ghost let h1 = f.view();
    let r1 = dec11_coeff1(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 1) as int, r1);
    below_push(f.view(), fo as int, (fo + 8 * g + 1) as int, 2048, r1);
    f[fo + 8 * g + 1] = r1;
    decoded_next(h1, fo as int, b.view(), bo as int, 11, 8 * g as int + 1, r1, f.view());
    ghost let h2 = f.view();
    let r2 = dec11_coeff2(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 2) as int, r2);
    below_push(f.view(), fo as int, (fo + 8 * g + 2) as int, 2048, r2);
    f[fo + 8 * g + 2] = r2;
    decoded_next(h2, fo as int, b.view(), bo as int, 11, 8 * g as int + 2, r2, f.view());
    ghost let h3 = f.view();
    let r3 = dec11_coeff3(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 3) as int, r3);
    below_push(f.view(), fo as int, (fo + 8 * g + 3) as int, 2048, r3);
    f[fo + 8 * g + 3] = r3;
    decoded_next(h3, fo as int, b.view(), bo as int, 11, 8 * g as int + 3, r3, f.view());
}

@constant_time
fn dec11_part4(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 32 && fo as int + 256 <= f.len() as int && bo as int + 352 <= b.len() as int && reduced(f.view())
    requires below_from(f.view(), fo as int, fo as int + 8 * g as int + 4, 2048)
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures below_from(f.view(), fo as int, fo as int + 8 * g as int + 8, 2048)
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 11, 8 * g as int + 4) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        11,
        8 * g as int + 8,
    )
{
    ghost let h4 = f.view();
    let r4 = dec11_coeff4(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 4) as int, r4);
    below_push(f.view(), fo as int, (fo + 8 * g + 4) as int, 2048, r4);
    f[fo + 8 * g + 4] = r4;
    decoded_next(h4, fo as int, b.view(), bo as int, 11, 8 * g as int + 4, r4, f.view());
    ghost let h5 = f.view();
    let r5 = dec11_coeff5(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 5) as int, r5);
    below_push(f.view(), fo as int, (fo + 8 * g + 5) as int, 2048, r5);
    f[fo + 8 * g + 5] = r5;
    decoded_next(h5, fo as int, b.view(), bo as int, 11, 8 * g as int + 5, r5, f.view());
    ghost let h6 = f.view();
    let r6 = dec11_coeff6(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 6) as int, r6);
    below_push(f.view(), fo as int, (fo + 8 * g + 6) as int, 2048, r6);
    f[fo + 8 * g + 6] = r6;
    decoded_next(h6, fo as int, b.view(), bo as int, 11, 8 * g as int + 6, r6, f.view());
    ghost let h7 = f.view();
    let r7 = dec11_coeff7(b, bo, g);
    reduced_update(f.view(), (fo + 8 * g + 7) as int, r7);
    below_push(f.view(), fo as int, (fo + 8 * g + 7) as int, 2048, r7);
    f[fo + 8 * g + 7] = r7;
    decoded_next(h7, fo as int, b.view(), bo as int, 11, 8 * g as int + 7, r7, f.view());
}

@constant_time
fn decode11(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize)
    requires fo as int + 256 <= f.len() as int && bo as int + 352 <= b.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == decoded(
        old(f.view()),
        fo as int,
        b.view(),
        bo as int,
        11,
        0,
    )
    ensures below_from(f.view(), fo as int, fo as int + 256, 2048)
{
    for g in 0usize..32
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), fo as int, fo as int + 8 * g as int, 2048)
        invariant decoded(f.view(), fo as int, b.view(), bo as int, 11, 8 * g as int) == decoded(
            old(f.view()),
            fo as int,
            b.view(),
            bo as int,
            11,
            0,
        )
    {
        dec11_part0(f, fo, b, bo, g);
        dec11_part4(f, fo, b, bo, g);
    }
    assert decoded(f.view(), fo as int, b.view(), bo as int, 11, 256) == f.view() by {};
}

lemma dec12_bits0(x0: u8, x1: u8)
    ensures (x0 as u32 | (x1 as u32 & 15u32) << 8u32) == (x0 as u32 >> 0u32 & 1 | (x0 as u32 >> 1u32 & 1) << 1 | (x0 as u32 >> 2u32 & 1) << 2 | (x0 as u32 >> 3u32 & 1) << 3 | (x0 as u32 >> 4u32 & 1) << 4 | (x0 as u32 >> 5u32 & 1) << 5 | (x0 as u32 >> 6u32 & 1) << 6 | (x0 as u32 >> 7u32 & 1) << 7 | (x1 as u32 >> 0u32 & 1) << 8 | (x1 as u32 >> 1u32 & 1) << 9 | (x1 as u32 >> 2u32 & 1) << 10 | (x1 as u32 >> 3u32 & 1) << 11)
{}

@constant_time
fn dec12_coeff0(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 128 && bo as int + 384 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 12, 2 * g as int + 0) && r.value() < 3329
{
    let x0 = b[bo + 3 * g + 0];
    let x1 = b[bo + 3 * g + 1];
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 0, (bo + 3 * g + 0) as int, 0);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 1, (bo + 3 * g + 0) as int, 1);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 2, (bo + 3 * g + 0) as int, 2);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 3, (bo + 3 * g + 0) as int, 3);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 4, (bo + 3 * g + 0) as int, 4);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 5, (bo + 3 * g + 0) as int, 5);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 6, (bo + 3 * g + 0) as int, 6);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 7, (bo + 3 * g + 0) as int, 7);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 8, (bo + 3 * g + 1) as int, 0);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 9, (bo + 3 * g + 1) as int, 1);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 10, (bo + 3 * g + 1) as int, 2);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 0) + 11, (bo + 3 * g + 1) as int, 3);
    dec12_bits0(x0.value(), x1.value());
    return mod_q12(x0.cast::<u32>() | (x1.cast::<u32>() & Secret::new(15u32)) << 8);
}

lemma dec12_bits1(x1: u8, x2: u8)
    ensures (x1 as u32 >> 4u32 & 15u32 | x2 as u32 << 4u32) == (x1 as u32 >> 4u32 & 1 | (x1 as u32 >> 5u32 & 1) << 1 | (x1 as u32 >> 6u32 & 1) << 2 | (x1 as u32 >> 7u32 & 1) << 3 | (x2 as u32 >> 0u32 & 1) << 4 | (x2 as u32 >> 1u32 & 1) << 5 | (x2 as u32 >> 2u32 & 1) << 6 | (x2 as u32 >> 3u32 & 1) << 7 | (x2 as u32 >> 4u32 & 1) << 8 | (x2 as u32 >> 5u32 & 1) << 9 | (x2 as u32 >> 6u32 & 1) << 10 | (x2 as u32 >> 7u32 & 1) << 11)
{}

@constant_time
fn dec12_coeff1(b: []Secret<u8>, bo: usize, g: usize) Secret<u32>
    requires g < 128 && bo as int + 384 <= b.len() as int
    ensures |r| r.value() == dec_coeff(b.view(), bo as int, 12, 2 * g as int + 1) && r.value() < 3329
{
    let x1 = b[bo + 3 * g + 1];
    let x2 = b[bo + 3 * g + 2];
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 0, (bo + 3 * g + 1) as int, 4);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 1, (bo + 3 * g + 1) as int, 5);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 2, (bo + 3 * g + 1) as int, 6);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 3, (bo + 3 * g + 1) as int, 7);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 4, (bo + 3 * g + 2) as int, 0);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 5, (bo + 3 * g + 2) as int, 1);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 6, (bo + 3 * g + 2) as int, 2);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 7, (bo + 3 * g + 2) as int, 3);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 8, (bo + 3 * g + 2) as int, 4);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 9, (bo + 3 * g + 2) as int, 5);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 10, (bo + 3 * g + 2) as int, 6);
    bbit_at(b.view(), bo as int, 12 * (2 * g as int + 1) + 11, (bo + 3 * g + 2) as int, 7);
    dec12_bits1(x1.value(), x2.value());
    return mod_q12(x1.cast::<u32>() >> 4 & Secret::new(15u32) | x2.cast::<u32>() << 4);
}

@constant_time
fn dec12_part0(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, g: usize)
    requires g < 128 && fo as int + 256 <= f.len() as int && bo as int + 384 <= b.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures decoded(old(f.view()), fo as int, b.view(), bo as int, 12, 2 * g as int + 0) == decoded(
        f.view(),
        fo as int,
        b.view(),
        bo as int,
        12,
        2 * g as int + 2,
    )
{
    ghost let h0 = f.view();
    let r0 = dec12_coeff0(b, bo, g);
    reduced_update(f.view(), (fo + 2 * g + 0) as int, r0);
    f[fo + 2 * g + 0] = r0;
    decoded_next(h0, fo as int, b.view(), bo as int, 12, 2 * g as int + 0, r0, f.view());
    ghost let h1 = f.view();
    let r1 = dec12_coeff1(b, bo, g);
    reduced_update(f.view(), (fo + 2 * g + 1) as int, r1);
    f[fo + 2 * g + 1] = r1;
    decoded_next(h1, fo as int, b.view(), bo as int, 12, 2 * g as int + 1, r1, f.view());
}

@constant_time
pub(module) fn decode12(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize)
    requires fo as int + 256 <= f.len() as int && bo as int + 384 <= b.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == decoded(
        old(f.view()),
        fo as int,
        b.view(),
        bo as int,
        12,
        0,
    )
{
    for g in 0usize..128
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant decoded(f.view(), fo as int, b.view(), bo as int, 12, 2 * g as int) == decoded(
            old(f.view()),
            fo as int,
            b.view(),
            bo as int,
            12,
            0,
        )
    {
        dec12_part0(f, fo, b, bo, g);
    }
    assert decoded(f.view(), fo as int, b.view(), bo as int, 12, 256) == f.view() by {};
}

spec fn two_pow(d: int) int {
    return if d == 1 {
        2
    } else if d == 4 {
        16
    } else if d == 5 {
        32
    } else if d == 10 {
        1024
    } else if d == 11 {
        2048
    } else {
        1
    };
}

/// Compute FIPS 203 `Compress_d(x)` = `round(2^d * x / q) mod 2^d` (Equation 4.7).
pub spec fn compress(d: int, x: u32) int {
    return (x as int * 2 * two_pow(d) + 3329) / 6658 % two_pow(d);
}

/// Compute FIPS 203 `Decompress_d(y)` = `round(q * y / 2^d)` (Equation 4.8).
pub spec fn decompress(d: int, y: u32) int {
    return (6658 * y as int + two_pow(d)) / (2 * two_pow(d));
}

pub(module) spec fn compressed(f: Seq<Secret<u32>>, o: int, d: int, dec: bool, c: int) Seq<Secret<u32>>
    decreases 256 - c
{
    return if c >= 256 || c < 0 || o < 0 || o + 256 > f.len() {
        f
    } else if dec {
        compressed(f.update(o + c, Secret::new(decompress(d, f[o + c].value()) as u32)), o, d, dec, c + 1)
    } else {
        compressed(f.update(o + c, Secret::new(compress(d, f[o + c].value()) as u32)), o, d, dec, c + 1)
    };
}

lemma compressed_next(f: Seq<Secret<u32>>, o: int, d: int, dec: bool, c: int, x: Secret<u32>, h: Seq<Secret<u32>>)
    requires 0 <= c && c < 256 && 0 <= o && o + 256 <= f.len()
    requires dec ==> x.value() == decompress(d, f[o + c].value()) as u32
    requires !dec ==> x.value() == compress(d, f[o + c].value()) as u32
    requires h == f.update(o + c, x)
    ensures compressed(f, o, d, dec, c) == compressed(h, o, d, dec, c + 1)
{}

lemma div_2q(y: int, t: int)
    requires 0 <= y && y < 0x1000000
    requires t * 0x4000000000 <= y * 41285358 && y * 41285358 < (t + 1) * 0x4000000000
    ensures t == y / 6658
{
    arith::mod_unique(y, t, y - 6658 * t, 6658);
}

@constant_time
fn compress1(x: Secret<u32>) Secret<u32>
    requires x.value() < 3329
    ensures |r| r.value() as int == compress(1, x.value()) && r.value() == compress(1, x.value()) as u32 && r.value() < 2
{
    let y = (x.cast::<u64>() << 2) + Secret::new(3329u64);
    assert y.value() as int == x.value() as int * 4 + 3329 by {};
    let t = y * Secret::new(41285358u64) >> 38;
    div_2q(y.value() as int, t.value() as int);
    mask1(t.value());
    return (t & Secret::new(1u64)).cast::<u32>();
}

lemma mask1(t: u64)
    ensures (t & 1u64) == t % 2u64
{}

@constant_time
fn decompress1(y: Secret<u32>) Secret<u32>
    requires y.value() < 2
    ensures |r| r.value() as int == decompress(1, y.value()) && r.value() == decompress(1, y.value()) as u32 && r.value() < 3329
{
    return (y.cast::<u64>() * Secret::new(3329u64) + Secret::new(1u64) >> 1).cast::<u32>();
}

@constant_time
fn compress_poly1(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(old(f.view()), o as int, 1, false, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant compressed(f.view(), o as int, 1, false, c as int) == compressed(old(f.view()), o as int, 1, false, 0)
    {
        ghost let f0 = f.view();
        let x = compress1(f[o + c]);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 1, false, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 1, false, 256) == f.view() by {};
}

@constant_time
pub(module) fn decompress_poly1(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    requires below_from(f.view(), o as int, o as int + 256, 2)
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(old(f.view()), o as int, 1, true, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), o as int + c as int, o as int + 256, 2)
        invariant compressed(f.view(), o as int, 1, true, c as int) == compressed(old(f.view()), o as int, 1, true, 0)
    {
        ghost let f0 = f.view();
        let x = decompress1(f[o + c]);
        below_update(f.view(), o as int + c as int, o as int + 256, 2, x);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 1, true, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 1, true, 256) == f.view() by {};
}

@constant_time
fn compress4(x: Secret<u32>) Secret<u32>
    requires x.value() < 3329
    ensures |r| r.value() as int == compress(4, x.value()) && r.value() == compress(4, x.value()) as u32 && r.value() < 16
{
    let y = (x.cast::<u64>() << 5) + Secret::new(3329u64);
    assert y.value() as int == x.value() as int * 32 + 3329 by {};
    let t = y * Secret::new(41285358u64) >> 38;
    div_2q(y.value() as int, t.value() as int);
    mask4(t.value());
    return (t & Secret::new(15u64)).cast::<u32>();
}

lemma mask4(t: u64)
    ensures (t & 15u64) == t % 16u64
{}

@constant_time
fn decompress4(y: Secret<u32>) Secret<u32>
    requires y.value() < 16
    ensures |r| r.value() as int == decompress(4, y.value()) && r.value() == decompress(4, y.value()) as u32 && r.value() < 3329
{
    return (y.cast::<u64>() * Secret::new(3329u64) + Secret::new(8u64) >> 4).cast::<u32>();
}

@constant_time
fn compress_poly4(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(old(f.view()), o as int, 4, false, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant compressed(f.view(), o as int, 4, false, c as int) == compressed(old(f.view()), o as int, 4, false, 0)
    {
        ghost let f0 = f.view();
        let x = compress4(f[o + c]);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 4, false, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 4, false, 256) == f.view() by {};
}

@constant_time
fn decompress_poly4(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    requires below_from(f.view(), o as int, o as int + 256, 16)
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(old(f.view()), o as int, 4, true, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), o as int + c as int, o as int + 256, 16)
        invariant compressed(f.view(), o as int, 4, true, c as int) == compressed(old(f.view()), o as int, 4, true, 0)
    {
        ghost let f0 = f.view();
        let x = decompress4(f[o + c]);
        below_update(f.view(), o as int + c as int, o as int + 256, 16, x);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 4, true, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 4, true, 256) == f.view() by {};
}

@constant_time
fn compress5(x: Secret<u32>) Secret<u32>
    requires x.value() < 3329
    ensures |r| r.value() as int == compress(5, x.value()) && r.value() == compress(5, x.value()) as u32 && r.value() < 32
{
    let y = (x.cast::<u64>() << 6) + Secret::new(3329u64);
    assert y.value() as int == x.value() as int * 64 + 3329 by {};
    let t = y * Secret::new(41285358u64) >> 38;
    div_2q(y.value() as int, t.value() as int);
    mask5(t.value());
    return (t & Secret::new(31u64)).cast::<u32>();
}

lemma mask5(t: u64)
    ensures (t & 31u64) == t % 32u64
{}

@constant_time
fn decompress5(y: Secret<u32>) Secret<u32>
    requires y.value() < 32
    ensures |r| r.value() as int == decompress(5, y.value()) && r.value() == decompress(5, y.value()) as u32 && r.value() < 3329
{
    return (y.cast::<u64>() * Secret::new(3329u64) + Secret::new(16u64) >> 5).cast::<u32>();
}

@constant_time
fn compress_poly5(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(old(f.view()), o as int, 5, false, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant compressed(f.view(), o as int, 5, false, c as int) == compressed(old(f.view()), o as int, 5, false, 0)
    {
        ghost let f0 = f.view();
        let x = compress5(f[o + c]);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 5, false, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 5, false, 256) == f.view() by {};
}

@constant_time
fn decompress_poly5(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    requires below_from(f.view(), o as int, o as int + 256, 32)
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(old(f.view()), o as int, 5, true, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), o as int + c as int, o as int + 256, 32)
        invariant compressed(f.view(), o as int, 5, true, c as int) == compressed(old(f.view()), o as int, 5, true, 0)
    {
        ghost let f0 = f.view();
        let x = decompress5(f[o + c]);
        below_update(f.view(), o as int + c as int, o as int + 256, 32, x);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 5, true, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 5, true, 256) == f.view() by {};
}

@constant_time
fn compress10(x: Secret<u32>) Secret<u32>
    requires x.value() < 3329
    ensures |r| r.value() as int == compress(10, x.value()) && r.value() == compress(10, x.value()) as u32 && r.value() < 1024
{
    let y = (x.cast::<u64>() << 11) + Secret::new(3329u64);
    assert y.value() as int == x.value() as int * 2048 + 3329 by {};
    let t = y * Secret::new(41285358u64) >> 38;
    div_2q(y.value() as int, t.value() as int);
    mask10(t.value());
    return (t & Secret::new(1023u64)).cast::<u32>();
}

lemma mask10(t: u64)
    ensures (t & 1023u64) == t % 1024u64
{}

@constant_time
fn decompress10(y: Secret<u32>) Secret<u32>
    requires y.value() < 1024
    ensures |r| r.value() as int == decompress(10, y.value()) && r.value() == decompress(10, y.value()) as u32 && r.value() < 3329
{
    return (y.cast::<u64>() * Secret::new(3329u64) + Secret::new(512u64) >> 10).cast::<u32>();
}

@constant_time
fn compress_poly10(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(
        old(f.view()),
        o as int,
        10,
        false,
        0,
    )
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant compressed(f.view(), o as int, 10, false, c as int) == compressed(
            old(f.view()),
            o as int,
            10,
            false,
            0,
        )
    {
        ghost let f0 = f.view();
        let x = compress10(f[o + c]);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 10, false, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 10, false, 256) == f.view() by {};
}

@constant_time
fn decompress_poly10(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    requires below_from(f.view(), o as int, o as int + 256, 1024)
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(old(f.view()), o as int, 10, true, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), o as int + c as int, o as int + 256, 1024)
        invariant compressed(f.view(), o as int, 10, true, c as int) == compressed(old(f.view()), o as int, 10, true, 0)
    {
        ghost let f0 = f.view();
        let x = decompress10(f[o + c]);
        below_update(f.view(), o as int + c as int, o as int + 256, 1024, x);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 10, true, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 10, true, 256) == f.view() by {};
}

@constant_time
fn compress11(x: Secret<u32>) Secret<u32>
    requires x.value() < 3329
    ensures |r| r.value() as int == compress(11, x.value()) && r.value() == compress(11, x.value()) as u32 && r.value() < 2048
{
    let y = (x.cast::<u64>() << 12) + Secret::new(3329u64);
    assert y.value() as int == x.value() as int * 4096 + 3329 by {};
    let t = y * Secret::new(41285358u64) >> 38;
    div_2q(y.value() as int, t.value() as int);
    mask11(t.value());
    return (t & Secret::new(2047u64)).cast::<u32>();
}

lemma mask11(t: u64)
    ensures (t & 2047u64) == t % 2048u64
{}

@constant_time
fn decompress11(y: Secret<u32>) Secret<u32>
    requires y.value() < 2048
    ensures |r| r.value() as int == decompress(11, y.value()) && r.value() == decompress(11, y.value()) as u32 && r.value() < 3329
{
    return (y.cast::<u64>() * Secret::new(3329u64) + Secret::new(1024u64) >> 11).cast::<u32>();
}

@constant_time
fn compress_poly11(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(
        old(f.view()),
        o as int,
        11,
        false,
        0,
    )
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant compressed(f.view(), o as int, 11, false, c as int) == compressed(
            old(f.view()),
            o as int,
            11,
            false,
            0,
        )
    {
        ghost let f0 = f.view();
        let x = compress11(f[o + c]);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 11, false, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 11, false, 256) == f.view() by {};
}

@constant_time
fn decompress_poly11(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    requires below_from(f.view(), o as int, o as int + 256, 2048)
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(old(f.view()), o as int, 11, true, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant below_from(f.view(), o as int + c as int, o as int + 256, 2048)
        invariant compressed(f.view(), o as int, 11, true, c as int) == compressed(old(f.view()), o as int, 11, true, 0)
    {
        ghost let f0 = f.view();
        let x = decompress11(f[o + c]);
        below_update(f.view(), o as int + c as int, o as int + 256, 2048, x);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        compressed_next(f0, o as int, 11, true, c as int, x, f.view());
    }
    assert compressed(f.view(), o as int, 11, true, 256) == f.view() by {};
}

spec fn fbit(f: Seq<Secret<u32>>, fo: int, d: int, n: int) u32 {
    return if d < 1 || d > 12 || n < 0 || fo < 0 || fo + n / d >= f.len() {
        0
    } else {
        f[fo + n / d].value() >> (n % d) as u32 & 1
    };
}

/// Return byte `m` of FIPS 203 `ByteEncode_d` for the polynomial at `f[fo..]`.
pub spec fn enc_byte(f: Seq<Secret<u32>>, fo: int, d: int, m: int) u32 {
    return fbit(f, fo, d, 8 * m) | fbit(f, fo, d, 8 * m + 1) << 1 | fbit(f, fo, d, 8 * m + 2) << 2 | fbit(
        f,
        fo,
        d,
        8 * m + 3,
    ) << 3 | fbit(f, fo, d, 8 * m + 4) << 4 | fbit(f, fo, d, 8 * m + 5) << 5 | fbit(f, fo, d, 8 * m + 6) << 6 | fbit(
        f,
        fo,
        d,
        8 * m + 7,
    ) << 7;
}

pub(module) spec fn encoded(out: Seq<Secret<u8>>, oo: int, f: Seq<Secret<u32>>, fo: int, d: int, m: int) Seq<Secret<u8>>
    decreases 32 * d - m
{
    return if m >= 32 * d || m < 0 || oo < 0 || oo + 32 * d > out.len() {
        out
    } else {
        encoded(out.update(oo + m, Secret::new(enc_byte(f, fo, d, m) as u8)), oo, f, fo, d, m + 1)
    };
}

lemma encoded_next(
    out: Seq<Secret<u8>>,
    oo: int,
    f: Seq<Secret<u32>>,
    fo: int,
    d: int,
    m: int,
    x: Secret<u8>,
    h: Seq<Secret<u8>>,
)
    requires 0 <= m && m < 32 * d && 0 <= oo && oo + 32 * d <= out.len()
    requires x.value() == enc_byte(f, fo, d, m) as u8 && h == out.update(oo + m, x)
    ensures encoded(out, oo, f, fo, d, m) == encoded(h, oo, f, fo, d, m + 1)
{}

lemma fbit_at(f: Seq<Secret<u32>>, fo: int, d: int, n: int, p: int, j: int)
    requires 1 <= d && d <= 12 && 0 <= j && j < d && 0 <= fo && fo <= p && p < f.len() && n == (p - fo) * d + j
    ensures fbit(f, fo, d, n) == (f[p].value() >> j as u32 & 1)
{
    arith::mod_unique(n, p - fo, j, d);
    fbit_eq(f, fo, d, n, p, j);
}

lemma fbit_eq(f: Seq<Secret<u32>>, fo: int, d: int, n: int, p: int, j: int)
    requires 1 <= d && d <= 12 && 0 <= j && j < d && 0 <= fo && fo <= p && p < f.len() && n / d == p - fo && n % d == j && n >= 0
    ensures fbit(f, fo, d, n) == (f[p].value() >> j as u32 & 1)
{
    assert fo + n / d == p by {};
}

lemma enc1_bits0(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32, c6: u32, c7: u32)
    ensures (c0 & 1u32 | (c1 & 1u32) << 1u32 | (c2 & 1u32) << 2u32 | (c3 & 1u32) << 3u32 | (c4 & 1u32) << 4u32 | (c5 & 1u32) << 5u32 | (c6 & 1u32) << 6u32 | (c7 & 1u32) << 7u32) == (c0 >> 0u32 & 1 | (c1 >> 0u32 & 1) << 1 | (c2 >> 0u32 & 1) << 2 | (c3 >> 0u32 & 1) << 3 | (c4 >> 0u32 & 1) << 4 | (c5 >> 0u32 & 1) << 5 | (c6 >> 0u32 & 1) << 6 | (c7 >> 0u32 & 1) << 7)
{}

@constant_time
fn enc1_byte0(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 1, 1 * g as int + 0) as u8
{
    let c0 = f[fo + 8 * g + 0];
    let c1 = f[fo + 8 * g + 1];
    let c2 = f[fo + 8 * g + 2];
    let c3 = f[fo + 8 * g + 3];
    let c4 = f[fo + 8 * g + 4];
    let c5 = f[fo + 8 * g + 5];
    let c6 = f[fo + 8 * g + 6];
    let c7 = f[fo + 8 * g + 7];
    fbit_at(f.view(), fo as int, 1, 8 * (1 * g as int + 0) + 0, (fo + 8 * g + 0) as int, 0);
    fbit_at(f.view(), fo as int, 1, 8 * (1 * g as int + 0) + 1, (fo + 8 * g + 1) as int, 0);
    fbit_at(f.view(), fo as int, 1, 8 * (1 * g as int + 0) + 2, (fo + 8 * g + 2) as int, 0);
    fbit_at(f.view(), fo as int, 1, 8 * (1 * g as int + 0) + 3, (fo + 8 * g + 3) as int, 0);
    fbit_at(f.view(), fo as int, 1, 8 * (1 * g as int + 0) + 4, (fo + 8 * g + 4) as int, 0);
    fbit_at(f.view(), fo as int, 1, 8 * (1 * g as int + 0) + 5, (fo + 8 * g + 5) as int, 0);
    fbit_at(f.view(), fo as int, 1, 8 * (1 * g as int + 0) + 6, (fo + 8 * g + 6) as int, 0);
    fbit_at(f.view(), fo as int, 1, 8 * (1 * g as int + 0) + 7, (fo + 8 * g + 7) as int, 0);
    enc1_bits0(c0.value(), c1.value(), c2.value(), c3.value(), c4.value(), c5.value(), c6.value(), c7.value());
    return (c0 & Secret::new(1u32) | (c1 & Secret::new(1u32)) << 1 | (c2 & Secret::new(1u32)) << 2 | (c3 & Secret::new(
        1u32,
    )) << 3 | (c4 & Secret::new(1u32)) << 4 | (c5 & Secret::new(1u32)) << 5 | (c6 & Secret::new(1u32)) << 6 | (c7 & Secret::new(
        1u32,
    )) << 7).cast::<u8>();
}

@constant_time
fn enc1_part0(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 32 && oo as int + 32 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 1, 1 * g as int + 0) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        1,
        1 * g as int + 1,
    )
{
    ghost let o0 = out.view();
    let r0 = enc1_byte0(f, fo, g);
    out[oo + 1 * g + 0] = r0;
    encoded_next(o0, oo as int, f.view(), fo as int, 1, 1 * g as int + 0, r0, out.view());
}

@constant_time
fn encode1(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize)
    requires oo as int + 32 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len()) && out.view() == encoded(old(out.view()), oo as int, f.view(), fo as int, 1, 0)
{
    for g in 0usize..32
        invariant out.len() == old(out.len()) && encoded(out.view(), oo as int, f.view(), fo as int, 1, 1 * g as int) == encoded(
            old(out.view()),
            oo as int,
            f.view(),
            fo as int,
            1,
            0,
        )
    {
        enc1_part0(out, oo, f, fo, g);
    }
    assert encoded(out.view(), oo as int, f.view(), fo as int, 1, 32) == out.view() by {};
}

lemma enc4_bits0(c0: u32, c1: u32)
    ensures (c0 & 15u32 | (c1 & 15u32) << 4u32) == (c0 >> 0u32 & 1 | (c0 >> 1u32 & 1) << 1 | (c0 >> 2u32 & 1) << 2 | (c0 >> 3u32 & 1) << 3 | (c1 >> 0u32 & 1) << 4 | (c1 >> 1u32 & 1) << 5 | (c1 >> 2u32 & 1) << 6 | (c1 >> 3u32 & 1) << 7)
{}

@constant_time
fn enc4_byte0(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 128 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 4, 1 * g as int + 0) as u8
{
    let c0 = f[fo + 2 * g + 0];
    let c1 = f[fo + 2 * g + 1];
    fbit_at(f.view(), fo as int, 4, 8 * (1 * g as int + 0) + 0, (fo + 2 * g + 0) as int, 0);
    fbit_at(f.view(), fo as int, 4, 8 * (1 * g as int + 0) + 1, (fo + 2 * g + 0) as int, 1);
    fbit_at(f.view(), fo as int, 4, 8 * (1 * g as int + 0) + 2, (fo + 2 * g + 0) as int, 2);
    fbit_at(f.view(), fo as int, 4, 8 * (1 * g as int + 0) + 3, (fo + 2 * g + 0) as int, 3);
    fbit_at(f.view(), fo as int, 4, 8 * (1 * g as int + 0) + 4, (fo + 2 * g + 1) as int, 0);
    fbit_at(f.view(), fo as int, 4, 8 * (1 * g as int + 0) + 5, (fo + 2 * g + 1) as int, 1);
    fbit_at(f.view(), fo as int, 4, 8 * (1 * g as int + 0) + 6, (fo + 2 * g + 1) as int, 2);
    fbit_at(f.view(), fo as int, 4, 8 * (1 * g as int + 0) + 7, (fo + 2 * g + 1) as int, 3);
    enc4_bits0(c0.value(), c1.value());
    return (c0 & Secret::new(15u32) | (c1 & Secret::new(15u32)) << 4).cast::<u8>();
}

@constant_time
fn enc4_part0(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 128 && oo as int + 128 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 4, 1 * g as int + 0) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        4,
        1 * g as int + 1,
    )
{
    ghost let o0 = out.view();
    let r0 = enc4_byte0(f, fo, g);
    out[oo + 1 * g + 0] = r0;
    encoded_next(o0, oo as int, f.view(), fo as int, 4, 1 * g as int + 0, r0, out.view());
}

@constant_time
fn encode4(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize)
    requires oo as int + 128 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len()) && out.view() == encoded(old(out.view()), oo as int, f.view(), fo as int, 4, 0)
{
    for g in 0usize..128
        invariant out.len() == old(out.len()) && encoded(out.view(), oo as int, f.view(), fo as int, 4, 1 * g as int) == encoded(
            old(out.view()),
            oo as int,
            f.view(),
            fo as int,
            4,
            0,
        )
    {
        enc4_part0(out, oo, f, fo, g);
    }
    assert encoded(out.view(), oo as int, f.view(), fo as int, 4, 128) == out.view() by {};
}

lemma enc5_bits0(c0: u32, c1: u32)
    ensures (c0 & 31u32 | (c1 & 7u32) << 5u32) == (c0 >> 0u32 & 1 | (c0 >> 1u32 & 1) << 1 | (c0 >> 2u32 & 1) << 2 | (c0 >> 3u32 & 1) << 3 | (c0 >> 4u32 & 1) << 4 | (c1 >> 0u32 & 1) << 5 | (c1 >> 1u32 & 1) << 6 | (c1 >> 2u32 & 1) << 7)
{}

@constant_time
fn enc5_byte0(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 5, 5 * g as int + 0) as u8
{
    let c0 = f[fo + 8 * g + 0];
    let c1 = f[fo + 8 * g + 1];
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 0) + 0, (fo + 8 * g + 0) as int, 0);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 0) + 1, (fo + 8 * g + 0) as int, 1);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 0) + 2, (fo + 8 * g + 0) as int, 2);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 0) + 3, (fo + 8 * g + 0) as int, 3);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 0) + 4, (fo + 8 * g + 0) as int, 4);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 0) + 5, (fo + 8 * g + 1) as int, 0);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 0) + 6, (fo + 8 * g + 1) as int, 1);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 0) + 7, (fo + 8 * g + 1) as int, 2);
    enc5_bits0(c0.value(), c1.value());
    return (c0 & Secret::new(31u32) | (c1 & Secret::new(7u32)) << 5).cast::<u8>();
}

lemma enc5_bits1(c1: u32, c2: u32, c3: u32)
    ensures (c1 >> 3u32 & 3u32 | (c2 & 31u32) << 2u32 | (c3 & 1u32) << 7u32) == (c1 >> 3u32 & 1 | (c1 >> 4u32 & 1) << 1 | (c2 >> 0u32 & 1) << 2 | (c2 >> 1u32 & 1) << 3 | (c2 >> 2u32 & 1) << 4 | (c2 >> 3u32 & 1) << 5 | (c2 >> 4u32 & 1) << 6 | (c3 >> 0u32 & 1) << 7)
{}

@constant_time
fn enc5_byte1(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 5, 5 * g as int + 1) as u8
{
    let c1 = f[fo + 8 * g + 1];
    let c2 = f[fo + 8 * g + 2];
    let c3 = f[fo + 8 * g + 3];
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 1) + 0, (fo + 8 * g + 1) as int, 3);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 1) + 1, (fo + 8 * g + 1) as int, 4);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 1) + 2, (fo + 8 * g + 2) as int, 0);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 1) + 3, (fo + 8 * g + 2) as int, 1);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 1) + 4, (fo + 8 * g + 2) as int, 2);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 1) + 5, (fo + 8 * g + 2) as int, 3);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 1) + 6, (fo + 8 * g + 2) as int, 4);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 1) + 7, (fo + 8 * g + 3) as int, 0);
    enc5_bits1(c1.value(), c2.value(), c3.value());
    return (c1 >> 3 & Secret::new(3u32) | (c2 & Secret::new(31u32)) << 2 | (c3 & Secret::new(1u32)) << 7).cast::<u8>();
}

lemma enc5_bits2(c3: u32, c4: u32)
    ensures (c3 >> 1u32 & 15u32 | (c4 & 15u32) << 4u32) == (c3 >> 1u32 & 1 | (c3 >> 2u32 & 1) << 1 | (c3 >> 3u32 & 1) << 2 | (c3 >> 4u32 & 1) << 3 | (c4 >> 0u32 & 1) << 4 | (c4 >> 1u32 & 1) << 5 | (c4 >> 2u32 & 1) << 6 | (c4 >> 3u32 & 1) << 7)
{}

@constant_time
fn enc5_byte2(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 5, 5 * g as int + 2) as u8
{
    let c3 = f[fo + 8 * g + 3];
    let c4 = f[fo + 8 * g + 4];
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 2) + 0, (fo + 8 * g + 3) as int, 1);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 2) + 1, (fo + 8 * g + 3) as int, 2);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 2) + 2, (fo + 8 * g + 3) as int, 3);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 2) + 3, (fo + 8 * g + 3) as int, 4);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 2) + 4, (fo + 8 * g + 4) as int, 0);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 2) + 5, (fo + 8 * g + 4) as int, 1);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 2) + 6, (fo + 8 * g + 4) as int, 2);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 2) + 7, (fo + 8 * g + 4) as int, 3);
    enc5_bits2(c3.value(), c4.value());
    return (c3 >> 1 & Secret::new(15u32) | (c4 & Secret::new(15u32)) << 4).cast::<u8>();
}

lemma enc5_bits3(c4: u32, c5: u32, c6: u32)
    ensures (c4 >> 4u32 & 1u32 | (c5 & 31u32) << 1u32 | (c6 & 3u32) << 6u32) == (c4 >> 4u32 & 1 | (c5 >> 0u32 & 1) << 1 | (c5 >> 1u32 & 1) << 2 | (c5 >> 2u32 & 1) << 3 | (c5 >> 3u32 & 1) << 4 | (c5 >> 4u32 & 1) << 5 | (c6 >> 0u32 & 1) << 6 | (c6 >> 1u32 & 1) << 7)
{}

@constant_time
fn enc5_byte3(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 5, 5 * g as int + 3) as u8
{
    let c4 = f[fo + 8 * g + 4];
    let c5 = f[fo + 8 * g + 5];
    let c6 = f[fo + 8 * g + 6];
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 3) + 0, (fo + 8 * g + 4) as int, 4);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 3) + 1, (fo + 8 * g + 5) as int, 0);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 3) + 2, (fo + 8 * g + 5) as int, 1);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 3) + 3, (fo + 8 * g + 5) as int, 2);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 3) + 4, (fo + 8 * g + 5) as int, 3);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 3) + 5, (fo + 8 * g + 5) as int, 4);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 3) + 6, (fo + 8 * g + 6) as int, 0);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 3) + 7, (fo + 8 * g + 6) as int, 1);
    enc5_bits3(c4.value(), c5.value(), c6.value());
    return (c4 >> 4 & Secret::new(1u32) | (c5 & Secret::new(31u32)) << 1 | (c6 & Secret::new(3u32)) << 6).cast::<u8>();
}

lemma enc5_bits4(c6: u32, c7: u32)
    ensures (c6 >> 2u32 & 7u32 | (c7 & 31u32) << 3u32) == (c6 >> 2u32 & 1 | (c6 >> 3u32 & 1) << 1 | (c6 >> 4u32 & 1) << 2 | (c7 >> 0u32 & 1) << 3 | (c7 >> 1u32 & 1) << 4 | (c7 >> 2u32 & 1) << 5 | (c7 >> 3u32 & 1) << 6 | (c7 >> 4u32 & 1) << 7)
{}

@constant_time
fn enc5_byte4(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 5, 5 * g as int + 4) as u8
{
    let c6 = f[fo + 8 * g + 6];
    let c7 = f[fo + 8 * g + 7];
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 4) + 0, (fo + 8 * g + 6) as int, 2);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 4) + 1, (fo + 8 * g + 6) as int, 3);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 4) + 2, (fo + 8 * g + 6) as int, 4);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 4) + 3, (fo + 8 * g + 7) as int, 0);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 4) + 4, (fo + 8 * g + 7) as int, 1);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 4) + 5, (fo + 8 * g + 7) as int, 2);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 4) + 6, (fo + 8 * g + 7) as int, 3);
    fbit_at(f.view(), fo as int, 5, 8 * (5 * g as int + 4) + 7, (fo + 8 * g + 7) as int, 4);
    enc5_bits4(c6.value(), c7.value());
    return (c6 >> 2 & Secret::new(7u32) | (c7 & Secret::new(31u32)) << 3).cast::<u8>();
}

@constant_time
fn enc5_part0(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 32 && oo as int + 160 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 5, 5 * g as int + 0) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        5,
        5 * g as int + 4,
    )
{
    ghost let o0 = out.view();
    let r0 = enc5_byte0(f, fo, g);
    out[oo + 5 * g + 0] = r0;
    encoded_next(o0, oo as int, f.view(), fo as int, 5, 5 * g as int + 0, r0, out.view());
    ghost let o1 = out.view();
    let r1 = enc5_byte1(f, fo, g);
    out[oo + 5 * g + 1] = r1;
    encoded_next(o1, oo as int, f.view(), fo as int, 5, 5 * g as int + 1, r1, out.view());
    ghost let o2 = out.view();
    let r2 = enc5_byte2(f, fo, g);
    out[oo + 5 * g + 2] = r2;
    encoded_next(o2, oo as int, f.view(), fo as int, 5, 5 * g as int + 2, r2, out.view());
    ghost let o3 = out.view();
    let r3 = enc5_byte3(f, fo, g);
    out[oo + 5 * g + 3] = r3;
    encoded_next(o3, oo as int, f.view(), fo as int, 5, 5 * g as int + 3, r3, out.view());
}

@constant_time
fn enc5_part4(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 32 && oo as int + 160 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 5, 5 * g as int + 4) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        5,
        5 * g as int + 5,
    )
{
    ghost let o4 = out.view();
    let r4 = enc5_byte4(f, fo, g);
    out[oo + 5 * g + 4] = r4;
    encoded_next(o4, oo as int, f.view(), fo as int, 5, 5 * g as int + 4, r4, out.view());
}

@constant_time
fn encode5(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize)
    requires oo as int + 160 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len()) && out.view() == encoded(old(out.view()), oo as int, f.view(), fo as int, 5, 0)
{
    for g in 0usize..32
        invariant out.len() == old(out.len()) && encoded(out.view(), oo as int, f.view(), fo as int, 5, 5 * g as int) == encoded(
            old(out.view()),
            oo as int,
            f.view(),
            fo as int,
            5,
            0,
        )
    {
        enc5_part0(out, oo, f, fo, g);
        enc5_part4(out, oo, f, fo, g);
    }
    assert encoded(out.view(), oo as int, f.view(), fo as int, 5, 160) == out.view() by {};
}

lemma enc10_bits0(c0: u32)
    ensures (c0 & 255u32) == (c0 >> 0u32 & 1 | (c0 >> 1u32 & 1) << 1 | (c0 >> 2u32 & 1) << 2 | (c0 >> 3u32 & 1) << 3 | (c0 >> 4u32 & 1) << 4 | (c0 >> 5u32 & 1) << 5 | (c0 >> 6u32 & 1) << 6 | (c0 >> 7u32 & 1) << 7)
{}

@constant_time
fn enc10_byte0(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 64 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 10, 5 * g as int + 0) as u8
{
    let c0 = f[fo + 4 * g + 0];
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 0) + 0, (fo + 4 * g + 0) as int, 0);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 0) + 1, (fo + 4 * g + 0) as int, 1);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 0) + 2, (fo + 4 * g + 0) as int, 2);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 0) + 3, (fo + 4 * g + 0) as int, 3);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 0) + 4, (fo + 4 * g + 0) as int, 4);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 0) + 5, (fo + 4 * g + 0) as int, 5);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 0) + 6, (fo + 4 * g + 0) as int, 6);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 0) + 7, (fo + 4 * g + 0) as int, 7);
    enc10_bits0(c0.value());
    return (c0 & Secret::new(255u32)).cast::<u8>();
}

lemma enc10_bits1(c0: u32, c1: u32)
    ensures (c0 >> 8u32 & 3u32 | (c1 & 63u32) << 2u32) == (c0 >> 8u32 & 1 | (c0 >> 9u32 & 1) << 1 | (c1 >> 0u32 & 1) << 2 | (c1 >> 1u32 & 1) << 3 | (c1 >> 2u32 & 1) << 4 | (c1 >> 3u32 & 1) << 5 | (c1 >> 4u32 & 1) << 6 | (c1 >> 5u32 & 1) << 7)
{}

@constant_time
fn enc10_byte1(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 64 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 10, 5 * g as int + 1) as u8
{
    let c0 = f[fo + 4 * g + 0];
    let c1 = f[fo + 4 * g + 1];
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 1) + 0, (fo + 4 * g + 0) as int, 8);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 1) + 1, (fo + 4 * g + 0) as int, 9);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 1) + 2, (fo + 4 * g + 1) as int, 0);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 1) + 3, (fo + 4 * g + 1) as int, 1);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 1) + 4, (fo + 4 * g + 1) as int, 2);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 1) + 5, (fo + 4 * g + 1) as int, 3);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 1) + 6, (fo + 4 * g + 1) as int, 4);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 1) + 7, (fo + 4 * g + 1) as int, 5);
    enc10_bits1(c0.value(), c1.value());
    return (c0 >> 8 & Secret::new(3u32) | (c1 & Secret::new(63u32)) << 2).cast::<u8>();
}

lemma enc10_bits2(c1: u32, c2: u32)
    ensures (c1 >> 6u32 & 15u32 | (c2 & 15u32) << 4u32) == (c1 >> 6u32 & 1 | (c1 >> 7u32 & 1) << 1 | (c1 >> 8u32 & 1) << 2 | (c1 >> 9u32 & 1) << 3 | (c2 >> 0u32 & 1) << 4 | (c2 >> 1u32 & 1) << 5 | (c2 >> 2u32 & 1) << 6 | (c2 >> 3u32 & 1) << 7)
{}

@constant_time
fn enc10_byte2(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 64 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 10, 5 * g as int + 2) as u8
{
    let c1 = f[fo + 4 * g + 1];
    let c2 = f[fo + 4 * g + 2];
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 2) + 0, (fo + 4 * g + 1) as int, 6);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 2) + 1, (fo + 4 * g + 1) as int, 7);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 2) + 2, (fo + 4 * g + 1) as int, 8);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 2) + 3, (fo + 4 * g + 1) as int, 9);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 2) + 4, (fo + 4 * g + 2) as int, 0);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 2) + 5, (fo + 4 * g + 2) as int, 1);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 2) + 6, (fo + 4 * g + 2) as int, 2);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 2) + 7, (fo + 4 * g + 2) as int, 3);
    enc10_bits2(c1.value(), c2.value());
    return (c1 >> 6 & Secret::new(15u32) | (c2 & Secret::new(15u32)) << 4).cast::<u8>();
}

lemma enc10_bits3(c2: u32, c3: u32)
    ensures (c2 >> 4u32 & 63u32 | (c3 & 3u32) << 6u32) == (c2 >> 4u32 & 1 | (c2 >> 5u32 & 1) << 1 | (c2 >> 6u32 & 1) << 2 | (c2 >> 7u32 & 1) << 3 | (c2 >> 8u32 & 1) << 4 | (c2 >> 9u32 & 1) << 5 | (c3 >> 0u32 & 1) << 6 | (c3 >> 1u32 & 1) << 7)
{}

@constant_time
fn enc10_byte3(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 64 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 10, 5 * g as int + 3) as u8
{
    let c2 = f[fo + 4 * g + 2];
    let c3 = f[fo + 4 * g + 3];
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 3) + 0, (fo + 4 * g + 2) as int, 4);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 3) + 1, (fo + 4 * g + 2) as int, 5);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 3) + 2, (fo + 4 * g + 2) as int, 6);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 3) + 3, (fo + 4 * g + 2) as int, 7);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 3) + 4, (fo + 4 * g + 2) as int, 8);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 3) + 5, (fo + 4 * g + 2) as int, 9);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 3) + 6, (fo + 4 * g + 3) as int, 0);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 3) + 7, (fo + 4 * g + 3) as int, 1);
    enc10_bits3(c2.value(), c3.value());
    return (c2 >> 4 & Secret::new(63u32) | (c3 & Secret::new(3u32)) << 6).cast::<u8>();
}

lemma enc10_bits4(c3: u32)
    ensures (c3 >> 2u32 & 255u32) == (c3 >> 2u32 & 1 | (c3 >> 3u32 & 1) << 1 | (c3 >> 4u32 & 1) << 2 | (c3 >> 5u32 & 1) << 3 | (c3 >> 6u32 & 1) << 4 | (c3 >> 7u32 & 1) << 5 | (c3 >> 8u32 & 1) << 6 | (c3 >> 9u32 & 1) << 7)
{}

@constant_time
fn enc10_byte4(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 64 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 10, 5 * g as int + 4) as u8
{
    let c3 = f[fo + 4 * g + 3];
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 4) + 0, (fo + 4 * g + 3) as int, 2);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 4) + 1, (fo + 4 * g + 3) as int, 3);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 4) + 2, (fo + 4 * g + 3) as int, 4);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 4) + 3, (fo + 4 * g + 3) as int, 5);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 4) + 4, (fo + 4 * g + 3) as int, 6);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 4) + 5, (fo + 4 * g + 3) as int, 7);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 4) + 6, (fo + 4 * g + 3) as int, 8);
    fbit_at(f.view(), fo as int, 10, 8 * (5 * g as int + 4) + 7, (fo + 4 * g + 3) as int, 9);
    enc10_bits4(c3.value());
    return (c3 >> 2 & Secret::new(255u32)).cast::<u8>();
}

@constant_time
fn enc10_part0(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 64 && oo as int + 320 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 10, 5 * g as int + 0) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        10,
        5 * g as int + 4,
    )
{
    ghost let o0 = out.view();
    let r0 = enc10_byte0(f, fo, g);
    out[oo + 5 * g + 0] = r0;
    encoded_next(o0, oo as int, f.view(), fo as int, 10, 5 * g as int + 0, r0, out.view());
    ghost let o1 = out.view();
    let r1 = enc10_byte1(f, fo, g);
    out[oo + 5 * g + 1] = r1;
    encoded_next(o1, oo as int, f.view(), fo as int, 10, 5 * g as int + 1, r1, out.view());
    ghost let o2 = out.view();
    let r2 = enc10_byte2(f, fo, g);
    out[oo + 5 * g + 2] = r2;
    encoded_next(o2, oo as int, f.view(), fo as int, 10, 5 * g as int + 2, r2, out.view());
    ghost let o3 = out.view();
    let r3 = enc10_byte3(f, fo, g);
    out[oo + 5 * g + 3] = r3;
    encoded_next(o3, oo as int, f.view(), fo as int, 10, 5 * g as int + 3, r3, out.view());
}

@constant_time
fn enc10_part4(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 64 && oo as int + 320 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 10, 5 * g as int + 4) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        10,
        5 * g as int + 5,
    )
{
    ghost let o4 = out.view();
    let r4 = enc10_byte4(f, fo, g);
    out[oo + 5 * g + 4] = r4;
    encoded_next(o4, oo as int, f.view(), fo as int, 10, 5 * g as int + 4, r4, out.view());
}

@constant_time
fn encode10(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize)
    requires oo as int + 320 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len()) && out.view() == encoded(old(out.view()), oo as int, f.view(), fo as int, 10, 0)
{
    for g in 0usize..64
        invariant out.len() == old(out.len()) && encoded(out.view(), oo as int, f.view(), fo as int, 10, 5 * g as int) == encoded(
            old(out.view()),
            oo as int,
            f.view(),
            fo as int,
            10,
            0,
        )
    {
        enc10_part0(out, oo, f, fo, g);
        enc10_part4(out, oo, f, fo, g);
    }
    assert encoded(out.view(), oo as int, f.view(), fo as int, 10, 320) == out.view() by {};
}

lemma enc11_bits0(c0: u32)
    ensures (c0 & 255u32) == (c0 >> 0u32 & 1 | (c0 >> 1u32 & 1) << 1 | (c0 >> 2u32 & 1) << 2 | (c0 >> 3u32 & 1) << 3 | (c0 >> 4u32 & 1) << 4 | (c0 >> 5u32 & 1) << 5 | (c0 >> 6u32 & 1) << 6 | (c0 >> 7u32 & 1) << 7)
{}

@constant_time
fn enc11_byte0(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 0) as u8
{
    let c0 = f[fo + 8 * g + 0];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 0) + 0, (fo + 8 * g + 0) as int, 0);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 0) + 1, (fo + 8 * g + 0) as int, 1);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 0) + 2, (fo + 8 * g + 0) as int, 2);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 0) + 3, (fo + 8 * g + 0) as int, 3);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 0) + 4, (fo + 8 * g + 0) as int, 4);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 0) + 5, (fo + 8 * g + 0) as int, 5);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 0) + 6, (fo + 8 * g + 0) as int, 6);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 0) + 7, (fo + 8 * g + 0) as int, 7);
    enc11_bits0(c0.value());
    return (c0 & Secret::new(255u32)).cast::<u8>();
}

lemma enc11_bits1(c0: u32, c1: u32)
    ensures (c0 >> 8u32 & 7u32 | (c1 & 31u32) << 3u32) == (c0 >> 8u32 & 1 | (c0 >> 9u32 & 1) << 1 | (c0 >> 10u32 & 1) << 2 | (c1 >> 0u32 & 1) << 3 | (c1 >> 1u32 & 1) << 4 | (c1 >> 2u32 & 1) << 5 | (c1 >> 3u32 & 1) << 6 | (c1 >> 4u32 & 1) << 7)
{}

@constant_time
fn enc11_byte1(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 1) as u8
{
    let c0 = f[fo + 8 * g + 0];
    let c1 = f[fo + 8 * g + 1];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 1) + 0, (fo + 8 * g + 0) as int, 8);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 1) + 1, (fo + 8 * g + 0) as int, 9);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 1) + 2, (fo + 8 * g + 0) as int, 10);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 1) + 3, (fo + 8 * g + 1) as int, 0);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 1) + 4, (fo + 8 * g + 1) as int, 1);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 1) + 5, (fo + 8 * g + 1) as int, 2);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 1) + 6, (fo + 8 * g + 1) as int, 3);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 1) + 7, (fo + 8 * g + 1) as int, 4);
    enc11_bits1(c0.value(), c1.value());
    return (c0 >> 8 & Secret::new(7u32) | (c1 & Secret::new(31u32)) << 3).cast::<u8>();
}

lemma enc11_bits2(c1: u32, c2: u32)
    ensures (c1 >> 5u32 & 63u32 | (c2 & 3u32) << 6u32) == (c1 >> 5u32 & 1 | (c1 >> 6u32 & 1) << 1 | (c1 >> 7u32 & 1) << 2 | (c1 >> 8u32 & 1) << 3 | (c1 >> 9u32 & 1) << 4 | (c1 >> 10u32 & 1) << 5 | (c2 >> 0u32 & 1) << 6 | (c2 >> 1u32 & 1) << 7)
{}

@constant_time
fn enc11_byte2(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 2) as u8
{
    let c1 = f[fo + 8 * g + 1];
    let c2 = f[fo + 8 * g + 2];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 2) + 0, (fo + 8 * g + 1) as int, 5);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 2) + 1, (fo + 8 * g + 1) as int, 6);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 2) + 2, (fo + 8 * g + 1) as int, 7);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 2) + 3, (fo + 8 * g + 1) as int, 8);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 2) + 4, (fo + 8 * g + 1) as int, 9);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 2) + 5, (fo + 8 * g + 1) as int, 10);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 2) + 6, (fo + 8 * g + 2) as int, 0);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 2) + 7, (fo + 8 * g + 2) as int, 1);
    enc11_bits2(c1.value(), c2.value());
    return (c1 >> 5 & Secret::new(63u32) | (c2 & Secret::new(3u32)) << 6).cast::<u8>();
}

lemma enc11_bits3(c2: u32)
    ensures (c2 >> 2u32 & 255u32) == (c2 >> 2u32 & 1 | (c2 >> 3u32 & 1) << 1 | (c2 >> 4u32 & 1) << 2 | (c2 >> 5u32 & 1) << 3 | (c2 >> 6u32 & 1) << 4 | (c2 >> 7u32 & 1) << 5 | (c2 >> 8u32 & 1) << 6 | (c2 >> 9u32 & 1) << 7)
{}

@constant_time
fn enc11_byte3(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 3) as u8
{
    let c2 = f[fo + 8 * g + 2];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 3) + 0, (fo + 8 * g + 2) as int, 2);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 3) + 1, (fo + 8 * g + 2) as int, 3);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 3) + 2, (fo + 8 * g + 2) as int, 4);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 3) + 3, (fo + 8 * g + 2) as int, 5);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 3) + 4, (fo + 8 * g + 2) as int, 6);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 3) + 5, (fo + 8 * g + 2) as int, 7);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 3) + 6, (fo + 8 * g + 2) as int, 8);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 3) + 7, (fo + 8 * g + 2) as int, 9);
    enc11_bits3(c2.value());
    return (c2 >> 2 & Secret::new(255u32)).cast::<u8>();
}

lemma enc11_bits4(c2: u32, c3: u32)
    ensures (c2 >> 10u32 & 1u32 | (c3 & 127u32) << 1u32) == (c2 >> 10u32 & 1 | (c3 >> 0u32 & 1) << 1 | (c3 >> 1u32 & 1) << 2 | (c3 >> 2u32 & 1) << 3 | (c3 >> 3u32 & 1) << 4 | (c3 >> 4u32 & 1) << 5 | (c3 >> 5u32 & 1) << 6 | (c3 >> 6u32 & 1) << 7)
{}

@constant_time
fn enc11_byte4(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 4) as u8
{
    let c2 = f[fo + 8 * g + 2];
    let c3 = f[fo + 8 * g + 3];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 4) + 0, (fo + 8 * g + 2) as int, 10);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 4) + 1, (fo + 8 * g + 3) as int, 0);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 4) + 2, (fo + 8 * g + 3) as int, 1);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 4) + 3, (fo + 8 * g + 3) as int, 2);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 4) + 4, (fo + 8 * g + 3) as int, 3);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 4) + 5, (fo + 8 * g + 3) as int, 4);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 4) + 6, (fo + 8 * g + 3) as int, 5);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 4) + 7, (fo + 8 * g + 3) as int, 6);
    enc11_bits4(c2.value(), c3.value());
    return (c2 >> 10 & Secret::new(1u32) | (c3 & Secret::new(127u32)) << 1).cast::<u8>();
}

lemma enc11_bits5(c3: u32, c4: u32)
    ensures (c3 >> 7u32 & 15u32 | (c4 & 15u32) << 4u32) == (c3 >> 7u32 & 1 | (c3 >> 8u32 & 1) << 1 | (c3 >> 9u32 & 1) << 2 | (c3 >> 10u32 & 1) << 3 | (c4 >> 0u32 & 1) << 4 | (c4 >> 1u32 & 1) << 5 | (c4 >> 2u32 & 1) << 6 | (c4 >> 3u32 & 1) << 7)
{}

@constant_time
fn enc11_byte5(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 5) as u8
{
    let c3 = f[fo + 8 * g + 3];
    let c4 = f[fo + 8 * g + 4];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 5) + 0, (fo + 8 * g + 3) as int, 7);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 5) + 1, (fo + 8 * g + 3) as int, 8);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 5) + 2, (fo + 8 * g + 3) as int, 9);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 5) + 3, (fo + 8 * g + 3) as int, 10);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 5) + 4, (fo + 8 * g + 4) as int, 0);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 5) + 5, (fo + 8 * g + 4) as int, 1);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 5) + 6, (fo + 8 * g + 4) as int, 2);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 5) + 7, (fo + 8 * g + 4) as int, 3);
    enc11_bits5(c3.value(), c4.value());
    return (c3 >> 7 & Secret::new(15u32) | (c4 & Secret::new(15u32)) << 4).cast::<u8>();
}

lemma enc11_bits6(c4: u32, c5: u32)
    ensures (c4 >> 4u32 & 127u32 | (c5 & 1u32) << 7u32) == (c4 >> 4u32 & 1 | (c4 >> 5u32 & 1) << 1 | (c4 >> 6u32 & 1) << 2 | (c4 >> 7u32 & 1) << 3 | (c4 >> 8u32 & 1) << 4 | (c4 >> 9u32 & 1) << 5 | (c4 >> 10u32 & 1) << 6 | (c5 >> 0u32 & 1) << 7)
{}

@constant_time
fn enc11_byte6(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 6) as u8
{
    let c4 = f[fo + 8 * g + 4];
    let c5 = f[fo + 8 * g + 5];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 6) + 0, (fo + 8 * g + 4) as int, 4);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 6) + 1, (fo + 8 * g + 4) as int, 5);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 6) + 2, (fo + 8 * g + 4) as int, 6);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 6) + 3, (fo + 8 * g + 4) as int, 7);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 6) + 4, (fo + 8 * g + 4) as int, 8);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 6) + 5, (fo + 8 * g + 4) as int, 9);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 6) + 6, (fo + 8 * g + 4) as int, 10);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 6) + 7, (fo + 8 * g + 5) as int, 0);
    enc11_bits6(c4.value(), c5.value());
    return (c4 >> 4 & Secret::new(127u32) | (c5 & Secret::new(1u32)) << 7).cast::<u8>();
}

lemma enc11_bits7(c5: u32)
    ensures (c5 >> 1u32 & 255u32) == (c5 >> 1u32 & 1 | (c5 >> 2u32 & 1) << 1 | (c5 >> 3u32 & 1) << 2 | (c5 >> 4u32 & 1) << 3 | (c5 >> 5u32 & 1) << 4 | (c5 >> 6u32 & 1) << 5 | (c5 >> 7u32 & 1) << 6 | (c5 >> 8u32 & 1) << 7)
{}

@constant_time
fn enc11_byte7(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 7) as u8
{
    let c5 = f[fo + 8 * g + 5];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 7) + 0, (fo + 8 * g + 5) as int, 1);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 7) + 1, (fo + 8 * g + 5) as int, 2);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 7) + 2, (fo + 8 * g + 5) as int, 3);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 7) + 3, (fo + 8 * g + 5) as int, 4);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 7) + 4, (fo + 8 * g + 5) as int, 5);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 7) + 5, (fo + 8 * g + 5) as int, 6);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 7) + 6, (fo + 8 * g + 5) as int, 7);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 7) + 7, (fo + 8 * g + 5) as int, 8);
    enc11_bits7(c5.value());
    return (c5 >> 1 & Secret::new(255u32)).cast::<u8>();
}

lemma enc11_bits8(c5: u32, c6: u32)
    ensures (c5 >> 9u32 & 3u32 | (c6 & 63u32) << 2u32) == (c5 >> 9u32 & 1 | (c5 >> 10u32 & 1) << 1 | (c6 >> 0u32 & 1) << 2 | (c6 >> 1u32 & 1) << 3 | (c6 >> 2u32 & 1) << 4 | (c6 >> 3u32 & 1) << 5 | (c6 >> 4u32 & 1) << 6 | (c6 >> 5u32 & 1) << 7)
{}

@constant_time
fn enc11_byte8(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 8) as u8
{
    let c5 = f[fo + 8 * g + 5];
    let c6 = f[fo + 8 * g + 6];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 8) + 0, (fo + 8 * g + 5) as int, 9);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 8) + 1, (fo + 8 * g + 5) as int, 10);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 8) + 2, (fo + 8 * g + 6) as int, 0);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 8) + 3, (fo + 8 * g + 6) as int, 1);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 8) + 4, (fo + 8 * g + 6) as int, 2);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 8) + 5, (fo + 8 * g + 6) as int, 3);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 8) + 6, (fo + 8 * g + 6) as int, 4);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 8) + 7, (fo + 8 * g + 6) as int, 5);
    enc11_bits8(c5.value(), c6.value());
    return (c5 >> 9 & Secret::new(3u32) | (c6 & Secret::new(63u32)) << 2).cast::<u8>();
}

lemma enc11_bits9(c6: u32, c7: u32)
    ensures (c6 >> 6u32 & 31u32 | (c7 & 7u32) << 5u32) == (c6 >> 6u32 & 1 | (c6 >> 7u32 & 1) << 1 | (c6 >> 8u32 & 1) << 2 | (c6 >> 9u32 & 1) << 3 | (c6 >> 10u32 & 1) << 4 | (c7 >> 0u32 & 1) << 5 | (c7 >> 1u32 & 1) << 6 | (c7 >> 2u32 & 1) << 7)
{}

@constant_time
fn enc11_byte9(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 9) as u8
{
    let c6 = f[fo + 8 * g + 6];
    let c7 = f[fo + 8 * g + 7];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 9) + 0, (fo + 8 * g + 6) as int, 6);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 9) + 1, (fo + 8 * g + 6) as int, 7);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 9) + 2, (fo + 8 * g + 6) as int, 8);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 9) + 3, (fo + 8 * g + 6) as int, 9);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 9) + 4, (fo + 8 * g + 6) as int, 10);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 9) + 5, (fo + 8 * g + 7) as int, 0);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 9) + 6, (fo + 8 * g + 7) as int, 1);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 9) + 7, (fo + 8 * g + 7) as int, 2);
    enc11_bits9(c6.value(), c7.value());
    return (c6 >> 6 & Secret::new(31u32) | (c7 & Secret::new(7u32)) << 5).cast::<u8>();
}

lemma enc11_bits10(c7: u32)
    ensures (c7 >> 3u32 & 255u32) == (c7 >> 3u32 & 1 | (c7 >> 4u32 & 1) << 1 | (c7 >> 5u32 & 1) << 2 | (c7 >> 6u32 & 1) << 3 | (c7 >> 7u32 & 1) << 4 | (c7 >> 8u32 & 1) << 5 | (c7 >> 9u32 & 1) << 6 | (c7 >> 10u32 & 1) << 7)
{}

@constant_time
fn enc11_byte10(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 32 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 11, 11 * g as int + 10) as u8
{
    let c7 = f[fo + 8 * g + 7];
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 10) + 0, (fo + 8 * g + 7) as int, 3);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 10) + 1, (fo + 8 * g + 7) as int, 4);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 10) + 2, (fo + 8 * g + 7) as int, 5);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 10) + 3, (fo + 8 * g + 7) as int, 6);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 10) + 4, (fo + 8 * g + 7) as int, 7);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 10) + 5, (fo + 8 * g + 7) as int, 8);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 10) + 6, (fo + 8 * g + 7) as int, 9);
    fbit_at(f.view(), fo as int, 11, 8 * (11 * g as int + 10) + 7, (fo + 8 * g + 7) as int, 10);
    enc11_bits10(c7.value());
    return (c7 >> 3 & Secret::new(255u32)).cast::<u8>();
}

@constant_time
fn enc11_part0(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 32 && oo as int + 352 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 11, 11 * g as int + 0) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        11,
        11 * g as int + 4,
    )
{
    ghost let o0 = out.view();
    let r0 = enc11_byte0(f, fo, g);
    out[oo + 11 * g + 0] = r0;
    encoded_next(o0, oo as int, f.view(), fo as int, 11, 11 * g as int + 0, r0, out.view());
    ghost let o1 = out.view();
    let r1 = enc11_byte1(f, fo, g);
    out[oo + 11 * g + 1] = r1;
    encoded_next(o1, oo as int, f.view(), fo as int, 11, 11 * g as int + 1, r1, out.view());
    ghost let o2 = out.view();
    let r2 = enc11_byte2(f, fo, g);
    out[oo + 11 * g + 2] = r2;
    encoded_next(o2, oo as int, f.view(), fo as int, 11, 11 * g as int + 2, r2, out.view());
    ghost let o3 = out.view();
    let r3 = enc11_byte3(f, fo, g);
    out[oo + 11 * g + 3] = r3;
    encoded_next(o3, oo as int, f.view(), fo as int, 11, 11 * g as int + 3, r3, out.view());
}

@constant_time
fn enc11_part4(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 32 && oo as int + 352 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 11, 11 * g as int + 4) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        11,
        11 * g as int + 8,
    )
{
    ghost let o4 = out.view();
    let r4 = enc11_byte4(f, fo, g);
    out[oo + 11 * g + 4] = r4;
    encoded_next(o4, oo as int, f.view(), fo as int, 11, 11 * g as int + 4, r4, out.view());
    ghost let o5 = out.view();
    let r5 = enc11_byte5(f, fo, g);
    out[oo + 11 * g + 5] = r5;
    encoded_next(o5, oo as int, f.view(), fo as int, 11, 11 * g as int + 5, r5, out.view());
    ghost let o6 = out.view();
    let r6 = enc11_byte6(f, fo, g);
    out[oo + 11 * g + 6] = r6;
    encoded_next(o6, oo as int, f.view(), fo as int, 11, 11 * g as int + 6, r6, out.view());
    ghost let o7 = out.view();
    let r7 = enc11_byte7(f, fo, g);
    out[oo + 11 * g + 7] = r7;
    encoded_next(o7, oo as int, f.view(), fo as int, 11, 11 * g as int + 7, r7, out.view());
}

@constant_time
fn enc11_part8(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 32 && oo as int + 352 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 11, 11 * g as int + 8) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        11,
        11 * g as int + 11,
    )
{
    ghost let o8 = out.view();
    let r8 = enc11_byte8(f, fo, g);
    out[oo + 11 * g + 8] = r8;
    encoded_next(o8, oo as int, f.view(), fo as int, 11, 11 * g as int + 8, r8, out.view());
    ghost let o9 = out.view();
    let r9 = enc11_byte9(f, fo, g);
    out[oo + 11 * g + 9] = r9;
    encoded_next(o9, oo as int, f.view(), fo as int, 11, 11 * g as int + 9, r9, out.view());
    ghost let o10 = out.view();
    let r10 = enc11_byte10(f, fo, g);
    out[oo + 11 * g + 10] = r10;
    encoded_next(o10, oo as int, f.view(), fo as int, 11, 11 * g as int + 10, r10, out.view());
}

@constant_time
fn encode11(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize)
    requires oo as int + 352 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len()) && out.view() == encoded(old(out.view()), oo as int, f.view(), fo as int, 11, 0)
{
    for g in 0usize..32
        invariant out.len() == old(out.len()) && encoded(out.view(), oo as int, f.view(), fo as int, 11, 11 * g as int) == encoded(
            old(out.view()),
            oo as int,
            f.view(),
            fo as int,
            11,
            0,
        )
    {
        enc11_part0(out, oo, f, fo, g);
        enc11_part4(out, oo, f, fo, g);
        enc11_part8(out, oo, f, fo, g);
    }
    assert encoded(out.view(), oo as int, f.view(), fo as int, 11, 352) == out.view() by {};
}

lemma enc12_bits0(c0: u32)
    ensures (c0 & 255u32) == (c0 >> 0u32 & 1 | (c0 >> 1u32 & 1) << 1 | (c0 >> 2u32 & 1) << 2 | (c0 >> 3u32 & 1) << 3 | (c0 >> 4u32 & 1) << 4 | (c0 >> 5u32 & 1) << 5 | (c0 >> 6u32 & 1) << 6 | (c0 >> 7u32 & 1) << 7)
{}

@constant_time
fn enc12_byte0(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 128 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 12, 3 * g as int + 0) as u8
{
    let c0 = f[fo + 2 * g + 0];
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 0) + 0, (fo + 2 * g + 0) as int, 0);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 0) + 1, (fo + 2 * g + 0) as int, 1);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 0) + 2, (fo + 2 * g + 0) as int, 2);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 0) + 3, (fo + 2 * g + 0) as int, 3);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 0) + 4, (fo + 2 * g + 0) as int, 4);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 0) + 5, (fo + 2 * g + 0) as int, 5);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 0) + 6, (fo + 2 * g + 0) as int, 6);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 0) + 7, (fo + 2 * g + 0) as int, 7);
    enc12_bits0(c0.value());
    return (c0 & Secret::new(255u32)).cast::<u8>();
}

lemma enc12_bits1(c0: u32, c1: u32)
    ensures (c0 >> 8u32 & 15u32 | (c1 & 15u32) << 4u32) == (c0 >> 8u32 & 1 | (c0 >> 9u32 & 1) << 1 | (c0 >> 10u32 & 1) << 2 | (c0 >> 11u32 & 1) << 3 | (c1 >> 0u32 & 1) << 4 | (c1 >> 1u32 & 1) << 5 | (c1 >> 2u32 & 1) << 6 | (c1 >> 3u32 & 1) << 7)
{}

@constant_time
fn enc12_byte1(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 128 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 12, 3 * g as int + 1) as u8
{
    let c0 = f[fo + 2 * g + 0];
    let c1 = f[fo + 2 * g + 1];
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 1) + 0, (fo + 2 * g + 0) as int, 8);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 1) + 1, (fo + 2 * g + 0) as int, 9);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 1) + 2, (fo + 2 * g + 0) as int, 10);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 1) + 3, (fo + 2 * g + 0) as int, 11);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 1) + 4, (fo + 2 * g + 1) as int, 0);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 1) + 5, (fo + 2 * g + 1) as int, 1);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 1) + 6, (fo + 2 * g + 1) as int, 2);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 1) + 7, (fo + 2 * g + 1) as int, 3);
    enc12_bits1(c0.value(), c1.value());
    return (c0 >> 8 & Secret::new(15u32) | (c1 & Secret::new(15u32)) << 4).cast::<u8>();
}

lemma enc12_bits2(c1: u32)
    ensures (c1 >> 4u32 & 255u32) == (c1 >> 4u32 & 1 | (c1 >> 5u32 & 1) << 1 | (c1 >> 6u32 & 1) << 2 | (c1 >> 7u32 & 1) << 3 | (c1 >> 8u32 & 1) << 4 | (c1 >> 9u32 & 1) << 5 | (c1 >> 10u32 & 1) << 6 | (c1 >> 11u32 & 1) << 7)
{}

@constant_time
fn enc12_byte2(f: []Secret<u32>, fo: usize, g: usize) Secret<u8>
    requires g < 128 && fo as int + 256 <= f.len() as int
    ensures |r| r.value() == enc_byte(f.view(), fo as int, 12, 3 * g as int + 2) as u8
{
    let c1 = f[fo + 2 * g + 1];
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 2) + 0, (fo + 2 * g + 1) as int, 4);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 2) + 1, (fo + 2 * g + 1) as int, 5);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 2) + 2, (fo + 2 * g + 1) as int, 6);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 2) + 3, (fo + 2 * g + 1) as int, 7);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 2) + 4, (fo + 2 * g + 1) as int, 8);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 2) + 5, (fo + 2 * g + 1) as int, 9);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 2) + 6, (fo + 2 * g + 1) as int, 10);
    fbit_at(f.view(), fo as int, 12, 8 * (3 * g as int + 2) + 7, (fo + 2 * g + 1) as int, 11);
    enc12_bits2(c1.value());
    return (c1 >> 4 & Secret::new(255u32)).cast::<u8>();
}

@constant_time
fn enc12_part0(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, g: usize)
    requires g < 128 && oo as int + 384 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len())
    ensures encoded(old(out.view()), oo as int, f.view(), fo as int, 12, 3 * g as int + 0) == encoded(
        out.view(),
        oo as int,
        f.view(),
        fo as int,
        12,
        3 * g as int + 3,
    )
{
    ghost let o0 = out.view();
    let r0 = enc12_byte0(f, fo, g);
    out[oo + 3 * g + 0] = r0;
    encoded_next(o0, oo as int, f.view(), fo as int, 12, 3 * g as int + 0, r0, out.view());
    ghost let o1 = out.view();
    let r1 = enc12_byte1(f, fo, g);
    out[oo + 3 * g + 1] = r1;
    encoded_next(o1, oo as int, f.view(), fo as int, 12, 3 * g as int + 1, r1, out.view());
    ghost let o2 = out.view();
    let r2 = enc12_byte2(f, fo, g);
    out[oo + 3 * g + 2] = r2;
    encoded_next(o2, oo as int, f.view(), fo as int, 12, 3 * g as int + 2, r2, out.view());
}

@constant_time
pub(module) fn encode12(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize)
    requires oo as int + 384 <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len()) && out.view() == encoded(old(out.view()), oo as int, f.view(), fo as int, 12, 0)
{
    for g in 0usize..128
        invariant out.len() == old(out.len()) && encoded(out.view(), oo as int, f.view(), fo as int, 12, 3 * g as int) == encoded(
            old(out.view()),
            oo as int,
            f.view(),
            fo as int,
            12,
            0,
        )
    {
        enc12_part0(out, oo, f, fo, g);
    }
    assert encoded(out.view(), oo as int, f.view(), fo as int, 12, 384) == out.view() by {};
}

pub(module) spec fn d_ok(d: int, twelve: bool) bool {
    return d == 1 || d == 4 || d == 5 || d == 10 || d == 11 || twelve && d == 12;
}

@constant_time
pub(module) fn decode_d(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, bo: usize, d: usize)
    requires d_ok(d as int, true) && fo as int + 256 <= f.len() as int && bo as int + 32 * d as int <= b.len() as int && reduced(
        f.view(),
    )
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == decoded(
        old(f.view()),
        fo as int,
        b.view(),
        bo as int,
        d as int,
        0,
    )
    ensures d < 12 ==> below_from(f.view(), fo as int, fo as int + 256, two_pow(d as int) as u32)
{
    ghost let f0 = f.view();
    if d == 1 {
        decode1(f, fo, b, bo);
        assert d as int == 1 && two_pow(d as int) as u32 == 2 by {};

        assert f.view() == decoded(f0, fo as int, b.view(), bo as int, d as int, 0) && below_from(
            f.view(),
            fo as int,
            fo as int + 256,
            two_pow(d as int) as u32,
        ) by {};
    } else if d == 4 {
        decode4(f, fo, b, bo);
        assert d as int == 4 && two_pow(d as int) as u32 == 16 by {};

        assert f.view() == decoded(f0, fo as int, b.view(), bo as int, d as int, 0) && below_from(
            f.view(),
            fo as int,
            fo as int + 256,
            two_pow(d as int) as u32,
        ) by {};
    } else if d == 5 {
        decode5(f, fo, b, bo);
        assert d as int == 5 && two_pow(d as int) as u32 == 32 by {};

        assert f.view() == decoded(f0, fo as int, b.view(), bo as int, d as int, 0) && below_from(
            f.view(),
            fo as int,
            fo as int + 256,
            two_pow(d as int) as u32,
        ) by {};
    } else if d == 10 {
        decode10(f, fo, b, bo);
        assert d as int == 10 && two_pow(d as int) as u32 == 1024 by {};

        assert f.view() == decoded(f0, fo as int, b.view(), bo as int, d as int, 0) && below_from(
            f.view(),
            fo as int,
            fo as int + 256,
            two_pow(d as int) as u32,
        ) by {};
    } else if d == 11 {
        decode11(f, fo, b, bo);
        assert d as int == 11 && two_pow(d as int) as u32 == 2048 by {};

        assert f.view() == decoded(f0, fo as int, b.view(), bo as int, d as int, 0) && below_from(
            f.view(),
            fo as int,
            fo as int + 256,
            two_pow(d as int) as u32,
        ) by {};
    } else {
        decode12(f, fo, b, bo);
        assert f.view() == decoded(f0, fo as int, b.view(), bo as int, d as int, 0) by {};
    }
}

@constant_time
pub(module) fn compress_d(f: []mut Secret<u32>, o: usize, d: usize)
    requires d_ok(d as int, false) && o as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(
        old(f.view()),
        o as int,
        d as int,
        false,
        0,
    )
{
    ghost let f0 = f.view();
    if d == 1 {
        assert d as int == 1 by {};
        compress_poly1(f, o);
        assert f.view() == compressed(f0, o as int, d as int, false, 0) by {};
    } else if d == 4 {
        assert d as int == 4 by {};
        compress_poly4(f, o);
        assert f.view() == compressed(f0, o as int, d as int, false, 0) by {};
    } else if d == 5 {
        assert d as int == 5 by {};
        compress_poly5(f, o);
        assert f.view() == compressed(f0, o as int, d as int, false, 0) by {};
    } else if d == 10 {
        assert d as int == 10 by {};
        compress_poly10(f, o);
        assert f.view() == compressed(f0, o as int, d as int, false, 0) by {};
    } else {
        assert d as int == 11 by {};
        compress_poly11(f, o);
        assert f.view() == compressed(f0, o as int, d as int, false, 0) by {};
    }
}

@constant_time
pub(module) fn decompress_d(f: []mut Secret<u32>, o: usize, d: usize)
    requires d_ok(d as int, false) && o as int + 256 <= f.len() as int && reduced(f.view())
    requires below_from(f.view(), o as int, o as int + 256, two_pow(d as int) as u32)
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == compressed(
        old(f.view()),
        o as int,
        d as int,
        true,
        0,
    )
{
    ghost let f0 = f.view();
    if d == 1 {
        assert d as int == 1 && two_pow(d as int) as u32 == 2 by {};
        decompress_poly1(f, o);
        assert f.view() == compressed(f0, o as int, d as int, true, 0) by {};
    } else if d == 4 {
        assert d as int == 4 && two_pow(d as int) as u32 == 16 by {};
        decompress_poly4(f, o);
        assert f.view() == compressed(f0, o as int, d as int, true, 0) by {};
    } else if d == 5 {
        assert d as int == 5 && two_pow(d as int) as u32 == 32 by {};
        decompress_poly5(f, o);
        assert f.view() == compressed(f0, o as int, d as int, true, 0) by {};
    } else if d == 10 {
        assert d as int == 10 && two_pow(d as int) as u32 == 1024 by {};
        decompress_poly10(f, o);
        assert f.view() == compressed(f0, o as int, d as int, true, 0) by {};
    } else {
        assert d as int == 11 && two_pow(d as int) as u32 == 2048 by {};
        decompress_poly11(f, o);
        assert f.view() == compressed(f0, o as int, d as int, true, 0) by {};
    }
}

@constant_time
pub(module) fn encode_d(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, fo: usize, d: usize)
    requires d_ok(d as int, true) && oo as int + 32 * d as int <= out.len() as int && fo as int + 256 <= f.len() as int
    ensures out.len() == old(out.len()) && out.view() == encoded(
        old(out.view()),
        oo as int,
        f.view(),
        fo as int,
        d as int,
        0,
    )
{
    if d == 1 {
        encode1(out, oo, f, fo);
    } else if d == 4 {
        encode4(out, oo, f, fo);
    } else if d == 5 {
        encode5(out, oo, f, fo);
    } else if d == 10 {
        encode10(out, oo, f, fo);
    } else if d == 11 {
        encode11(out, oo, f, fo);
    } else {
        encode12(out, oo, f, fo);
    }
}
