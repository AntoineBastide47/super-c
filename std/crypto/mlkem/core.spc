// ML-KEM field arithmetic, NTT/INTT transforms, and polynomial ops.
import std::crypto::secret as *;
import std::spec::seq as *;
import std::spec::arith;

pub(module) spec fn reduced(f: Seq<Secret<u32>>) bool {
    return forall i in 0..f.len() { f[i].value() < 3329 };
}

pub(module) lemma reduced_update(s: Seq<Secret<u32>>, i: int, x: Secret<u32>)
    requires reduced(s) && x.value() < 3329 && 0 <= i && i < s.len()
    ensures reduced(s.update(i, x)) && s.update(i, x).len() == s.len()
{}

pub(module) lemma cast_q(r: Secret<u32>, y: int)
    requires y >= 0 && r.value() as int == y % 3329
    ensures r.value() == (y % 3329) as u32
{}

@constant_time
fn add_q(a: Secret<u32>, b: Secret<u32>) Secret<u32>
    requires a.value() < 3329 && b.value() < 3329
    ensures |r| r.value() as int == (a.value() as int + b.value() as int) % 3329 && r.value() < 3329
{
    let s = a + b;
    return Secret::pick(s.lt(Secret::new(3329u32)), s, s - Secret::new(3329u32));
}

@constant_time
fn sub_q(a: Secret<u32>, b: Secret<u32>) Secret<u32>
    requires a.value() < 3329 && b.value() < 3329
    ensures |r| r.value() as int == (a.value() as int + 3329 - b.value() as int) % 3329 && r.value() < 3329
{
    return Secret::pick(a.lt(b), a + Secret::new(3329u32) - b, a - b);
}

lemma barrett(x: int, t: int)
    requires 0 <= x && x < 0x4000000
    requires t * 0x100000000 <= x * 1290167 && x * 1290167 < (t + 1) * 0x100000000
    ensures 3329 * t <= x && x < 3329 * t + 6658
{}

lemma reduce_mod(x: int, t: int)
    requires 0 <= x && 3329 * t <= x && x < 3329 * t + 6658
    ensures x - 3329 * t < 3329 ==> x % 3329 == x - 3329 * t
    ensures x - 3329 * t >= 3329 ==> x % 3329 == x - 3329 * t - 3329
{
    arith::div_mod(x, 3329);
}

@constant_time
fn reduce(x: Secret<u64>) Secret<u32>
    requires x.value() < 0x4000000
    ensures |r| r.value() as int == x.value() as int % 3329 && r.value() < 3329
{
    let t = x * Secret::new(1290167u64) >> 32;
    barrett(x.value() as int, t.value() as int);
    reduce_mod(x.value() as int, t.value() as int);
    let r = (x - t * Secret::new(3329u64)).cast::<u32>();
    return Secret::pick(r.lt(Secret::new(3329u32)), r, r - Secret::new(3329u32));
}

@constant_time
fn mul_q(a: Secret<u32>, b: Secret<u32>) Secret<u32>
    requires a.value() < 3329 && b.value() < 3329
    ensures |r| r.value() as int == a.value() as int * b.value() as int % 3329 && r.value() < 3329
{
    return reduce(a.cast::<u64>() * b.cast::<u64>());
}

/// Return the 128 NTT twiddle factors `zeta^BitRev7(i) mod 3329` (FIPS 203 Appendix A).
pub spec fn zetas() [u32; 128] {
    return [
        1,
        1729,
        2580,
        3289,
        2642,
        630,
        1897,
        848,
        1062,
        1919,
        193,
        797,
        2786,
        3260,
        569,
        1746,
        296,
        2447,
        1339,
        1476,
        3046,
        56,
        2240,
        1333,
        1426,
        2094,
        535,
        2882,
        2393,
        2879,
        1974,
        821,
        289,
        331,
        3253,
        1756,
        1197,
        2304,
        2277,
        2055,
        650,
        1977,
        2513,
        632,
        2865,
        33,
        1320,
        1915,
        2319,
        1435,
        807,
        452,
        1438,
        2868,
        1534,
        2402,
        2647,
        2617,
        1481,
        648,
        2474,
        3110,
        1227,
        910,
        17,
        2761,
        583,
        2649,
        1637,
        723,
        2288,
        1100,
        1409,
        2662,
        3281,
        233,
        756,
        2156,
        3015,
        3050,
        1703,
        1651,
        2789,
        1789,
        1847,
        952,
        1461,
        2687,
        939,
        2308,
        2437,
        2388,
        733,
        2337,
        268,
        641,
        1584,
        2298,
        2037,
        3220,
        375,
        2549,
        2090,
        1645,
        1063,
        319,
        2773,
        757,
        2099,
        561,
        2466,
        2594,
        2804,
        1092,
        403,
        1026,
        1143,
        2150,
        2775,
        886,
        1722,
        1212,
        1874,
        1029,
        2110,
        2935,
        885,
        2154,
    ];
}

// Constant-time lookup of the `i`-th ML-KEM NTT twiddle factor `17^{BitRev7(i)} mod 3329` (FIPS 203).
@constant_time
const fn zeta(i: usize) Secret<u32>
    requires i < 128
    ensures |z| z.value() == zetas()[i] && z.value() < 3329
{
    let t: [u32; 128] = [
        1u32,
        1729,
        2580,
        3289,
        2642,
        630,
        1897,
        848,
        1062,
        1919,
        193,
        797,
        2786,
        3260,
        569,
        1746,
        296,
        2447,
        1339,
        1476,
        3046,
        56,
        2240,
        1333,
        1426,
        2094,
        535,
        2882,
        2393,
        2879,
        1974,
        821,
        289,
        331,
        3253,
        1756,
        1197,
        2304,
        2277,
        2055,
        650,
        1977,
        2513,
        632,
        2865,
        33,
        1320,
        1915,
        2319,
        1435,
        807,
        452,
        1438,
        2868,
        1534,
        2402,
        2647,
        2617,
        1481,
        648,
        2474,
        3110,
        1227,
        910,
        17,
        2761,
        583,
        2649,
        1637,
        723,
        2288,
        1100,
        1409,
        2662,
        3281,
        233,
        756,
        2156,
        3015,
        3050,
        1703,
        1651,
        2789,
        1789,
        1847,
        952,
        1461,
        2687,
        939,
        2308,
        2437,
        2388,
        733,
        2337,
        268,
        641,
        1584,
        2298,
        2037,
        3220,
        375,
        2549,
        2090,
        1645,
        1063,
        319,
        2773,
        757,
        2099,
        561,
        2466,
        2594,
        2804,
        1092,
        403,
        1026,
        1143,
        2150,
        2775,
        886,
        1722,
        1212,
        1874,
        1029,
        2110,
        2935,
        885,
        2154,
    ];
    assert t == zetas() by {};
    return Secret::new(t[i]);
}

spec fn bfly(f: Seq<Secret<u32>>, o: int, len: int, start: int, j: int, z: Secret<u32>) Seq<Secret<u32>>
    decreases start + len - j
{
    return if j >= start + len || j < 0 || len < 0 || o < 0 || o + j + len >= f.len() {
        f
    } else {
        bfly(
            f.update(
                o + j + len,
                Secret::new(
                    ((f[o + j].value() as int + 3329 - z.value() as int * f[o + j + len].value() as int % 3329) % 3329) as u32,
                ),
            ).update(
                o + j,
                Secret::new(
                    ((f[o + j].value() as int + z.value() as int * f[o + j + len].value() as int % 3329) % 3329) as u32,
                ),
            ),
            o,
            len,
            start,
            j + 1,
            z,
        )
    };
}

spec fn ntt_starts(f: Seq<Secret<u32>>, o: int, len: int, start: int, i: int) Seq<Secret<u32>>
    decreases 256 - start
{
    return if start < 0 || start + 2 * len > 256 || len < 1 || i < 0 || i >= 128 {
        f
    } else {
        ntt_starts(bfly(f, o, len, start, start, Secret::new(zetas()[i as usize])), o, len, start + 2 * len, i + 1)
    };
}

spec fn ntt_layers(f: Seq<Secret<u32>>, o: int, len: int, i: int) Seq<Secret<u32>>
    decreases len
{
    return if len < 2 {
        f
    } else {
        ntt_layers(ntt_starts(f, o, len, 0, i), o, len / 2, i + 128 / len)
    };
}

/// Return `f` with the 256-coefficient polynomial at `o` replaced by its FIPS 203 Algorithm 9 NTT.
pub spec fn ntt_spec(f: Seq<Secret<u32>>, o: int) Seq<Secret<u32>> {
    return ntt_layers(f, o, 128, 1);
}

@constant_time
fn butterflies(f: []mut Secret<u32>, o: usize, len: usize, start: usize, z: Secret<u32>)
    requires o as int + 256 <= f.len() as int && start as int + 2 * len as int <= 256 && z.value() < 3329 && reduced(
        f.view(),
    )
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures f.view() == bfly(old(f.view()), o as int, len as int, start as int, start as int, z)
{
    for j in start..start + len
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant bfly(f.view(), o as int, len as int, start as int, j as int, z) == bfly(
            old(f.view()),
            o as int,
            len as int,
            start as int,
            start as int,
            z,
        )
    {
        let t = mul_q(z, f[o + j + len]);
        let a = f[o + j];
        let lo = sub_q(a, t);
        let hi = add_q(a, t);
        reduced_update(f.view(), (o + j + len) as int, lo);
        f[o + j + len] = lo;
        reduced_update(f.view(), (o + j) as int, hi);
        f[o + j] = hi;
    }
}

lemma starts_next(f: Seq<Secret<u32>>, o: int, len: int, start: int, i: int, g: Seq<Secret<u32>>)
    requires 0 <= start && start + 2 * len <= 256 && len >= 1 && 0 <= i && i < 128
    requires g == bfly(f, o, len, start, start, Secret::new(zetas()[i as usize]))
    ensures ntt_starts(f, o, len, start, i) == ntt_starts(g, o, len, start + 2 * len, i + 1)
{}

lemma layers_next(f: Seq<Secret<u32>>, o: int, len: int, i: int, g: Seq<Secret<u32>>)
    requires len >= 2 && g == ntt_starts(f, o, len, 0, i)
    ensures ntt_layers(f, o, len, i) == ntt_layers(g, o, len / 2, i + 128 / len)
{}

@constant_time
fn ntt_layer(f: []mut Secret<u32>, o: usize, len: usize, i: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view()) && len >= 2 && i as int * len as int == 128
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures f.view() == ntt_starts(old(f.view()), o as int, len as int, 0, i as int)
{
    ghost let g0 = f.view();
    arith::mul_le(2, len as int, i as int);
    let mut start: usize = 0;
    for s in 0..i
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant start as int == 2 * (s as int * len as int)
        invariant ntt_starts(f.view(), o as int, len as int, start as int, i as int + s as int) == ntt_starts(
            g0,
            o as int,
            len as int,
            0,
            i as int,
        )
    {
        arith::mul_le(s as int + 1, i as int, len as int);
        ghost let f0 = f.view();
        let k = i + s;
        butterflies(f, o, len, start, zeta(k));
        starts_next(f0, o as int, len as int, start as int, k as int, f.view());
        start += 2 * len;
    }
    assert start == 256 by {};
    assert ntt_starts(f.view(), o as int, len as int, start as int, 2 * i as int) == f.view() by {};
}

/// Compute the in-place FIPS 203 Algorithm 9 forward NTT of the 256-coefficient polynomial at `f[o..o + 256]`.
@constant_time
pub fn ntt(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == ntt_spec(old(f.view()), o as int)
{
    ghost let g0 = f.view();
    ntt_layer(f, o, 128, 1);
    layers_next(g0, o as int, 128, 1, f.view());
    ghost let g1 = f.view();
    ntt_layer(f, o, 64, 2);
    layers_next(g1, o as int, 64, 2, f.view());
    ghost let g2 = f.view();
    ntt_layer(f, o, 32, 4);
    layers_next(g2, o as int, 32, 4, f.view());
    ghost let g3 = f.view();
    ntt_layer(f, o, 16, 8);
    layers_next(g3, o as int, 16, 8, f.view());
    ghost let g4 = f.view();
    ntt_layer(f, o, 8, 16);
    layers_next(g4, o as int, 8, 16, f.view());
    ghost let g5 = f.view();
    ntt_layer(f, o, 4, 32);
    layers_next(g5, o as int, 4, 32, f.view());
    ghost let g6 = f.view();
    ntt_layer(f, o, 2, 64);
    layers_next(g6, o as int, 2, 64, f.view());
    assert ntt_layers(f.view(), o as int, 1, 128) == f.view() by {};
}

spec fn ibfly(f: Seq<Secret<u32>>, o: int, len: int, start: int, j: int, z: Secret<u32>) Seq<Secret<u32>>
    decreases start + len - j
{
    return if j >= start + len || j < 0 || len < 0 || o < 0 || o + j + len >= f.len() {
        f
    } else {
        ibfly(
            f.update(o + j, Secret::new(((f[o + j].value() as int + f[o + j + len].value() as int) % 3329) as u32)).update(
                o + j + len,
                Secret::new(
                    (z.value() as int * ((f[o + j + len].value() as int + 3329 - f[o + j].value() as int) % 3329) % 3329) as u32,
                ),
            ),
            o,
            len,
            start,
            j + 1,
            z,
        )
    };
}

spec fn intt_starts(f: Seq<Secret<u32>>, o: int, len: int, start: int, i: int) Seq<Secret<u32>>
    decreases 256 - start
{
    return if start < 0 || start + 2 * len > 256 || len < 1 || i < 0 || i >= 128 {
        f
    } else {
        intt_starts(ibfly(f, o, len, start, start, Secret::new(zetas()[i as usize])), o, len, start + 2 * len, i - 1)
    };
}

spec fn intt_layers(f: Seq<Secret<u32>>, o: int, len: int, i: int) Seq<Secret<u32>>
    decreases 256 - len
{
    return if len > 128 || len < 1 {
        f
    } else {
        intt_layers(intt_starts(f, o, len, 0, i), o, 2 * len, i - 128 / len)
    };
}

spec fn scaled(f: Seq<Secret<u32>>, o: int, c: int) Seq<Secret<u32>>
    decreases 256 - c
{
    return if c >= 256 || c < 0 || o < 0 || o + c >= f.len() {
        f
    } else {
        scaled(f.update(o + c, Secret::new((f[o + c].value() as int * 3303 % 3329) as u32)), o, c + 1)
    };
}

/// Return `f` with the 256-coefficient polynomial at `o` replaced by its FIPS 203 Algorithm 10 inverse NTT.
pub spec fn intt_spec(f: Seq<Secret<u32>>, o: int) Seq<Secret<u32>> {
    return scaled(intt_layers(f, o, 2, 127), o, 0);
}

@constant_time
fn ibutterflies(f: []mut Secret<u32>, o: usize, len: usize, start: usize, z: Secret<u32>)
    requires o as int + 256 <= f.len() as int && start as int + 2 * len as int <= 256 && z.value() < 3329 && reduced(
        f.view(),
    )
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures f.view() == ibfly(old(f.view()), o as int, len as int, start as int, start as int, z)
{
    for j in start..start + len
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant ibfly(f.view(), o as int, len as int, start as int, j as int, z) == ibfly(
            old(f.view()),
            o as int,
            len as int,
            start as int,
            start as int,
            z,
        )
    {
        let t = f[o + j];
        let u = f[o + j + len];
        let lo = add_q(t, u);
        let hi = mul_q(z, sub_q(u, t));
        reduced_update(f.view(), (o + j) as int, lo);
        f[o + j] = lo;
        reduced_update(f.view(), (o + j + len) as int, hi);
        f[o + j + len] = hi;
    }
}

lemma istarts_next(f: Seq<Secret<u32>>, o: int, len: int, start: int, i: int, g: Seq<Secret<u32>>)
    requires 0 <= start && start + 2 * len <= 256 && len >= 1 && 0 <= i && i < 128
    requires g == ibfly(f, o, len, start, start, Secret::new(zetas()[i as usize]))
    ensures intt_starts(f, o, len, start, i) == intt_starts(g, o, len, start + 2 * len, i - 1)
{}

lemma ilayers_next(f: Seq<Secret<u32>>, o: int, len: int, i: int, g: Seq<Secret<u32>>)
    requires len >= 1 && len <= 128 && g == intt_starts(f, o, len, 0, i)
    ensures intt_layers(f, o, len, i) == intt_layers(g, o, 2 * len, i - 128 / len)
{}

@constant_time
fn intt_layer(f: []mut Secret<u32>, o: usize, len: usize, n: usize, i: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view()) && len >= 2 && n as int * len as int == 128
    requires i as int + 1 == 2 * n as int
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures f.view() == intt_starts(old(f.view()), o as int, len as int, 0, i as int)
{
    ghost let g0 = f.view();
    arith::mul_le(2, len as int, n as int);
    let mut start: usize = 0;
    for s in 0..n
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant start as int == 2 * (s as int * len as int)
        invariant intt_starts(f.view(), o as int, len as int, start as int, i as int - s as int) == intt_starts(
            g0,
            o as int,
            len as int,
            0,
            i as int,
        )
    {
        arith::mul_le(s as int + 1, n as int, len as int);
        ghost let f0 = f.view();
        let k = i - s;
        ibutterflies(f, o, len, start, zeta(k));
        istarts_next(f0, o as int, len as int, start as int, k as int, f.view());
        start += 2 * len;
    }
    assert start == 256 by {};
    assert intt_starts(f.view(), o as int, len as int, start as int, i as int - n as int) == f.view() by {};
}

lemma scaled_next(f: Seq<Secret<u32>>, o: int, c: int, g: Seq<Secret<u32>>)
    requires 0 <= c && c < 256 && 0 <= o && o + 256 <= f.len()
    requires g == f.update(o + c, Secret::new((f[o + c].value() as int * 3303 % 3329) as u32))
    ensures scaled(f, o, c) == scaled(g, o, c + 1)
{}

/// Compute the in-place FIPS 203 Algorithm 10 inverse NTT of the 256-coefficient polynomial at `f[o..o + 256]`.
@constant_time
pub fn intt(f: []mut Secret<u32>, o: usize)
    requires o as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == intt_spec(old(f.view()), o as int)
{
    ghost let g0 = f.view();
    intt_layer(f, o, 2, 64, 127);
    ilayers_next(g0, o as int, 2, 127, f.view());
    ghost let g1 = f.view();
    intt_layer(f, o, 4, 32, 63);
    ilayers_next(g1, o as int, 4, 63, f.view());
    ghost let g2 = f.view();
    intt_layer(f, o, 8, 16, 31);
    ilayers_next(g2, o as int, 8, 31, f.view());
    ghost let g3 = f.view();
    intt_layer(f, o, 16, 8, 15);
    ilayers_next(g3, o as int, 16, 15, f.view());
    ghost let g4 = f.view();
    intt_layer(f, o, 32, 4, 7);
    ilayers_next(g4, o as int, 32, 7, f.view());
    ghost let g5 = f.view();
    intt_layer(f, o, 64, 2, 3);
    ilayers_next(g5, o as int, 64, 3, f.view());
    ghost let g6 = f.view();
    intt_layer(f, o, 128, 1, 1);
    ilayers_next(g6, o as int, 128, 1, f.view());
    assert intt_layers(f.view(), o as int, 256, -1) == f.view() by {};
    ghost let h = f.view();
    let k = Secret::new(3303u32);
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view()) && scaled(f.view(), o as int, c as int) == scaled(
            h,
            o as int,
            0,
        )
    {
        ghost let f0 = f.view();
        let x = mul_q(f[o + c], k);
        reduced_update(f.view(), (o + c) as int, x);
        f[o + c] = x;
        scaled_next(f0, o as int, c as int, f.view());
    }
    assert scaled(f.view(), o as int, 256) == f.view() by {};
}

/// Return the 128 base-multiplication twiddles `zeta^(2 * BitRev7(i) + 1) mod 3329` (FIPS 203 Appendix A).
pub spec fn gammas() [u32; 128] {
    return [
        17,
        3312,
        2761,
        568,
        583,
        2746,
        2649,
        680,
        1637,
        1692,
        723,
        2606,
        2288,
        1041,
        1100,
        2229,
        1409,
        1920,
        2662,
        667,
        3281,
        48,
        233,
        3096,
        756,
        2573,
        2156,
        1173,
        3015,
        314,
        3050,
        279,
        1703,
        1626,
        1651,
        1678,
        2789,
        540,
        1789,
        1540,
        1847,
        1482,
        952,
        2377,
        1461,
        1868,
        2687,
        642,
        939,
        2390,
        2308,
        1021,
        2437,
        892,
        2388,
        941,
        733,
        2596,
        2337,
        992,
        268,
        3061,
        641,
        2688,
        1584,
        1745,
        2298,
        1031,
        2037,
        1292,
        3220,
        109,
        375,
        2954,
        2549,
        780,
        2090,
        1239,
        1645,
        1684,
        1063,
        2266,
        319,
        3010,
        2773,
        556,
        757,
        2572,
        2099,
        1230,
        561,
        2768,
        2466,
        863,
        2594,
        735,
        2804,
        525,
        1092,
        2237,
        403,
        2926,
        1026,
        2303,
        1143,
        2186,
        2150,
        1179,
        2775,
        554,
        886,
        2443,
        1722,
        1607,
        1212,
        2117,
        1874,
        1455,
        1029,
        2300,
        2110,
        1219,
        2935,
        394,
        885,
        2444,
        2154,
        1175,
    ];
}

// Constant-time lookup of the `i`-th ML-KEM base-multiplication factor `17^{2*BitRev7(i)+1} mod 3329`.
@constant_time
const fn gamma(i: usize) Secret<u32>
    requires i < 128
    ensures |z| z.value() == gammas()[i] && z.value() < 3329
{
    let t: [u32; 128] = [
        17u32,
        3312,
        2761,
        568,
        583,
        2746,
        2649,
        680,
        1637,
        1692,
        723,
        2606,
        2288,
        1041,
        1100,
        2229,
        1409,
        1920,
        2662,
        667,
        3281,
        48,
        233,
        3096,
        756,
        2573,
        2156,
        1173,
        3015,
        314,
        3050,
        279,
        1703,
        1626,
        1651,
        1678,
        2789,
        540,
        1789,
        1540,
        1847,
        1482,
        952,
        2377,
        1461,
        1868,
        2687,
        642,
        939,
        2390,
        2308,
        1021,
        2437,
        892,
        2388,
        941,
        733,
        2596,
        2337,
        992,
        268,
        3061,
        641,
        2688,
        1584,
        1745,
        2298,
        1031,
        2037,
        1292,
        3220,
        109,
        375,
        2954,
        2549,
        780,
        2090,
        1239,
        1645,
        1684,
        1063,
        2266,
        319,
        3010,
        2773,
        556,
        757,
        2572,
        2099,
        1230,
        561,
        2768,
        2466,
        863,
        2594,
        735,
        2804,
        525,
        1092,
        2237,
        403,
        2926,
        1026,
        2303,
        1143,
        2186,
        2150,
        1179,
        2775,
        554,
        886,
        2443,
        1722,
        1607,
        1212,
        2117,
        1874,
        1455,
        1029,
        2300,
        2110,
        1219,
        2935,
        394,
        885,
        2444,
        2154,
        1175,
    ];
    assert t == gammas() by {};
    return Secret::new(t[i]);
}

pub(module) spec fn macc(
    acc: Seq<Secret<u32>>,
    ao: int,
    a: Seq<Secret<u32>>,
    af: int,
    s: Seq<Secret<u32>>,
    so: int,
    p: int,
) Seq<Secret<u32>>
    decreases 128 - p
{
    return if p >= 128 || p < 0 || ao < 0 || ao + 256 > acc.len() || af < 0 || af + 256 > a.len() || so < 0 || so + 256 > s.len() {
        acc
    } else {
        macc(
            acc.update(
                ao + 2 * p,
                Secret::new(
                    ((acc[ao + 2 * p].value() as int + (a[af + 2 * p].value() as int * s[so + 2 * p].value() as int + a[af + 2 * p + 1].value() as int * s[so + 2 * p + 1].value() as int % 3329 * gammas()[p as usize] as int) % 3329) % 3329) as u32,
                ),
            ).update(
                ao + 2 * p + 1,
                Secret::new(
                    ((acc[ao + 2 * p + 1].value() as int + (a[af + 2 * p].value() as int * s[so + 2 * p + 1].value() as int + a[af + 2 * p + 1].value() as int * s[so + 2 * p].value() as int) % 3329) % 3329) as u32,
                ),
            ),
            ao,
            a,
            af,
            s,
            so,
            p + 1,
        )
    };
}

lemma macc_next(
    acc: Seq<Secret<u32>>,
    ao: int,
    a: Seq<Secret<u32>>,
    af: int,
    s: Seq<Secret<u32>>,
    so: int,
    p: int,
    g: Seq<Secret<u32>>,
)
    requires 0 <= p && p < 128 && 0 <= ao && ao + 256 <= acc.len() && 0 <= af && af + 256 <= a.len() && 0 <= so && so + 256 <= s.len()
    requires g == acc.update(
        ao + 2 * p,
        Secret::new(
            ((acc[ao + 2 * p].value() as int + (a[af + 2 * p].value() as int * s[so + 2 * p].value() as int + a[af + 2 * p + 1].value() as int * s[so + 2 * p + 1].value() as int % 3329 * gammas()[p as usize] as int) % 3329) % 3329) as u32,
        ),
    ).update(
        ao + 2 * p + 1,
        Secret::new(
            ((acc[ao + 2 * p + 1].value() as int + (a[af + 2 * p].value() as int * s[so + 2 * p + 1].value() as int + a[af + 2 * p + 1].value() as int * s[so + 2 * p].value() as int) % 3329) % 3329) as u32,
        ),
    )
    ensures macc(acc, ao, a, af, s, so, p) == macc(g, ao, a, af, s, so, p + 1)
{}

@constant_time
const fn mul_small(x: Secret<u64>, y: Secret<u64>) Secret<u64>
    requires x.value() < 3329 && y.value() < 3329
    ensures |r| r.value() as int == x.value() as int * y.value() as int && r.value() < 11082241
{
    return x * y;
}

@constant_time
const fn add_small(x: Secret<u64>, y: Secret<u64>) Secret<u64>
    requires x.value() < 0x2000000 && y.value() < 0x2000000
    ensures |r| r.value() as int == x.value() as int + y.value() as int && r.value() < 0x4000000
{
    return x + y;
}

@constant_time
fn base_mul(a0: Secret<u32>, a1: Secret<u32>, b0: Secret<u32>, b1: Secret<u32>, g: Secret<u32>) [Secret<u32>; 2]
    requires a0.value() < 3329 && a1.value() < 3329 && b0.value() < 3329 && b1.value() < 3329 && g.value() < 3329
    ensures |r| r[0].value() < 3329 && r[1].value() < 3329
    ensures |r| r[0].value() as int == (a0.value() as int * b0.value() as int + a1.value() as int * b1.value() as int % 3329 * g.value() as int) % 3329
    ensures |r| r[1].value() as int == (a0.value() as int * b1.value() as int + a1.value() as int * b0.value() as int) % 3329
{
    let (x0, x1, y0, y1) = (a0.cast::<u64>(), a1.cast::<u64>(), b0.cast::<u64>(), b1.cast::<u64>());
    let t = reduce(mul_small(x1, y1)).cast::<u64>();
    return [
        reduce(add_small(mul_small(x0, y0), mul_small(t, g.cast::<u64>()))),
        reduce(add_small(mul_small(x0, y1), mul_small(x1, y0))),
    ];
}

@constant_time
fn pair_step(
    x0: Secret<u32>,
    x1: Secret<u32>,
    a0: Secret<u32>,
    a1: Secret<u32>,
    b0: Secret<u32>,
    b1: Secret<u32>,
    g: Secret<u32>,
) [Secret<u32>; 2]
    requires x0.value() < 3329 && x1.value() < 3329 && a0.value() < 3329 && a1.value() < 3329 && b0.value() < 3329 && b1.value() < 3329 && g.value() < 3329
    ensures |r| r[0].value() < 3329 && r[1].value() < 3329
    ensures |r| r[0].value() == ((x0.value() as int + (a0.value() as int * b0.value() as int + a1.value() as int * b1.value() as int % 3329 * g.value() as int) % 3329) % 3329) as u32
    ensures |r| r[1].value() == ((x1.value() as int + (a0.value() as int * b1.value() as int + a1.value() as int * b0.value() as int) % 3329) % 3329) as u32
{
    let c = base_mul(a0, a1, b0, b1, g);
    let r0 = add_q(x0, c[0]);
    let r1 = add_q(x1, c[1]);
    arith::mul_nonneg(a0.value() as int, b0.value() as int);
    arith::mul_nonneg(a1.value() as int * b1.value() as int % 3329, g.value() as int);
    arith::mul_nonneg(a0.value() as int, b1.value() as int);
    arith::mul_nonneg(a1.value() as int, b0.value() as int);
    cast_q(
        r0,
        x0.value() as int + (a0.value() as int * b0.value() as int + a1.value() as int * b1.value() as int % 3329 * g.value() as int) % 3329,
    );
    cast_q(
        r1,
        x1.value() as int + (a0.value() as int * b1.value() as int + a1.value() as int * b0.value() as int) % 3329,
    );
    return [r0, r1];
}

@constant_time
pub(module) fn mul_acc(acc: []mut Secret<u32>, ao: usize, a: []Secret<u32>, af: usize, s: []Secret<u32>, so: usize)
    requires ao as int + 256 <= acc.len() as int && af as int + 256 <= a.len() as int && so as int + 256 <= s.len() as int
    requires reduced(acc.view()) && reduced(a.view()) && reduced(s.view())
    ensures acc.len() == old(acc.len()) && reduced(acc.view())
    ensures acc.view() == macc(old(acc.view()), ao as int, a.view(), af as int, s.view(), so as int, 0)
{
    for p in 0usize..128
        invariant acc.len() == old(acc.len()) && reduced(acc.view())
        invariant macc(acc.view(), ao as int, a.view(), af as int, s.view(), so as int, p as int) == macc(
            old(acc.view()),
            ao as int,
            a.view(),
            af as int,
            s.view(),
            so as int,
            0,
        )
    {
        ghost let f0 = acc.view();
        let r = pair_step(
            acc[ao + 2 * p],
            acc[ao + 2 * p + 1],
            a[af + 2 * p],
            a[af + 2 * p + 1],
            s[so + 2 * p],
            s[so + 2 * p + 1],
            gamma(p),
        );
        let x0 = r[0];
        let x1 = r[1];
        reduced_update(acc.view(), (ao + 2 * p) as int, x0);
        acc[ao + 2 * p] = x0;
        reduced_update(acc.view(), (ao + 2 * p + 1) as int, x1);
        acc[ao + 2 * p + 1] = x1;
        macc_next(f0, ao as int, a.view(), af as int, s.view(), so as int, p as int, acc.view());
    }
    assert macc(acc.view(), ao as int, a.view(), af as int, s.view(), so as int, 128) == acc.view() by {};
}

pub(module) spec fn padd(f: Seq<Secret<u32>>, fo: int, g: Seq<Secret<u32>>, go: int, neg: bool, c: int) Seq<Secret<u32>>
    decreases 256 - c
{
    return if c >= 256 || c < 0 || fo < 0 || fo + 256 > f.len() || go < 0 || go + 256 > g.len() {
        f
    } else if neg {
        padd(
            f.update(fo + c, Secret::new(((f[fo + c].value() as int + 3329 - g[go + c].value() as int) % 3329) as u32)),
            fo,
            g,
            go,
            neg,
            c + 1,
        )
    } else {
        padd(
            f.update(fo + c, Secret::new(((f[fo + c].value() as int + g[go + c].value() as int) % 3329) as u32)),
            fo,
            g,
            go,
            neg,
            c + 1,
        )
    };
}

lemma padd_next(
    f: Seq<Secret<u32>>,
    fo: int,
    g: Seq<Secret<u32>>,
    go: int,
    neg: bool,
    c: int,
    x: Secret<u32>,
    h: Seq<Secret<u32>>,
)
    requires 0 <= c && c < 256 && 0 <= fo && fo + 256 <= f.len() && 0 <= go && go + 256 <= g.len()
    requires neg ==> x.value() == ((f[fo + c].value() as int + 3329 - g[go + c].value() as int) % 3329) as u32
    requires !neg ==> x.value() == ((f[fo + c].value() as int + g[go + c].value() as int) % 3329) as u32
    requires h == f.update(fo + c, x)
    ensures padd(f, fo, g, go, neg, c) == padd(h, fo, g, go, neg, c + 1)
{}

@constant_time
pub(module) fn poly_add(f: []mut Secret<u32>, fo: usize, g: []Secret<u32>, go: usize, neg: bool)
    requires fo as int + 256 <= f.len() as int && go as int + 256 <= g.len() as int && reduced(f.view()) && reduced(
        g.view(),
    )
    ensures f.len() == old(f.len()) && reduced(f.view())
    ensures f.view() == padd(old(f.view()), fo as int, g.view(), go as int, neg, 0)
{
    for c in 0usize..256
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant padd(f.view(), fo as int, g.view(), go as int, neg, c as int) == padd(
            old(f.view()),
            fo as int,
            g.view(),
            go as int,
            neg,
            0,
        )
    {
        ghost let f0 = f.view();
        let (a, b) = (f[fo + c], g[go + c]);
        let x = if neg {
            sub_q(a, b)
        } else {
            add_q(a, b)
        };
        if neg {
            cast_q(x, a.value() as int + 3329 - b.value() as int);
        } else {
            cast_q(x, a.value() as int + b.value() as int);
        }
        reduced_update(f.view(), (fo + c) as int, x);
        f[fo + c] = x;
        padd_next(f0, fo as int, g.view(), go as int, neg, c as int, x, f.view());
    }
    assert padd(f.view(), fo as int, g.view(), go as int, neg, 256) == f.view() by {};
}
