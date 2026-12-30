// ML-KEM sampling, K-PKE, and FIPS 203 keygen/encaps/decaps.
import std::crypto::mlkem::core as *;
import std::crypto::mlkem::codec as *;
import std::crypto::secret as *;
import std::crypto::sha3;
import std::spec::seq as *;
import std::spec::arith;
import std::platform::entropy;

spec fn ntt_vec(f: Seq<Secret<u32>>, k: int, inv: bool, i: int) Seq<Secret<u32>>
    decreases k - i
{
    return if i >= k || i < 0 {
        f
    } else if inv {
        ntt_vec(intt_spec(f, 256 * i), k, inv, i + 1)
    } else {
        ntt_vec(ntt_spec(f, 256 * i), k, inv, i + 1)
    };
}

lemma ntt_vec_next(f: Seq<Secret<u32>>, k: int, inv: bool, i: int, g: Seq<Secret<u32>>)
    requires 0 <= i && i < k
    requires inv ==> g == intt_spec(f, 256 * i)
    requires !inv ==> g == ntt_spec(f, 256 * i)
    ensures ntt_vec(f, k, inv, i) == ntt_vec(g, k, inv, i + 1)
{}

@constant_time
fn ntt_all(f: []mut Secret<u32>, k: usize, inv: bool)
    requires 1 <= k && k <= 4 && f.len() as int == 256 * k as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == ntt_vec(old(f.view()), k as int, inv, 0)
{
    for i in 0..k
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant ntt_vec(f.view(), k as int, inv, i as int) == ntt_vec(old(f.view()), k as int, inv, 0)
    {
        ghost let f0 = f.view();
        if inv {
            intt(f, 256 * i);
        } else {
            ntt(f, 256 * i);
        }
        ntt_vec_next(f0, k as int, inv, i as int, f.view());
    }
}

spec fn vadd(f: Seq<Secret<u32>>, g: Seq<Secret<u32>>, k: int, neg: bool, i: int) Seq<Secret<u32>>
    decreases k - i
{
    return if i >= k || i < 0 {
        f
    } else {
        vadd(padd(f, 256 * i, g, 256 * i, neg, 0), g, k, neg, i + 1)
    };
}

lemma vadd_next(f: Seq<Secret<u32>>, g: Seq<Secret<u32>>, k: int, neg: bool, i: int, h: Seq<Secret<u32>>)
    requires 0 <= i && i < k && h == padd(f, 256 * i, g, 256 * i, neg, 0)
    ensures vadd(f, g, k, neg, i) == vadd(h, g, k, neg, i + 1)
{}

@constant_time
fn vec_add(f: []mut Secret<u32>, g: []Secret<u32>, k: usize, neg: bool)
    requires 1 <= k && k <= 4 && f.len() as int == 256 * k as int && g.len() as int == 256 * k as int && reduced(
        f.view(),
    ) && reduced(g.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == vadd(old(f.view()), g.view(), k as int, neg, 0)
{
    for i in 0..k
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant vadd(f.view(), g.view(), k as int, neg, i as int) == vadd(old(f.view()), g.view(), k as int, neg, 0)
    {
        ghost let f0 = f.view();
        poly_add(f, 256 * i, g, 256 * i, neg);
        vadd_next(f0, g.view(), k as int, neg, i as int, f.view());
    }
}

spec fn ent(k: int, i: int, j: int, tr: bool) int {
    return if tr {
        j * k + i
    } else {
        i * k + j
    };
}

lemma ent_in(k: int, i: int, j: int, tr: bool)
    requires 1 <= k && k <= 4 && 0 <= i && i < k && 0 <= j && j < k
    ensures 0 <= ent(k, i, j, tr) && ent(k, i, j, tr) + 1 <= k * k
{
    arith::mul_le(j + 1, k, k);
    arith::mul_le(i + 1, k, k);
    arith::mul_nonneg(i, k);
    arith::mul_nonneg(j, k);
}

spec fn row(t: Seq<Secret<u32>>, to: int, a: Seq<Secret<u32>>, s: Seq<Secret<u32>>, k: int, i: int, tr: bool, j: int) Seq<
    Secret<u32>
>
    decreases k - j
{
    return if j >= k || j < 0 {
        t
    } else {
        row(macc(t, to, a, 256 * ent(k, i, j, tr), s, 256 * j, 0), to, a, s, k, i, tr, j + 1)
    };
}

lemma row_next(
    t: Seq<Secret<u32>>,
    to: int,
    a: Seq<Secret<u32>>,
    s: Seq<Secret<u32>>,
    k: int,
    i: int,
    tr: bool,
    j: int,
    h: Seq<Secret<u32>>,
)
    requires 0 <= j && j < k && h == macc(t, to, a, 256 * ent(k, i, j, tr), s, 256 * j, 0)
    ensures row(t, to, a, s, k, i, tr, j) == row(h, to, a, s, k, i, tr, j + 1)
{}

@constant_time
fn mat_row(t: []mut Secret<u32>, to: usize, a: []Secret<u32>, s: []Secret<u32>, k: usize, i: usize, tr: bool)
    requires 1 <= k && k <= 4 && i < k && to as int + 256 <= t.len() as int
    requires a.len() as int == 256 * k as int * k as int && s.len() as int == 256 * k as int
    requires reduced(t.view()) && reduced(a.view()) && reduced(s.view())
    ensures t.len() == old(t.len()) && reduced(t.view()) && t.view() == row(
        old(t.view()),
        to as int,
        a.view(),
        s.view(),
        k as int,
        i as int,
        tr,
        0,
    )
{
    for j in 0..k
        invariant t.len() == old(t.len()) && reduced(t.view())
        invariant row(t.view(), to as int, a.view(), s.view(), k as int, i as int, tr, j as int) == row(
            old(t.view()),
            to as int,
            a.view(),
            s.view(),
            k as int,
            i as int,
            tr,
            0,
        )
    {
        ent_in(k as int, i as int, j as int, tr);
        let e = if tr {
            j * k + i
        } else {
            i * k + j
        };
        assert e as int == ent(k as int, i as int, j as int, tr) by {};
        arith::mul_le(e as int + 1, k as int * k as int, 256);
        ghost let t0 = t.view();
        mul_acc(t, to, a, 256 * e, s, 256 * j);
        row_next(t0, to as int, a.view(), s.view(), k as int, i as int, tr, j as int, t.view());
    }
}

spec fn rows(t: Seq<Secret<u32>>, a: Seq<Secret<u32>>, s: Seq<Secret<u32>>, k: int, tr: bool, i: int) Seq<Secret<u32>>
    decreases k - i
{
    return if i >= k || i < 0 {
        t
    } else {
        rows(row(t, 256 * i, a, s, k, i, tr, 0), a, s, k, tr, i + 1)
    };
}

lemma rows_next(
    t: Seq<Secret<u32>>,
    a: Seq<Secret<u32>>,
    s: Seq<Secret<u32>>,
    k: int,
    tr: bool,
    i: int,
    h: Seq<Secret<u32>>,
)
    requires 0 <= i && i < k && h == row(t, 256 * i, a, s, k, i, tr, 0)
    ensures rows(t, a, s, k, tr, i) == rows(h, a, s, k, tr, i + 1)
{}

@constant_time
fn mat_mul(t: []mut Secret<u32>, a: []Secret<u32>, s: []Secret<u32>, k: usize, tr: bool)
    requires 1 <= k && k <= 4 && t.len() as int == 256 * k as int
    requires a.len() as int == 256 * k as int * k as int && s.len() as int == 256 * k as int
    requires reduced(t.view()) && reduced(a.view()) && reduced(s.view())
    ensures t.len() == old(t.len()) && reduced(t.view()) && t.view() == rows(
        old(t.view()),
        a.view(),
        s.view(),
        k as int,
        tr,
        0,
    )
{
    for i in 0..k
        invariant t.len() == old(t.len()) && reduced(t.view())
        invariant rows(t.view(), a.view(), s.view(), k as int, tr, i as int) == rows(
            old(t.view()),
            a.view(),
            s.view(),
            k as int,
            tr,
            0,
        )
    {
        ghost let t0 = t.view();
        mat_row(t, 256 * i, a, s, k, i, tr);
        rows_next(t0, a.view(), s.view(), k as int, tr, i as int, t.view());
    }
}

spec fn enc_vec(out: Seq<Secret<u8>>, oo: int, f: Seq<Secret<u32>>, k: int, i: int) Seq<Secret<u8>>
    decreases k - i
{
    return if i >= k || i < 0 {
        out
    } else {
        enc_vec(encoded(out, oo + 384 * i, f, 256 * i, 12, 0), oo, f, k, i + 1)
    };
}

lemma enc_vec_next(out: Seq<Secret<u8>>, oo: int, f: Seq<Secret<u32>>, k: int, i: int, h: Seq<Secret<u8>>)
    requires 0 <= i && i < k && h == encoded(out, oo + 384 * i, f, 256 * i, 12, 0)
    ensures enc_vec(out, oo, f, k, i) == enc_vec(h, oo, f, k, i + 1)
{}

@constant_time
fn encode_vec(out: []mut Secret<u8>, oo: usize, f: []Secret<u32>, k: usize)
    requires 1 <= k && k <= 4 && f.len() as int == 256 * k as int && oo as int + 384 * k as int <= out.len() as int
    ensures out.len() == old(out.len()) && out.view() == enc_vec(old(out.view()), oo as int, f.view(), k as int, 0)
{
    for i in 0..k
        invariant out.len() == old(out.len())
        invariant enc_vec(out.view(), oo as int, f.view(), k as int, i as int) == enc_vec(
            old(out.view()),
            oo as int,
            f.view(),
            k as int,
            0,
        )
    {
        ghost let o0 = out.view();
        encode12(out, oo + 384 * i, f, 256 * i);
        enc_vec_next(o0, oo as int, f.view(), k as int, i as int, out.view());
    }
}

spec fn zeros32(n: int) Seq<Secret<u32>>
    decreases n
{
    return if n <= 0 {
        Seq::<Secret<u32>>::empty()
    } else {
        zeros32(n - 1).push(Secret::new(0u32))
    };
}

spec fn zeros8(n: int) Seq<Secret<u8>>
    decreases n
{
    return if n <= 0 {
        Seq::<Secret<u8>>::empty()
    } else {
        zeros8(n - 1).push(Secret::new(0u8))
    };
}

lemma reduced_push(s: Seq<Secret<u32>>, x: Secret<u32>)
    requires reduced(s) && x.value() < 3329
    ensures reduced(s.push(x)) && s.push(x).len() == s.len() + 1
{}

fn new_polys(n: usize) Vector<Secret<u32>>
    requires n as int <= isize::MAX as int / 4
    ensures |v| v.len() == n && v.view() == zeros32(n as int) && reduced(v.view())
{
    let mut v = Vector::<Secret<u32>>::with_capacity(n);
    for i in 0..n
        invariant v.len() == i && v.view() == zeros32(i as int) && reduced(v.view())
    {
        reduced_push(v.view(), Secret::new(0u32));
        v.push(Secret::new(0u32));
    }
    return v;
}

fn new_bytes(n: usize) Vector<Secret<u8>>
    requires n as int <= isize::MAX as int
    ensures |v| v.len() == n && v.view() == zeros8(n as int)
{
    let mut v = Vector::<Secret<u8>>::with_capacity(n);
    for i in 0..n
        invariant v.len() == i && v.view() == zeros8(i as int)
    {
        v.push(Secret::new(0u8));
    }
    return v;
}

lemma take_next(s: Seq<Secret<u8>>, j: int)
    requires 0 <= j && j < s.len()
    ensures s.take(j + 1) == s.take(j).push(s[j])
{}

fn with_byte(src: []Secret<u8>, n: Secret<u8>) Vector<Secret<u8>>
    requires src.len() as int < isize::MAX as int
    ensures |v| v.view() == src.view().push(n) && v.len() == src.len() + 1
{
    let mut v = Vector::<Secret<u8>>::with_capacity(src.len() + 1);
    for j in 0..src.len()
        invariant v.view() == src.view().take(j as int) && v.len() == j
    {
        take_next(src.view(), j as int);
        v.push(src[j]);
    }
    assert src.view().take(src.len() as int) == src.view() by {};
    v.push(n);
    return v;
}

spec fn copied(out: Seq<Secret<u8>>, oo: int, src: Seq<Secret<u8>>, c: int) Seq<Secret<u8>>
    decreases src.len() - c
{
    return if c >= src.len() || c < 0 || oo < 0 || oo + src.len() > out.len() {
        out
    } else {
        copied(out.update(oo + c, src[c]), oo, src, c + 1)
    };
}

fn copy_bytes(out: []mut Secret<u8>, oo: usize, src: []Secret<u8>)
    requires oo as int + src.len() as int <= out.len() as int
    ensures out.len() == old(out.len()) && out.view() == copied(old(out.view()), oo as int, src.view(), 0)
{
    for c in 0..src.len()
        invariant out.len() == old(out.len()) && copied(out.view(), oo as int, src.view(), c as int) == copied(
            old(out.view()),
            oo as int,
            src.view(),
            0,
        )
    {
        ghost let o0 = out.view();
        out[oo + c] = src[c];
        assert copied(o0, oo as int, src.view(), c as int) == copied(out.view(), oo as int, src.view(), c as int + 1) by {};
    }
    assert copied(out.view(), oo as int, src.view(), src.len() as int) == out.view() by {};
}

spec fn out_seq(m: Seq<Secret<u8>>, rate: int, ds: u8, lo: int, n: int) Seq<Secret<u8>>
    decreases n
{
    return if n <= 0 {
        Seq::<Secret<u8>>::empty()
    } else {
        out_seq(m, rate, ds, lo, n - 1).push(Secret::new(sha3::output(m, rate, ds, lo + n - 1)))
    };
}

lemma out_seq_next(m: Seq<Secret<u8>>, rate: int, ds: u8, lo: int, n: int)
    requires n >= 0
    ensures out_seq(m, rate, ds, lo, n + 1) == out_seq(m, rate, ds, lo, n).push(
        Secret::new(sha3::output(m, rate, ds, lo + n)),
    )
{}

lemma out_seq_len(m: Seq<Secret<u8>>, rate: int, ds: u8, lo: int, n: int)
    requires n >= 0
    ensures out_seq(m, rate, ds, lo, n).len() == n
    decreases n
{
    if n > 0 {
        out_seq_len(m, rate, ds, lo, n - 1);
        out_seq_next(m, rate, ds, lo, n - 1);
    }
}

// Extracts bytes `0..32` of SHA3-512 output `g` into a secret vector with element-wise proof links
// to `out_seq(m, 72, 6, 0, 32)` for FIPS 203 `G(m)` split into `(K_bar, r)`.
@constant_time
fn g_part0(g: [Secret<u8>; 64], m: []Secret<u8>) Vector<Secret<u8>>
    requires sha3::values64(g) == sha3::sha3_512_digest(m.view())
    ensures |v| v.len() == 32 && v.view() == out_seq(m.view(), 72, 6, 0, 32)
{
    let mut v = Vector::<Secret<u8>>::with_capacity(32);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 0) by {};
    assert g[0].value() == sha3::output(m.view(), 72, 6, 0) by {};
    out_seq_next(m.view(), 72, 6, 0, 0);
    v.push(g[0]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 1) by {};
    assert g[1].value() == sha3::output(m.view(), 72, 6, 1) by {};
    out_seq_next(m.view(), 72, 6, 0, 1);
    v.push(g[1]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 2) by {};
    assert g[2].value() == sha3::output(m.view(), 72, 6, 2) by {};
    out_seq_next(m.view(), 72, 6, 0, 2);
    v.push(g[2]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 3) by {};
    assert g[3].value() == sha3::output(m.view(), 72, 6, 3) by {};
    out_seq_next(m.view(), 72, 6, 0, 3);
    v.push(g[3]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 4) by {};
    assert g[4].value() == sha3::output(m.view(), 72, 6, 4) by {};
    out_seq_next(m.view(), 72, 6, 0, 4);
    v.push(g[4]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 5) by {};
    assert g[5].value() == sha3::output(m.view(), 72, 6, 5) by {};
    out_seq_next(m.view(), 72, 6, 0, 5);
    v.push(g[5]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 6) by {};
    assert g[6].value() == sha3::output(m.view(), 72, 6, 6) by {};
    out_seq_next(m.view(), 72, 6, 0, 6);
    v.push(g[6]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 7) by {};
    assert g[7].value() == sha3::output(m.view(), 72, 6, 7) by {};
    out_seq_next(m.view(), 72, 6, 0, 7);
    v.push(g[7]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 8) by {};
    assert g[8].value() == sha3::output(m.view(), 72, 6, 8) by {};
    out_seq_next(m.view(), 72, 6, 0, 8);
    v.push(g[8]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 9) by {};
    assert g[9].value() == sha3::output(m.view(), 72, 6, 9) by {};
    out_seq_next(m.view(), 72, 6, 0, 9);
    v.push(g[9]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 10) by {};
    assert g[10].value() == sha3::output(m.view(), 72, 6, 10) by {};
    out_seq_next(m.view(), 72, 6, 0, 10);
    v.push(g[10]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 11) by {};
    assert g[11].value() == sha3::output(m.view(), 72, 6, 11) by {};
    out_seq_next(m.view(), 72, 6, 0, 11);
    v.push(g[11]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 12) by {};
    assert g[12].value() == sha3::output(m.view(), 72, 6, 12) by {};
    out_seq_next(m.view(), 72, 6, 0, 12);
    v.push(g[12]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 13) by {};
    assert g[13].value() == sha3::output(m.view(), 72, 6, 13) by {};
    out_seq_next(m.view(), 72, 6, 0, 13);
    v.push(g[13]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 14) by {};
    assert g[14].value() == sha3::output(m.view(), 72, 6, 14) by {};
    out_seq_next(m.view(), 72, 6, 0, 14);
    v.push(g[14]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 15) by {};
    assert g[15].value() == sha3::output(m.view(), 72, 6, 15) by {};
    out_seq_next(m.view(), 72, 6, 0, 15);
    v.push(g[15]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 16) by {};
    assert g[16].value() == sha3::output(m.view(), 72, 6, 16) by {};
    out_seq_next(m.view(), 72, 6, 0, 16);
    v.push(g[16]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 17) by {};
    assert g[17].value() == sha3::output(m.view(), 72, 6, 17) by {};
    out_seq_next(m.view(), 72, 6, 0, 17);
    v.push(g[17]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 18) by {};
    assert g[18].value() == sha3::output(m.view(), 72, 6, 18) by {};
    out_seq_next(m.view(), 72, 6, 0, 18);
    v.push(g[18]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 19) by {};
    assert g[19].value() == sha3::output(m.view(), 72, 6, 19) by {};
    out_seq_next(m.view(), 72, 6, 0, 19);
    v.push(g[19]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 20) by {};
    assert g[20].value() == sha3::output(m.view(), 72, 6, 20) by {};
    out_seq_next(m.view(), 72, 6, 0, 20);
    v.push(g[20]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 21) by {};
    assert g[21].value() == sha3::output(m.view(), 72, 6, 21) by {};
    out_seq_next(m.view(), 72, 6, 0, 21);
    v.push(g[21]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 22) by {};
    assert g[22].value() == sha3::output(m.view(), 72, 6, 22) by {};
    out_seq_next(m.view(), 72, 6, 0, 22);
    v.push(g[22]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 23) by {};
    assert g[23].value() == sha3::output(m.view(), 72, 6, 23) by {};
    out_seq_next(m.view(), 72, 6, 0, 23);
    v.push(g[23]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 24) by {};
    assert g[24].value() == sha3::output(m.view(), 72, 6, 24) by {};
    out_seq_next(m.view(), 72, 6, 0, 24);
    v.push(g[24]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 25) by {};
    assert g[25].value() == sha3::output(m.view(), 72, 6, 25) by {};
    out_seq_next(m.view(), 72, 6, 0, 25);
    v.push(g[25]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 26) by {};
    assert g[26].value() == sha3::output(m.view(), 72, 6, 26) by {};
    out_seq_next(m.view(), 72, 6, 0, 26);
    v.push(g[26]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 27) by {};
    assert g[27].value() == sha3::output(m.view(), 72, 6, 27) by {};
    out_seq_next(m.view(), 72, 6, 0, 27);
    v.push(g[27]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 28) by {};
    assert g[28].value() == sha3::output(m.view(), 72, 6, 28) by {};
    out_seq_next(m.view(), 72, 6, 0, 28);
    v.push(g[28]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 29) by {};
    assert g[29].value() == sha3::output(m.view(), 72, 6, 29) by {};
    out_seq_next(m.view(), 72, 6, 0, 29);
    v.push(g[29]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 30) by {};
    assert g[30].value() == sha3::output(m.view(), 72, 6, 30) by {};
    out_seq_next(m.view(), 72, 6, 0, 30);
    v.push(g[30]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 31) by {};
    assert g[31].value() == sha3::output(m.view(), 72, 6, 31) by {};
    out_seq_next(m.view(), 72, 6, 0, 31);
    v.push(g[31]);
    assert v.view() == out_seq(m.view(), 72, 6, 0, 32) by {};
    out_seq_len(m.view(), 72, 6, 0, 32);
    return v;
}

// Extracts bytes `32..64` of SHA3-512 output `g` into a secret vector with element-wise proof links
// to `out_seq(m, 72, 6, 32, 32)` for FIPS 203 `G(m)` split into `(K_bar, r)`.
@constant_time
fn g_part32(g: [Secret<u8>; 64], m: []Secret<u8>) Vector<Secret<u8>>
    requires sha3::values64(g) == sha3::sha3_512_digest(m.view())
    ensures |v| v.len() == 32 && v.view() == out_seq(m.view(), 72, 6, 32, 32)
{
    let mut v = Vector::<Secret<u8>>::with_capacity(32);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 0) by {};
    assert g[32].value() == sha3::output(m.view(), 72, 6, 32) by {};
    out_seq_next(m.view(), 72, 6, 32, 0);
    v.push(g[32]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 1) by {};
    assert g[33].value() == sha3::output(m.view(), 72, 6, 33) by {};
    out_seq_next(m.view(), 72, 6, 32, 1);
    v.push(g[33]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 2) by {};
    assert g[34].value() == sha3::output(m.view(), 72, 6, 34) by {};
    out_seq_next(m.view(), 72, 6, 32, 2);
    v.push(g[34]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 3) by {};
    assert g[35].value() == sha3::output(m.view(), 72, 6, 35) by {};
    out_seq_next(m.view(), 72, 6, 32, 3);
    v.push(g[35]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 4) by {};
    assert g[36].value() == sha3::output(m.view(), 72, 6, 36) by {};
    out_seq_next(m.view(), 72, 6, 32, 4);
    v.push(g[36]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 5) by {};
    assert g[37].value() == sha3::output(m.view(), 72, 6, 37) by {};
    out_seq_next(m.view(), 72, 6, 32, 5);
    v.push(g[37]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 6) by {};
    assert g[38].value() == sha3::output(m.view(), 72, 6, 38) by {};
    out_seq_next(m.view(), 72, 6, 32, 6);
    v.push(g[38]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 7) by {};
    assert g[39].value() == sha3::output(m.view(), 72, 6, 39) by {};
    out_seq_next(m.view(), 72, 6, 32, 7);
    v.push(g[39]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 8) by {};
    assert g[40].value() == sha3::output(m.view(), 72, 6, 40) by {};
    out_seq_next(m.view(), 72, 6, 32, 8);
    v.push(g[40]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 9) by {};
    assert g[41].value() == sha3::output(m.view(), 72, 6, 41) by {};
    out_seq_next(m.view(), 72, 6, 32, 9);
    v.push(g[41]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 10) by {};
    assert g[42].value() == sha3::output(m.view(), 72, 6, 42) by {};
    out_seq_next(m.view(), 72, 6, 32, 10);
    v.push(g[42]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 11) by {};
    assert g[43].value() == sha3::output(m.view(), 72, 6, 43) by {};
    out_seq_next(m.view(), 72, 6, 32, 11);
    v.push(g[43]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 12) by {};
    assert g[44].value() == sha3::output(m.view(), 72, 6, 44) by {};
    out_seq_next(m.view(), 72, 6, 32, 12);
    v.push(g[44]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 13) by {};
    assert g[45].value() == sha3::output(m.view(), 72, 6, 45) by {};
    out_seq_next(m.view(), 72, 6, 32, 13);
    v.push(g[45]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 14) by {};
    assert g[46].value() == sha3::output(m.view(), 72, 6, 46) by {};
    out_seq_next(m.view(), 72, 6, 32, 14);
    v.push(g[46]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 15) by {};
    assert g[47].value() == sha3::output(m.view(), 72, 6, 47) by {};
    out_seq_next(m.view(), 72, 6, 32, 15);
    v.push(g[47]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 16) by {};
    assert g[48].value() == sha3::output(m.view(), 72, 6, 48) by {};
    out_seq_next(m.view(), 72, 6, 32, 16);
    v.push(g[48]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 17) by {};
    assert g[49].value() == sha3::output(m.view(), 72, 6, 49) by {};
    out_seq_next(m.view(), 72, 6, 32, 17);
    v.push(g[49]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 18) by {};
    assert g[50].value() == sha3::output(m.view(), 72, 6, 50) by {};
    out_seq_next(m.view(), 72, 6, 32, 18);
    v.push(g[50]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 19) by {};
    assert g[51].value() == sha3::output(m.view(), 72, 6, 51) by {};
    out_seq_next(m.view(), 72, 6, 32, 19);
    v.push(g[51]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 20) by {};
    assert g[52].value() == sha3::output(m.view(), 72, 6, 52) by {};
    out_seq_next(m.view(), 72, 6, 32, 20);
    v.push(g[52]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 21) by {};
    assert g[53].value() == sha3::output(m.view(), 72, 6, 53) by {};
    out_seq_next(m.view(), 72, 6, 32, 21);
    v.push(g[53]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 22) by {};
    assert g[54].value() == sha3::output(m.view(), 72, 6, 54) by {};
    out_seq_next(m.view(), 72, 6, 32, 22);
    v.push(g[54]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 23) by {};
    assert g[55].value() == sha3::output(m.view(), 72, 6, 55) by {};
    out_seq_next(m.view(), 72, 6, 32, 23);
    v.push(g[55]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 24) by {};
    assert g[56].value() == sha3::output(m.view(), 72, 6, 56) by {};
    out_seq_next(m.view(), 72, 6, 32, 24);
    v.push(g[56]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 25) by {};
    assert g[57].value() == sha3::output(m.view(), 72, 6, 57) by {};
    out_seq_next(m.view(), 72, 6, 32, 25);
    v.push(g[57]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 26) by {};
    assert g[58].value() == sha3::output(m.view(), 72, 6, 58) by {};
    out_seq_next(m.view(), 72, 6, 32, 26);
    v.push(g[58]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 27) by {};
    assert g[59].value() == sha3::output(m.view(), 72, 6, 59) by {};
    out_seq_next(m.view(), 72, 6, 32, 27);
    v.push(g[59]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 28) by {};
    assert g[60].value() == sha3::output(m.view(), 72, 6, 60) by {};
    out_seq_next(m.view(), 72, 6, 32, 28);
    v.push(g[60]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 29) by {};
    assert g[61].value() == sha3::output(m.view(), 72, 6, 61) by {};
    out_seq_next(m.view(), 72, 6, 32, 29);
    v.push(g[61]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 30) by {};
    assert g[62].value() == sha3::output(m.view(), 72, 6, 62) by {};
    out_seq_next(m.view(), 72, 6, 32, 30);
    v.push(g[62]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 31) by {};
    assert g[63].value() == sha3::output(m.view(), 72, 6, 63) by {};
    out_seq_next(m.view(), 72, 6, 32, 31);
    v.push(g[63]);
    assert v.view() == out_seq(m.view(), 72, 6, 32, 32) by {};
    out_seq_len(m.view(), 72, 6, 32, 32);
    return v;
}

spec fn xof(s: Seq<Secret<u8>>, j: int) int {
    return sha3::output(s, 168, 0x1f, j) as int;
}

spec fn d1(s: Seq<Secret<u8>>, it: int) int {
    return xof(s, 3 * it) + 256 * (xof(s, 3 * it + 1) % 16);
}

spec fn d2(s: Seq<Secret<u8>>, it: int) int {
    return xof(s, 3 * it + 1) / 16 + 16 * xof(s, 3 * it + 2);
}

spec fn take1(a: Seq<Secret<u32>>, ao: int, s: Seq<Secret<u8>>, it: int, n: int) Seq<Secret<u32>> {
    return if d1(s, it) < 3329 && 0 <= ao + n && ao + n < a.len() {
        a.update(ao + n, Secret::new(d1(s, it) as u32))
    } else {
        a
    };
}

spec fn count1(s: Seq<Secret<u8>>, it: int, n: int) int {
    return if d1(s, it) < 3329 {
        n + 1
    } else {
        n
    };
}

spec fn take2(a: Seq<Secret<u32>>, ao: int, s: Seq<Secret<u8>>, it: int, n: int) Seq<Secret<u32>> {
    return if d2(s, it) < 3329 && n < 256 && 0 <= ao + n && ao + n < a.len() {
        a.update(ao + n, Secret::new(d2(s, it) as u32))
    } else {
        a
    };
}

spec fn count2(s: Seq<Secret<u8>>, it: int, n: int) int {
    return if d2(s, it) < 3329 && n < 256 {
        n + 1
    } else {
        n
    };
}

/// Maximum SHAKE128 squeeze iterations in `SampleNTT` (FIPS 203 Appendix B Table 4; failure probability < 2^-261).
pub const SAMPLE_ITERATIONS: usize = 280;

spec fn sampled(a: Seq<Secret<u32>>, ao: int, s: Seq<Secret<u8>>, it: int, n: int) Seq<Secret<u32>>
    decreases 280 - it
{
    return if it >= 280 || it < 0 || n >= 256 || n < 0 || ao < 0 || ao + 256 > a.len() {
        a
    } else {
        sampled(
            take2(take1(a, ao, s, it, n), ao, s, it, count1(s, it, n)),
            ao,
            s,
            it + 1,
            count2(s, it, count1(s, it, n)),
        )
    };
}

spec fn sample_count(s: Seq<Secret<u8>>, it: int, n: int) int
    decreases 280 - it
{
    return if it >= 280 || it < 0 || n >= 256 || n < 0 {
        n
    } else {
        sample_count(s, it + 1, count2(s, it, count1(s, it, n)))
    };
}

/// Return `true` iff `SampleNTT(s)` produces all 256 coefficients within [`SAMPLE_ITERATIONS`].
pub spec fn sample_ok(s: Seq<Secret<u8>>) bool {
    return sample_count(s, 0, 0) == 256;
}

lemma sampled_next(
    a: Seq<Secret<u32>>,
    ao: int,
    s: Seq<Secret<u8>>,
    it: int,
    n: int,
    b1: Seq<Secret<u32>>,
    m1: int,
    b: Seq<Secret<u32>>,
    m: int,
)
    requires 0 <= it && it < 280 && 0 <= n && n < 256 && 0 <= ao && ao + 256 <= a.len()
    requires b1 == take1(a, ao, s, it, n) && m1 == count1(s, it, n) && b == take2(b1, ao, s, it, m1) && m == count2(
        s,
        it,
        m1,
    )
    ensures sampled(a, ao, s, it, n) == sampled(b, ao, s, it + 1, m)
    ensures sample_count(s, it, n) == sample_count(s, it + 1, m)
{}

lemma sampled_done(a: Seq<Secret<u32>>, ao: int, s: Seq<Secret<u8>>, it: int, n: int)
    requires 0 <= it && it < 280 && n >= 256
    ensures sampled(a, ao, s, it, n) == sampled(a, ao, s, it + 1, n)
    ensures sample_count(s, it, n) == sample_count(s, it + 1, n)
{}

lemma digits(c0: u32, c1: u32, c2: u32)
    requires c0 < 256 && c1 < 256 && c2 < 256
    ensures (c0 | (c1 & 15) << 8) == c0 + 256 * (c1 % 16)
    ensures (c1 >> 4 | c2 << 4) == c1 / 16 + 16 * c2
{}

fn xof_stream(seed: []Secret<u8>) Vector<Secret<u8>>
    ensures |st| st.len() == 840 && forall j in 0..st.len() {
        st.view()[j as int].value() as int == xof(seed.view(), j as int)
    }
{
    let mut st = Vector::<Secret<u8>>::with_capacity(840);
    for _i in 0usize..840
        invariant st.len() == _i
    {
        st.push(Secret::new(0u8));
    }
    sha3::shake128(seed, &mut st);
    return st;
}

fn sample_take1(a: []mut Secret<u32>, ao: usize, seed: []Secret<u8>, it: usize, n: usize, c0: u32, c1: u32) usize
    requires ao as int + 256 <= a.len() as int && reduced(a.view()) && it < 280 && n < 256
    requires c0 as int == xof(seed.view(), 3 * it as int) && c1 as int == xof(seed.view(), 3 * it as int + 1) && c0 < 256 && c1 < 256
    ensures |m| a.len() == old(a.len()) && reduced(a.view()) && m <= 256
    ensures |m| a.view() == take1(old(a.view()), ao as int, seed.view(), it as int, n as int) && m as int == count1(
        seed.view(),
        it as int,
        n as int,
    )
{
    digits(c0, c1, 0);
    let x = c0 | (c1 & 15) << 8;
    assert x as int == d1(seed.view(), it as int) by {};
    if x < 3329 {
        let v = Secret::new(x);
        reduced_update(a.view(), (ao + n) as int, v);
        a[ao + n] = v;
        return n + 1;
    }
    return n;
}

fn sample_take2(a: []mut Secret<u32>, ao: usize, seed: []Secret<u8>, it: usize, n: usize, c1: u32, c2: u32) usize
    requires ao as int + 256 <= a.len() as int && reduced(a.view()) && it < 280 && n <= 256
    requires c1 as int == xof(seed.view(), 3 * it as int + 1) && c2 as int == xof(seed.view(), 3 * it as int + 2) && c1 < 256 && c2 < 256
    ensures |m| a.len() == old(a.len()) && reduced(a.view()) && m <= 256
    ensures |m| a.view() == take2(old(a.view()), ao as int, seed.view(), it as int, n as int) && m as int == count2(
        seed.view(),
        it as int,
        n as int,
    )
{
    digits(0, c1, c2);
    let x = c1 >> 4 | c2 << 4;
    assert x as int == d2(seed.view(), it as int) by {};
    if x < 3329 && n < 256 {
        let v = Secret::new(x);
        reduced_update(a.view(), (ao + n) as int, v);
        a[ao + n] = v;
        return n + 1;
    }
    return n;
}

fn sample_ntt(a: []mut Secret<u32>, ao: usize, seed: []Secret<u8>) bool
    requires ao as int + 256 <= a.len() as int && reduced(a.view())
    ensures |ok| a.len() == old(a.len()) && reduced(a.view()) && a.view() == sampled(
        old(a.view()),
        ao as int,
        seed.view(),
        0,
        0,
    )
    ensures |ok| ok == sample_ok(seed.view())
{
    ghost let s = seed.view();
    let st = xof_stream(seed);
    let mut n: usize = 0;
    for it in 0usize..280
        invariant a.len() == old(a.len()) && reduced(a.view()) && n <= 256
        invariant sampled(a.view(), ao as int, s, it as int, n as int) == sampled(old(a.view()), ao as int, s, 0, 0)
        invariant sample_count(s, it as int, n as int) == sample_count(s, 0, 0)
    {
        if n < 256 {
            let c0 = st[3 * it].declassify() as u32;
            let c1 = st[3 * it + 1].declassify() as u32;
            let c2 = st[3 * it + 2].declassify() as u32;

            assert c0 as int == xof(s, 3 * it as int) && c1 as int == xof(s, 3 * it as int + 1) && c2 as int == xof(
                s,
                3 * it as int + 2,
            ) by {};
            ghost let a0 = a.view();
            let n1 = sample_take1(a, ao, seed, it, n, c0, c1);
            ghost let a1 = a.view();
            let n2 = sample_take2(a, ao, seed, it, n1, c1, c2);
            sampled_next(a0, ao as int, s, it as int, n as int, a1, n1 as int, a.view(), n2 as int);
            n = n2;
        } else {
            sampled_done(a.view(), ao as int, s, it as int, n as int);
        }
    }
    assert sampled(a.view(), ao as int, s, 280, n as int) == a.view() && sample_count(s, 280, n as int) == n as int by {};
    return n == 256;
}

spec fn pbit(s: Seq<Secret<u8>>, k: int) u32 {
    return if k < 0 {
        0
    } else {
        sha3::output(s, 136, 0x1f, k / 8) as u32 >> (k % 8) as u32 & 1
    };
}

spec fn bsum(s: Seq<Secret<u8>>, k: int, eta: int) int {
    return pbit(s, k) as int + pbit(s, k + 1) as int + if eta > 2 {
        pbit(s, k + 2) as int
    } else {
        0
    };
}

/// Return coefficient `i` of FIPS 203 Algorithm 8 `SamplePolyCBD_eta` from PRF bytes `s` modulo `q`.
pub spec fn cbd_coeff(s: Seq<Secret<u8>>, eta: int, i: int) int {
    return (bsum(s, 2 * i * eta, eta) - bsum(s, 2 * i * eta + eta, eta) + 3329) % 3329;
}

spec fn cbd(f: Seq<Secret<u32>>, fo: int, s: Seq<Secret<u8>>, eta: int, c: int) Seq<Secret<u32>>
    decreases 256 - c
{
    return if c >= 256 || c < 0 || fo < 0 || fo + 256 > f.len() {
        f
    } else {
        cbd(f.update(fo + c, Secret::new(cbd_coeff(s, eta, c) as u32)), fo, s, eta, c + 1)
    };
}

lemma cbd_next(f: Seq<Secret<u32>>, fo: int, s: Seq<Secret<u8>>, eta: int, c: int, x: Secret<u32>, h: Seq<Secret<u32>>)
    requires 0 <= c && c < 256 && 0 <= fo && fo + 256 <= f.len()
    requires x.value() == cbd_coeff(s, eta, c) as u32 && h == f.update(fo + c, x)
    ensures cbd(f, fo, s, eta, c) == cbd(h, fo, s, eta, c + 1)
{}

lemma pbit_at(s: Seq<Secret<u8>>, k: int, p: int, t: int)
    requires 0 <= t && t < 8 && 0 <= p && k == p * 8 + t
    ensures pbit(s, k) == (sha3::output(s, 136, 0x1f, p) as u32 >> t as u32 & 1)
{
    arith::mod_unique(k, p, t, 8);
    pbit_eq(s, k, p, t);
}

lemma pbit_eq(s: Seq<Secret<u8>>, k: int, p: int, t: int)
    requires 0 <= t && t < 8 && 0 <= p && k / 8 == p && k % 8 == t && k >= 0
    ensures pbit(s, k) == (sha3::output(s, 136, 0x1f, p) as u32 >> t as u32 & 1)
{}

@constant_time
fn cbd_val2(a0: Secret<u32>, a1: Secret<u32>, b0: Secret<u32>, b1: Secret<u32>) Secret<u32>
    requires a0.value() <= 1 && a1.value() <= 1 && b0.value() <= 1 && b1.value() <= 1
    ensures |r| r.value() == ((a0.value() as int + a1.value() as int - (b0.value() as int + b1.value() as int) + 3329) % 3329) as u32 && r.value() < 3329
{
    let s = a0 + a1 + Secret::new(3329u32) - b0 - b1;
    let t = s - Secret::new(3329u32);
    assert s.value() < 3329 || t.value() as int == s.value() as int - 3329 by {};
    let r = Secret::pick(s.lt(Secret::new(3329u32)), s, t);
    ghost let y = a0.value() as int + a1.value() as int - (b0.value() as int + b1.value() as int) + 3329;
    assert s.value() as int == y by {};
    arith::div_mod(y, 3329);
    assert y < 3329 || y / 3329 == 1 by {};
    assert y >= 3329 || y / 3329 == 0 by {};
    cast_q(r, y);
    return r;
}

@constant_time
fn cbd_val3(a0: Secret<u32>, a1: Secret<u32>, a2: Secret<u32>, b0: Secret<u32>, b1: Secret<u32>, b2: Secret<u32>) Secret<
    u32
>
    requires a0.value() <= 1 && a1.value() <= 1 && a2.value() <= 1 && b0.value() <= 1 && b1.value() <= 1 && b2.value() <= 1
    ensures |r| r.value() == ((a0.value() as int + a1.value() as int + a2.value() as int - (b0.value() as int + b1.value() as int + b2.value() as int) + 3329) % 3329) as u32 && r.value() < 3329
{
    let s = a0 + a1 + a2 + Secret::new(3329u32) - b0 - b1 - b2;
    let t = s - Secret::new(3329u32);
    assert s.value() < 3329 || t.value() as int == s.value() as int - 3329 by {};
    let r = Secret::pick(s.lt(Secret::new(3329u32)), s, t);
    ghost let y = a0.value() as int + a1.value() as int + a2.value() as int - (b0.value() as int + b1.value() as int + b2.value() as int) + 3329;
    assert s.value() as int == y by {};
    arith::div_mod(y, 3329);
    assert y < 3329 || y / 3329 == 1 by {};
    assert y >= 3329 || y / 3329 == 0 by {};
    cast_q(r, y);
    return r;
}

@constant_time
fn cbd2_coeff0(x0: Secret<u8>, seed: []Secret<u8>, g: usize) Secret<u32>
    requires g < 128 && x0.value() == sha3::output(seed.view(), 136, 0x1f, (1 * g + 0) as int)
    ensures |r| r.value() == cbd_coeff(seed.view(), 2, 2 * g as int + 0) as u32 && r.value() < 3329
{
    pbit_at(seed.view(), 2 * (2 * g as int + 0) * 2 + 0, (1 * g + 0) as int, 0);
    pbit_at(seed.view(), 2 * (2 * g as int + 0) * 2 + 1, (1 * g + 0) as int, 1);
    pbit_at(seed.view(), 2 * (2 * g as int + 0) * 2 + 2, (1 * g + 0) as int, 2);
    pbit_at(seed.view(), 2 * (2 * g as int + 0) * 2 + 3, (1 * g + 0) as int, 3);
    return cbd_val2(
        x0.cast::<u32>() >> 0 & Secret::new(1u32),
        x0.cast::<u32>() >> 1 & Secret::new(1u32),
        x0.cast::<u32>() >> 2 & Secret::new(1u32),
        x0.cast::<u32>() >> 3 & Secret::new(1u32),
    );
}

@constant_time
fn cbd2_coeff1(x0: Secret<u8>, seed: []Secret<u8>, g: usize) Secret<u32>
    requires g < 128 && x0.value() == sha3::output(seed.view(), 136, 0x1f, (1 * g + 0) as int)
    ensures |r| r.value() == cbd_coeff(seed.view(), 2, 2 * g as int + 1) as u32 && r.value() < 3329
{
    pbit_at(seed.view(), 2 * (2 * g as int + 1) * 2 + 0, (1 * g + 0) as int, 4);
    pbit_at(seed.view(), 2 * (2 * g as int + 1) * 2 + 1, (1 * g + 0) as int, 5);
    pbit_at(seed.view(), 2 * (2 * g as int + 1) * 2 + 2, (1 * g + 0) as int, 6);
    pbit_at(seed.view(), 2 * (2 * g as int + 1) * 2 + 3, (1 * g + 0) as int, 7);
    return cbd_val2(
        x0.cast::<u32>() >> 4 & Secret::new(1u32),
        x0.cast::<u32>() >> 5 & Secret::new(1u32),
        x0.cast::<u32>() >> 6 & Secret::new(1u32),
        x0.cast::<u32>() >> 7 & Secret::new(1u32),
    );
}

@constant_time
fn sample_cbd2(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, seed: []Secret<u8>)
    requires fo as int + 256 <= f.len() as int && b.len() == 128 && reduced(f.view())
    requires forall j in 0..b.len() { b.view()[j as int].value() == sha3::output(seed.view(), 136, 0x1f, j as int) }
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == cbd(old(f.view()), fo as int, seed.view(), 2, 0)
{
    for g in 0usize..128
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant cbd(f.view(), fo as int, seed.view(), 2, 2 * g as int) == cbd(
            old(f.view()),
            fo as int,
            seed.view(),
            2,
            0,
        )
    {
        let x0 = b[1 * g + 0];
        assert x0.value() == sha3::output(seed.view(), 136, 0x1f, (1 * g + 0) as int) by {};
        ghost let h0 = f.view();
        let r0 = cbd2_coeff0(x0, seed, g);
        reduced_update(f.view(), (fo + 2 * g + 0) as int, r0);
        f[fo + 2 * g + 0] = r0;
        cbd_next(h0, fo as int, seed.view(), 2, 2 * g as int + 0, r0, f.view());
        ghost let h1 = f.view();
        let r1 = cbd2_coeff1(x0, seed, g);
        reduced_update(f.view(), (fo + 2 * g + 1) as int, r1);
        f[fo + 2 * g + 1] = r1;
        cbd_next(h1, fo as int, seed.view(), 2, 2 * g as int + 1, r1, f.view());
    }
    assert cbd(f.view(), fo as int, seed.view(), 2, 256) == f.view() by {};
}

@constant_time
fn cbd3_coeff0(x0: Secret<u8>, seed: []Secret<u8>, g: usize) Secret<u32>
    requires g < 64 && x0.value() == sha3::output(seed.view(), 136, 0x1f, (3 * g + 0) as int)
    ensures |r| r.value() == cbd_coeff(seed.view(), 3, 4 * g as int + 0) as u32 && r.value() < 3329
{
    pbit_at(seed.view(), 2 * (4 * g as int + 0) * 3 + 0, (3 * g + 0) as int, 0);
    pbit_at(seed.view(), 2 * (4 * g as int + 0) * 3 + 1, (3 * g + 0) as int, 1);
    pbit_at(seed.view(), 2 * (4 * g as int + 0) * 3 + 2, (3 * g + 0) as int, 2);
    pbit_at(seed.view(), 2 * (4 * g as int + 0) * 3 + 3, (3 * g + 0) as int, 3);
    pbit_at(seed.view(), 2 * (4 * g as int + 0) * 3 + 4, (3 * g + 0) as int, 4);
    pbit_at(seed.view(), 2 * (4 * g as int + 0) * 3 + 5, (3 * g + 0) as int, 5);
    return cbd_val3(
        x0.cast::<u32>() >> 0 & Secret::new(1u32),
        x0.cast::<u32>() >> 1 & Secret::new(1u32),
        x0.cast::<u32>() >> 2 & Secret::new(1u32),
        x0.cast::<u32>() >> 3 & Secret::new(1u32),
        x0.cast::<u32>() >> 4 & Secret::new(1u32),
        x0.cast::<u32>() >> 5 & Secret::new(1u32),
    );
}

@constant_time
fn cbd3_coeff1(x0: Secret<u8>, x1: Secret<u8>, seed: []Secret<u8>, g: usize) Secret<u32>
    requires g < 64 && x0.value() == sha3::output(seed.view(), 136, 0x1f, (3 * g + 0) as int) && x1.value() == sha3::output(
        seed.view(),
        136,
        0x1f,
        (3 * g + 1) as int,
    )
    ensures |r| r.value() == cbd_coeff(seed.view(), 3, 4 * g as int + 1) as u32 && r.value() < 3329
{
    pbit_at(seed.view(), 2 * (4 * g as int + 1) * 3 + 0, (3 * g + 0) as int, 6);
    pbit_at(seed.view(), 2 * (4 * g as int + 1) * 3 + 1, (3 * g + 0) as int, 7);
    pbit_at(seed.view(), 2 * (4 * g as int + 1) * 3 + 2, (3 * g + 1) as int, 0);
    pbit_at(seed.view(), 2 * (4 * g as int + 1) * 3 + 3, (3 * g + 1) as int, 1);
    pbit_at(seed.view(), 2 * (4 * g as int + 1) * 3 + 4, (3 * g + 1) as int, 2);
    pbit_at(seed.view(), 2 * (4 * g as int + 1) * 3 + 5, (3 * g + 1) as int, 3);
    return cbd_val3(
        x0.cast::<u32>() >> 6 & Secret::new(1u32),
        x0.cast::<u32>() >> 7 & Secret::new(1u32),
        x1.cast::<u32>() >> 0 & Secret::new(1u32),
        x1.cast::<u32>() >> 1 & Secret::new(1u32),
        x1.cast::<u32>() >> 2 & Secret::new(1u32),
        x1.cast::<u32>() >> 3 & Secret::new(1u32),
    );
}

@constant_time
fn cbd3_coeff2(x1: Secret<u8>, x2: Secret<u8>, seed: []Secret<u8>, g: usize) Secret<u32>
    requires g < 64 && x1.value() == sha3::output(seed.view(), 136, 0x1f, (3 * g + 1) as int) && x2.value() == sha3::output(
        seed.view(),
        136,
        0x1f,
        (3 * g + 2) as int,
    )
    ensures |r| r.value() == cbd_coeff(seed.view(), 3, 4 * g as int + 2) as u32 && r.value() < 3329
{
    pbit_at(seed.view(), 2 * (4 * g as int + 2) * 3 + 0, (3 * g + 1) as int, 4);
    pbit_at(seed.view(), 2 * (4 * g as int + 2) * 3 + 1, (3 * g + 1) as int, 5);
    pbit_at(seed.view(), 2 * (4 * g as int + 2) * 3 + 2, (3 * g + 1) as int, 6);
    pbit_at(seed.view(), 2 * (4 * g as int + 2) * 3 + 3, (3 * g + 1) as int, 7);
    pbit_at(seed.view(), 2 * (4 * g as int + 2) * 3 + 4, (3 * g + 2) as int, 0);
    pbit_at(seed.view(), 2 * (4 * g as int + 2) * 3 + 5, (3 * g + 2) as int, 1);
    return cbd_val3(
        x1.cast::<u32>() >> 4 & Secret::new(1u32),
        x1.cast::<u32>() >> 5 & Secret::new(1u32),
        x1.cast::<u32>() >> 6 & Secret::new(1u32),
        x1.cast::<u32>() >> 7 & Secret::new(1u32),
        x2.cast::<u32>() >> 0 & Secret::new(1u32),
        x2.cast::<u32>() >> 1 & Secret::new(1u32),
    );
}

@constant_time
fn cbd3_coeff3(x2: Secret<u8>, seed: []Secret<u8>, g: usize) Secret<u32>
    requires g < 64 && x2.value() == sha3::output(seed.view(), 136, 0x1f, (3 * g + 2) as int)
    ensures |r| r.value() == cbd_coeff(seed.view(), 3, 4 * g as int + 3) as u32 && r.value() < 3329
{
    pbit_at(seed.view(), 2 * (4 * g as int + 3) * 3 + 0, (3 * g + 2) as int, 2);
    pbit_at(seed.view(), 2 * (4 * g as int + 3) * 3 + 1, (3 * g + 2) as int, 3);
    pbit_at(seed.view(), 2 * (4 * g as int + 3) * 3 + 2, (3 * g + 2) as int, 4);
    pbit_at(seed.view(), 2 * (4 * g as int + 3) * 3 + 3, (3 * g + 2) as int, 5);
    pbit_at(seed.view(), 2 * (4 * g as int + 3) * 3 + 4, (3 * g + 2) as int, 6);
    pbit_at(seed.view(), 2 * (4 * g as int + 3) * 3 + 5, (3 * g + 2) as int, 7);
    return cbd_val3(
        x2.cast::<u32>() >> 2 & Secret::new(1u32),
        x2.cast::<u32>() >> 3 & Secret::new(1u32),
        x2.cast::<u32>() >> 4 & Secret::new(1u32),
        x2.cast::<u32>() >> 5 & Secret::new(1u32),
        x2.cast::<u32>() >> 6 & Secret::new(1u32),
        x2.cast::<u32>() >> 7 & Secret::new(1u32),
    );
}

@constant_time
fn sample_cbd3(f: []mut Secret<u32>, fo: usize, b: []Secret<u8>, seed: []Secret<u8>)
    requires fo as int + 256 <= f.len() as int && b.len() == 192 && reduced(f.view())
    requires forall j in 0..b.len() { b.view()[j as int].value() == sha3::output(seed.view(), 136, 0x1f, j as int) }
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == cbd(old(f.view()), fo as int, seed.view(), 3, 0)
{
    for g in 0usize..64
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant cbd(f.view(), fo as int, seed.view(), 3, 4 * g as int) == cbd(
            old(f.view()),
            fo as int,
            seed.view(),
            3,
            0,
        )
    {
        let x0 = b[3 * g + 0];
        assert x0.value() == sha3::output(seed.view(), 136, 0x1f, (3 * g + 0) as int) by {};
        let x1 = b[3 * g + 1];
        assert x1.value() == sha3::output(seed.view(), 136, 0x1f, (3 * g + 1) as int) by {};
        let x2 = b[3 * g + 2];
        assert x2.value() == sha3::output(seed.view(), 136, 0x1f, (3 * g + 2) as int) by {};
        ghost let h0 = f.view();
        let r0 = cbd3_coeff0(x0, seed, g);
        reduced_update(f.view(), (fo + 4 * g + 0) as int, r0);
        f[fo + 4 * g + 0] = r0;
        cbd_next(h0, fo as int, seed.view(), 3, 4 * g as int + 0, r0, f.view());
        ghost let h1 = f.view();
        let r1 = cbd3_coeff1(x0, x1, seed, g);
        reduced_update(f.view(), (fo + 4 * g + 1) as int, r1);
        f[fo + 4 * g + 1] = r1;
        cbd_next(h1, fo as int, seed.view(), 3, 4 * g as int + 1, r1, f.view());
        ghost let h2 = f.view();
        let r2 = cbd3_coeff2(x1, x2, seed, g);
        reduced_update(f.view(), (fo + 4 * g + 2) as int, r2);
        f[fo + 4 * g + 2] = r2;
        cbd_next(h2, fo as int, seed.view(), 3, 4 * g as int + 2, r2, f.view());
        ghost let h3 = f.view();
        let r3 = cbd3_coeff3(x2, seed, g);
        reduced_update(f.view(), (fo + 4 * g + 3) as int, r3);
        f[fo + 4 * g + 3] = r3;
        cbd_next(h3, fo as int, seed.view(), 3, 4 * g as int + 3, r3, f.view());
    }
    assert cbd(f.view(), fo as int, seed.view(), 3, 256) == f.view() by {};
}

spec fn eta_ok(eta: int) bool {
    return eta == 2 || eta == 3;
}

spec fn mat_seed(rho: Seq<Secret<u8>>, k: int, m: int) Seq<Secret<u8>> {
    return if k < 1 {
        rho
    } else {
        rho.push(Secret::new((m % k) as u8)).push(Secret::new((m / k) as u8))
    };
}

spec fn mat(a: Seq<Secret<u32>>, rho: Seq<Secret<u8>>, k: int, m: int) Seq<Secret<u32>>
    decreases k * k - m
{
    return if m >= k * k || m < 0 || k < 1 {
        a
    } else {
        mat(sampled(a, 256 * m, mat_seed(rho, k, m), 0, 0), rho, k, m + 1)
    };
}

spec fn mat_ok(rho: Seq<Secret<u8>>, k: int, m: int) bool
    decreases k * k - m
{
    return if m >= k * k || m < 0 || k < 1 {
        true
    } else {
        sample_ok(mat_seed(rho, k, m)) && mat_ok(rho, k, m + 1)
    };
}

lemma mat_next(a: Seq<Secret<u32>>, rho: Seq<Secret<u8>>, k: int, m: int, b: Seq<Secret<u32>>, ok: bool)
    requires 1 <= k && 0 <= m && m < k * k
    requires b == sampled(a, 256 * m, mat_seed(rho, k, m), 0, 0) && ok == sample_ok(mat_seed(rho, k, m))
    ensures mat(a, rho, k, m) == mat(b, rho, k, m + 1) && mat_ok(rho, k, m) == (ok && mat_ok(rho, k, m + 1))
{}

fn sample_matrix(a: []mut Secret<u32>, rho: []Secret<u8>, k: usize) bool
    requires rho.len() == 32 && 2 <= k && k <= 4 && a.len() as int == 256 * k as int * k as int && reduced(a.view())
    ensures |ok| a.len() == old(a.len()) && reduced(a.view()) && a.view() == mat(old(a.view()), rho.view(), k as int, 0)
    ensures |ok| ok == mat_ok(rho.view(), k as int, 0)
{
    let mut ok = true;
    for m in 0..k * k
        invariant a.len() == old(a.len()) && reduced(a.view())
        invariant mat(a.view(), rho.view(), k as int, m as int) == mat(old(a.view()), rho.view(), k as int, 0)
        invariant (ok && mat_ok(rho.view(), k as int, m as int)) == mat_ok(rho.view(), k as int, 0)
    {
        arith::mul_le(m as int + 1, k as int * k as int, 256);
        let s1 = with_byte(rho, Secret::new((m % k) as u8));
        let seed = with_byte(&s1, Secret::new((m / k) as u8));
        assert seed.view() == mat_seed(rho.view(), k as int, m as int) by {};
        ghost let a0 = a.view();
        let one = sample_ntt(a, 256 * m, &seed);
        mat_next(a0, rho.view(), k as int, m as int, a.view(), one);
        ok = ok && one;
    }
    return ok;
}

spec fn cbd_vec(f: Seq<Secret<u32>>, s: Seq<Secret<u8>>, eta: int, k: int, n0: int, i: int) Seq<Secret<u32>>
    decreases k - i
{
    return if i >= k || i < 0 {
        f
    } else {
        cbd_vec(cbd(f, 256 * i, s.push(Secret::new((n0 + i) as u8)), eta, 0), s, eta, k, n0, i + 1)
    };
}

lemma cbd_vec_next(f: Seq<Secret<u32>>, s: Seq<Secret<u8>>, eta: int, k: int, n0: int, i: int, g: Seq<Secret<u32>>)
    requires 0 <= i && i < k && g == cbd(f, 256 * i, s.push(Secret::new((n0 + i) as u8)), eta, 0)
    ensures cbd_vec(f, s, eta, k, n0, i) == cbd_vec(g, s, eta, k, n0, i + 1)
{}

@constant_time
fn noise_poly(f: []mut Secret<u32>, fo: usize, seed: []Secret<u8>, eta: usize)
    requires eta_ok(eta as int) && fo as int + 256 <= f.len() as int && reduced(f.view())
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == cbd(
        old(f.view()),
        fo as int,
        seed.view(),
        eta as int,
        0,
    )
{
    let mut b = new_bytes(64 * eta);
    sha3::shake256(seed, &mut b);
    if eta == 2 {
        sample_cbd2(f, fo, &b, seed);
    } else {
        sample_cbd3(f, fo, &b, seed);
    }
}

@constant_time
fn sample_noise(f: []mut Secret<u32>, s: []Secret<u8>, eta: usize, k: usize, n0: usize)
    requires s.len() == 32 && 1 <= k && k <= 4 && eta_ok(eta as int) && n0 <= 8 && f.len() as int == 256 * k as int && reduced(
        f.view(),
    )
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == cbd_vec(
        old(f.view()),
        s.view(),
        eta as int,
        k as int,
        n0 as int,
        0,
    )
{
    for i in 0..k
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant cbd_vec(f.view(), s.view(), eta as int, k as int, n0 as int, i as int) == cbd_vec(
            old(f.view()),
            s.view(),
            eta as int,
            k as int,
            n0 as int,
            0,
        )
    {
        let seed = with_byte(s, Secret::new((n0 + i) as u8));
        ghost let f0 = f.view();
        noise_poly(f, 256 * i, &seed, eta);
        cbd_vec_next(f0, s.view(), eta as int, k as int, n0 as int, i as int, f.view());
    }
}

spec fn g_seed(d: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return d.push(Secret::new(k as u8));
}

spec fn rho_of(d: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return out_seq(g_seed(d, k), 72, 6, 0, 32);
}

spec fn sigma_of(d: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return out_seq(g_seed(d, k), 72, 6, 32, 32);
}

/// Specify the `k x k` NTT matrix `A-hat` expanded from seed `rho` (FIPS 203 Algorithm 13).
pub spec fn a_hat(rho: Seq<Secret<u8>>, k: int) Seq<Secret<u32>> {
    return mat(zeros32(256 * k * k), rho, k, 0);
}

/// Specify secret vector `s-hat` sampled from seed `sigma` (FIPS 203 Algorithm 13).
pub spec fn s_hat(sigma: Seq<Secret<u8>>, k: int, eta1: int) Seq<Secret<u32>> {
    return ntt_vec(cbd_vec(zeros32(256 * k), sigma, eta1, k, 0, 0), k, false, 0);
}

/// Specify public vector `t-hat = A-hat * s-hat + e-hat` from seeds `rho` and `sigma` (FIPS 203 Algorithm 13).
pub spec fn t_hat(rho: Seq<Secret<u8>>, sigma: Seq<Secret<u8>>, k: int, eta1: int) Seq<Secret<u32>> {
    return vadd(
        rows(zeros32(256 * k), a_hat(rho, k), s_hat(sigma, k, eta1), k, false, 0),
        ntt_vec(cbd_vec(zeros32(256 * k), sigma, eta1, k, k, 0), k, false, 0),
        k,
        false,
        0,
    );
}

@constant_time
fn noise_vec(sigma: []Secret<u8>, eta: usize, k: usize, n0: usize, hat: bool) Vector<Secret<u32>>
    requires sigma.len() == 32 && 1 <= k && k <= 4 && eta_ok(eta as int) && n0 <= 8
    ensures |v| v.len() as int == 256 * k as int && reduced(v.view())
    ensures |v| hat ==> v.view() == ntt_vec(
        cbd_vec(zeros32(256 * k as int), sigma.view(), eta as int, k as int, n0 as int, 0),
        k as int,
        false,
        0,
    )
    ensures |v| !hat ==> v.view() == cbd_vec(zeros32(256 * k as int), sigma.view(), eta as int, k as int, n0 as int, 0)
{
    let mut v = new_polys(256 * k);
    sample_noise(&mut v, sigma, eta, k, n0);
    if hat {
        ntt_all(&mut v, k, false);
    }
    return v;
}

@constant_time
fn mat_vec_add(a: []Secret<u32>, s: []Secret<u32>, e: []Secret<u32>, k: usize) Vector<Secret<u32>>
    requires 2 <= k && k <= 4 && a.len() as int == 256 * k as int * k as int && s.len() as int == 256 * k as int && e.len() as int == 256 * k as int
    requires reduced(a.view()) && reduced(s.view()) && reduced(e.view())
    ensures |t| t.len() as int == 256 * k as int && reduced(t.view())
    ensures |t| t.view() == vadd(
        rows(zeros32(256 * k as int), a.view(), s.view(), k as int, false, 0),
        e.view(),
        k as int,
        false,
        0,
    )
{
    let mut t = new_polys(256 * k);
    mat_mul(&mut t, a, s, k, false);
    vec_add(&mut t, e, k, false);
    return t;
}

fn matrix(a: []mut Secret<u32>, rho: []Secret<u8>, k: usize) bool
    requires rho.len() == 32 && 2 <= k && k <= 4 && a.len() as int == 256 * k as int * k as int && a.view() == zeros32(
        256 * k as int * k as int,
    )
    ensures |ok| a.len() == old(a.len()) && reduced(a.view()) && a.view() == a_hat(rho.view(), k as int) && ok == mat_ok(
        rho.view(),
        k as int,
        0,
    )
{
    zeros_reduced(256 * k as int * k as int);
    return sample_matrix(a, rho, k);
}

lemma zeros_reduced(n: int)
    ensures reduced(zeros32(n))
    decreases n
{
    if n > 0 {
        zeros_reduced(n - 1);
        reduced_push(zeros32(n - 1), Secret::new(0u32));
    }
}

fn kpke_core(
    rho: []Secret<u8>,
    sigma: []Secret<u8>,
    k: usize,
    eta1: usize,
    ek: []mut Secret<u8>,
    eo: usize,
    dk: []mut Secret<u8>,
    dko: usize,
) bool
    requires rho.len() == 32 && sigma.len() == 32 && 2 <= k && k <= 4 && eta_ok(eta1 as int)
    requires eo as int + 384 * k as int + 32 <= ek.len() as int && dko as int + 384 * k as int <= dk.len() as int
    ensures |ok| ek.len() == old(ek.len()) && dk.len() == old(dk.len()) && ok == mat_ok(rho.view(), k as int, 0)
    ensures |ok| ek.view() == copied(
        enc_vec(old(ek.view()), eo as int, t_hat(rho.view(), sigma.view(), k as int, eta1 as int), k as int, 0),
        eo as int + 384 * k as int,
        rho.view(),
        0,
    )
    ensures |ok| dk.view() == enc_vec(
        old(dk.view()),
        dko as int,
        s_hat(sigma.view(), k as int, eta1 as int),
        k as int,
        0,
    )
{
    let mut a = new_polys(256 * k * k);
    let ok = matrix(&mut a, rho, k);
    let s = noise_vec(sigma, eta1, k, 0, true);
    let e = noise_vec(sigma, eta1, k, k, true);
    let t = mat_vec_add(&a, &s, &e, k);
    encode_vec(ek, eo, &t, k);
    copy_bytes(ek, eo + 384 * k, rho);
    encode_vec(dk, dko, &s, k);
    return ok;
}

fn kpke_keygen(
    d: []Secret<u8>,
    k: usize,
    eta1: usize,
    ek: []mut Secret<u8>,
    eo: usize,
    dk: []mut Secret<u8>,
    dko: usize,
) bool
    requires d.len() == 32 && 2 <= k && k <= 4 && eta_ok(eta1 as int)
    requires eo as int + 384 * k as int + 32 <= ek.len() as int && dko as int + 384 * k as int <= dk.len() as int
    ensures |ok| ek.len() == old(ek.len()) && dk.len() == old(dk.len()) && ok == mat_ok(
        rho_of(d.view(), k as int),
        k as int,
        0,
    )
    ensures |ok| ek.view() == copied(
        enc_vec(
            old(ek.view()),
            eo as int,
            t_hat(rho_of(d.view(), k as int), sigma_of(d.view(), k as int), k as int, eta1 as int),
            k as int,
            0,
        ),
        eo as int + 384 * k as int,
        rho_of(d.view(), k as int),
        0,
    )
    ensures |ok| dk.view() == enc_vec(
        old(dk.view()),
        dko as int,
        s_hat(sigma_of(d.view(), k as int), k as int, eta1 as int),
        k as int,
        0,
    )
{
    let gin = with_byte(d, Secret::new(k as u8));
    let gd = sha3::sha3_512(&gin);
    let rho = g_part0(gd, &gin);
    let sigma = g_part32(gd, &gin);
    out_seq_len(gin.view(), 72, 6, 0, 32);
    assert gin.view() == g_seed(d.view(), k as int) by {};
    assert rho.view() == rho_of(d.view(), k as int) && sigma.view() == sigma_of(d.view(), k as int) by {};
    return kpke_core(&rho, &sigma, k, eta1, ek, eo, dk, dko);
}

spec fn dvec(f: Seq<Secret<u32>>, b: Seq<Secret<u8>>, bo: int, k: int, d: int, i: int) Seq<Secret<u32>>
    decreases k - i
{
    return if i >= k || i < 0 {
        f
    } else {
        dvec(decoded(f, 256 * i, b, bo + 32 * d * i, d, 0), b, bo, k, d, i + 1)
    };
}

lemma dvec_next(f: Seq<Secret<u32>>, b: Seq<Secret<u8>>, bo: int, k: int, d: int, i: int, h: Seq<Secret<u32>>)
    requires 0 <= i && i < k && h == decoded(f, 256 * i, b, bo + 32 * d * i, d, 0)
    ensures dvec(f, b, bo, k, d, i) == dvec(h, b, bo, k, d, i + 1)
{}

@constant_time
fn decode_vec(f: []mut Secret<u32>, b: []Secret<u8>, bo: usize, k: usize)
    requires 1 <= k && k <= 4 && f.len() as int == 256 * k as int && bo as int + 384 * k as int <= b.len() as int && reduced(
        f.view(),
    )
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == dvec(
        old(f.view()),
        b.view(),
        bo as int,
        k as int,
        12,
        0,
    )
{
    for i in 0..k
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant dvec(f.view(), b.view(), bo as int, k as int, 12, i as int) == dvec(
            old(f.view()),
            b.view(),
            bo as int,
            k as int,
            12,
            0,
        )
    {
        ghost let f0 = f.view();
        decode12(f, 256 * i, b, bo + 384 * i);
        dvec_next(f0, b.view(), bo as int, k as int, 12, i as int, f.view());
    }
}

spec fn cvec(f: Seq<Secret<u32>>, k: int, d: int, i: int) Seq<Secret<u32>>
    decreases k - i
{
    return if i >= k || i < 0 {
        f
    } else {
        cvec(compressed(f, 256 * i, d, false, 0), k, d, i + 1)
    };
}

lemma cvec_next(f: Seq<Secret<u32>>, k: int, d: int, i: int, h: Seq<Secret<u32>>)
    requires 0 <= i && i < k && h == compressed(f, 256 * i, d, false, 0)
    ensures cvec(f, k, d, i) == cvec(h, k, d, i + 1)
{}

spec fn evec(out: Seq<Secret<u8>>, oo: int, f: Seq<Secret<u32>>, k: int, d: int, i: int) Seq<Secret<u8>>
    decreases k - i
{
    return if i >= k || i < 0 {
        out
    } else {
        evec(encoded(out, oo + 32 * d * i, f, 256 * i, d, 0), oo, f, k, d, i + 1)
    };
}

lemma evec_next(
    out: Seq<Secret<u8>>,
    oo: int,
    off: int,
    fo: int,
    f: Seq<Secret<u32>>,
    k: int,
    d: int,
    i: int,
    h: Seq<Secret<u8>>,
)
    requires 0 <= i && i < k && off == oo + 32 * d * i && fo == 256 * i && h == encoded(out, off, f, fo, d, 0)
    ensures evec(out, oo, f, k, d, i) == evec(h, oo, f, k, d, i + 1)
{}

@constant_time
fn compress_encode(out: []mut Secret<u8>, oo: usize, f: []mut Secret<u32>, k: usize, d: usize)
    requires 1 <= k && k <= 4 && d_ok(d as int, false) && f.len() as int == 256 * k as int && reduced(f.view())
    requires oo as int + 32 * d as int * k as int <= out.len() as int
    ensures out.len() == old(out.len()) && f.len() == old(f.len())
    ensures out.view() == evec(
        old(out.view()),
        oo as int,
        cvec(old(f.view()), k as int, d as int, 0),
        k as int,
        d as int,
        0,
    )
{
    for i in 0..k
        invariant f.len() == old(f.len()) && reduced(f.view())
        invariant cvec(f.view(), k as int, d as int, i as int) == cvec(old(f.view()), k as int, d as int, 0)
    {
        ghost let f0 = f.view();
        compress_d(f, 256 * i, d);
        cvec_next(f0, k as int, d as int, i as int, f.view());
    }
    assert cvec(f.view(), k as int, d as int, k as int) == f.view() by {};
    let mut off = oo;
    for i in 0..k
        invariant out.len() == old(out.len()) && off as int == oo as int + 32 * d as int * i as int
        invariant evec(out.view(), oo as int, f.view(), k as int, d as int, i as int) == evec(
            old(out.view()),
            oo as int,
            f.view(),
            k as int,
            d as int,
            0,
        )
    {
        arith::mul_le(i as int + 1, k as int, 32 * d as int);
        ghost let o0 = out.view();
        encode_d(out, off, f, 256 * i, d);
        evec_next(o0, oo as int, off as int, (256 * i) as int, f.view(), k as int, d as int, i as int, out.view());
        off += 32 * d;
    }
}

spec fn drow(t: Seq<Secret<u32>>, to: int, a: Seq<Secret<u32>>, s: Seq<Secret<u32>>, k: int, j: int) Seq<Secret<u32>>
    decreases k - j
{
    return if j >= k || j < 0 {
        t
    } else {
        drow(macc(t, to, a, 256 * j, s, 256 * j, 0), to, a, s, k, j + 1)
    };
}

lemma drow_next(
    t: Seq<Secret<u32>>,
    to: int,
    a: Seq<Secret<u32>>,
    s: Seq<Secret<u32>>,
    k: int,
    j: int,
    h: Seq<Secret<u32>>,
)
    requires 0 <= j && j < k && h == macc(t, to, a, 256 * j, s, 256 * j, 0)
    ensures drow(t, to, a, s, k, j) == drow(h, to, a, s, k, j + 1)
{}

@constant_time
fn dot(t: []mut Secret<u32>, to: usize, a: []Secret<u32>, s: []Secret<u32>, k: usize)
    requires 1 <= k && k <= 4 && to as int + 256 <= t.len() as int && a.len() as int == 256 * k as int && s.len() as int == 256 * k as int
    requires reduced(t.view()) && reduced(a.view()) && reduced(s.view())
    ensures t.len() == old(t.len()) && reduced(t.view()) && t.view() == drow(
        old(t.view()),
        to as int,
        a.view(),
        s.view(),
        k as int,
        0,
    )
{
    for j in 0..k
        invariant t.len() == old(t.len()) && reduced(t.view())
        invariant drow(t.view(), to as int, a.view(), s.view(), k as int, j as int) == drow(
            old(t.view()),
            to as int,
            a.view(),
            s.view(),
            k as int,
            0,
        )
    {
        ghost let t0 = t.view();
        mul_acc(t, to, a, 256 * j, s, 256 * j);
        drow_next(t0, to as int, a.view(), s.view(), k as int, j as int, t.view());
    }
}

/// Specify ciphertext vector `u = INTT(A-hat^T * y-hat) + e1` (FIPS 203 Algorithm 14).
pub spec fn u_spec(a: Seq<Secret<u32>>, y: Seq<Secret<u32>>, e1: Seq<Secret<u32>>, k: int) Seq<Secret<u32>> {
    return vadd(ntt_vec(rows(zeros32(256 * k), a, y, k, true, 0), k, true, 0), e1, k, false, 0);
}

@constant_time
fn u_of(a: []Secret<u32>, y: []Secret<u32>, e1: []Secret<u32>, k: usize) Vector<Secret<u32>>
    requires 2 <= k && k <= 4 && a.len() as int == 256 * k as int * k as int && y.len() as int == 256 * k as int && e1.len() as int == 256 * k as int
    requires reduced(a.view()) && reduced(y.view()) && reduced(e1.view())
    ensures |u| u.len() as int == 256 * k as int && reduced(u.view()) && u.view() == u_spec(
        a.view(),
        y.view(),
        e1.view(),
        k as int,
    )
{
    let mut u = new_polys(256 * k);
    mat_mul(&mut u, a, y, k, true);
    ntt_all(&mut u, k, true);
    vec_add(&mut u, e1, k, false);
    return u;
}

/// Specify ciphertext polynomial `v = INTT(t-hat^T * y-hat) + e2 + mu` (FIPS 203 Algorithm 14).
pub spec fn v_spec(t: Seq<Secret<u32>>, y: Seq<Secret<u32>>, e2: Seq<Secret<u32>>, mu: Seq<Secret<u32>>, k: int) Seq<
    Secret<u32>
> {
    return padd(padd(intt_spec(drow(zeros32(256), 0, t, y, k, 0), 0), 0, e2, 0, false, 0), 0, mu, 0, false, 0);
}

@constant_time
fn v_of(t: []Secret<u32>, y: []Secret<u32>, e2: []Secret<u32>, mu: []Secret<u32>, k: usize) Vector<Secret<u32>>
    requires 2 <= k && k <= 4 && t.len() as int == 256 * k as int && y.len() as int == 256 * k as int && e2.len() == 256 && mu.len() == 256
    requires reduced(t.view()) && reduced(y.view()) && reduced(e2.view()) && reduced(mu.view())
    ensures |v| v.len() == 256 && reduced(v.view()) && v.view() == v_spec(
        t.view(),
        y.view(),
        e2.view(),
        mu.view(),
        k as int,
    )
{
    let mut v = new_polys(256);
    dot(&mut v, 0, t, y, k);
    intt(&mut v, 0);
    poly_add(&mut v, 0, e2, 0, false);
    poly_add(&mut v, 0, mu, 0, false);
    return v;
}

/// Specify message polynomial `mu = Decompress_1(ByteDecode_1(m))` (FIPS 203 Algorithm 14).
pub spec fn mu_spec(m: Seq<Secret<u8>>) Seq<Secret<u32>> {
    return compressed(decoded(zeros32(256), 0, m, 0, 1, 0), 0, 1, true, 0);
}

@constant_time
fn mu_of(m: []Secret<u8>) Vector<Secret<u32>>
    requires m.len() == 32
    ensures |v| v.len() == 256 && reduced(v.view()) && v.view() == mu_spec(m.view())
{
    let mut v = new_polys(256);
    decode1(&mut v, 0, m, 0);
    decompress_poly1(&mut v, 0);
    return v;
}

lemma sub_next(s: Seq<Secret<u8>>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi < s.len()
    ensures s.subrange(lo, hi + 1) == s.subrange(lo, hi).push(s[hi])
{}

fn bytes_at(s: []Secret<u8>, lo: usize, n: usize) Vector<Secret<u8>>
    requires lo as int + n as int <= s.len() as int
    ensures |v| v.len() == n && v.view() == s.view().subrange(lo as int, lo as int + n as int)
{
    let mut v = Vector::<Secret<u8>>::with_capacity(n);
    for j in 0..n
        invariant v.len() == j && v.view() == s.view().subrange(lo as int, lo as int + j as int)
    {
        sub_next(s.view(), lo as int, lo as int + j as int);
        v.push(s[lo + j]);
    }
    return v;
}

/// Decode `t-hat` from the first `384 * k` bytes of encapsulation key `ek` (FIPS 203 Algorithm 14).
pub spec fn t_ek(ek: Seq<Secret<u8>>, k: int) Seq<Secret<u32>> {
    return dvec(zeros32(256 * k), ek, 0, k, 12, 0);
}

/// Extract the 32-byte matrix seed `rho` at `ek[384 * k .. 384 * k + 32]` (FIPS 203 Algorithm 14).
pub spec fn rho_ek(ek: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return if k < 0 || 384 * k + 32 > ek.len() {
        ek
    } else {
        ek.subrange(384 * k, 384 * k + 32)
    };
}

/// Specify `K-PKE.Encrypt(ek, m, r)` ciphertext written into `c` starting at `co` (FIPS 203 Algorithm 14).
pub spec fn pke_c(
    c: Seq<Secret<u8>>,
    co: int,
    ek: Seq<Secret<u8>>,
    m: Seq<Secret<u8>>,
    r: Seq<Secret<u8>>,
    k: int,
    eta1: int,
    eta2: int,
    du: int,
    dv: int,
) Seq<Secret<u8>> {
    return evec(
        evec(
            c,
            co,
            cvec(
                u_spec(a_hat(rho_ek(ek, k), k), s_hat(r, k, eta1), cbd_vec(zeros32(256 * k), r, eta2, k, k, 0), k),
                k,
                du,
                0,
            ),
            k,
            du,
            0,
        ),
        co + 32 * du * k,
        cvec(
            v_spec(t_ek(ek, k), s_hat(r, k, eta1), cbd_vec(zeros32(256), r, eta2, 1, 2 * k, 0), mu_spec(m), k),
            1,
            dv,
            0,
        ),
        1,
        dv,
        0,
    );
}

@constant_time
fn t_of(ek: []Secret<u8>, k: usize) Vector<Secret<u32>>
    requires 2 <= k && k <= 4 && ek.len() as int == 384 * k as int + 32
    ensures |t| t.len() as int == 256 * k as int && reduced(t.view()) && t.view() == t_ek(ek.view(), k as int)
{
    let mut t = new_polys(256 * k);
    decode_vec(&mut t, ek, 0, k);
    return t;
}

fn kpke_encrypt(
    ek: []Secret<u8>,
    m: []Secret<u8>,
    r: []Secret<u8>,
    k: usize,
    eta1: usize,
    eta2: usize,
    du: usize,
    dv: usize,
    c: []mut Secret<u8>,
    co: usize,
) bool
    requires 2 <= k && k <= 4 && eta_ok(eta1 as int) && eta2 == 2 && d_ok(du as int, false) && d_ok(dv as int, false)
    requires ek.len() as int == 384 * k as int + 32 && m.len() == 32 && r.len() == 32
    requires co as int + 32 * du as int * k as int + 32 * dv as int <= c.len() as int
    ensures |ok| c.len() == old(c.len()) && ok == mat_ok(rho_ek(ek.view(), k as int), k as int, 0)
    ensures |ok| c.view() == pke_c(
        old(c.view()),
        co as int,
        ek.view(),
        m.view(),
        r.view(),
        k as int,
        eta1 as int,
        eta2 as int,
        du as int,
        dv as int,
    )
{
    ghost let c0 = c.view();
    assert eta_ok(eta2 as int) by {};
    let co2 = co + 32 * du * k;
    let t = t_of(ek, k);
    let rho = bytes_at(ek, 384 * k, 32);
    let mut a = new_polys(256 * k * k);
    let ok = matrix(&mut a, &rho, k);

    assert ok == mat_ok(rho_ek(ek.view(), k as int), k as int, 0) && a.view() == a_hat(
        rho_ek(ek.view(), k as int),
        k as int,
    ) by {};
    let y = noise_vec(r, eta1, k, 0, true);
    assert y.view() == s_hat(r.view(), k as int, eta1 as int) by {};
    let e1 = noise_vec(r, eta2, k, k, false);
    let e2 = noise_vec(r, eta2, 1, 2 * k, false);
    let mut u = u_of(&a, &y, &e1, k);
    let mu = mu_of(m);
    let mut v = v_of(&t, &y, &e2, &mu, k);
    compress_encode(c, co, &mut u, k, du);
    compress_encode(c, co2, &mut v, 1, dv);

    assert c.view() == pke_c(
        c0,
        co as int,
        ek.view(),
        m.view(),
        r.view(),
        k as int,
        eta1 as int,
        eta2 as int,
        du as int,
        dv as int,
    ) by {};
    return ok;
}

spec fn ddvec(f: Seq<Secret<u32>>, b: Seq<Secret<u8>>, bo: int, k: int, d: int, i: int) Seq<Secret<u32>>
    decreases k - i
{
    return if i >= k || i < 0 {
        f
    } else {
        ddvec(compressed(decoded(f, 256 * i, b, bo + 32 * d * i, d, 0), 256 * i, d, true, 0), b, bo, k, d, i + 1)
    };
}

lemma ddvec_next(
    f: Seq<Secret<u32>>,
    b: Seq<Secret<u8>>,
    bo: int,
    off: int,
    fo: int,
    k: int,
    d: int,
    i: int,
    g: Seq<Secret<u32>>,
    h: Seq<Secret<u32>>,
)
    requires 0 <= i && i < k && off == bo + 32 * d * i && fo == 256 * i && g == decoded(f, fo, b, off, d, 0) && h == compressed(
        g,
        fo,
        d,
        true,
        0,
    )
    ensures ddvec(f, b, bo, k, d, i) == ddvec(h, b, bo, k, d, i + 1)
{}

@constant_time
fn decode_decompress(f: []mut Secret<u32>, b: []Secret<u8>, bo: usize, k: usize, d: usize)
    requires 1 <= k && k <= 4 && d_ok(d as int, false) && f.len() as int == 256 * k as int && bo as int + 32 * d as int * k as int <= b.len() as int && reduced(
        f.view(),
    )
    ensures f.len() == old(f.len()) && reduced(f.view()) && f.view() == ddvec(
        old(f.view()),
        b.view(),
        bo as int,
        k as int,
        d as int,
        0,
    )
{
    let mut off = bo;
    for i in 0..k
        invariant f.len() == old(f.len()) && reduced(f.view()) && off as int == bo as int + 32 * d as int * i as int
        invariant ddvec(f.view(), b.view(), bo as int, k as int, d as int, i as int) == ddvec(
            old(f.view()),
            b.view(),
            bo as int,
            k as int,
            d as int,
            0,
        )
    {
        arith::mul_le(i as int + 1, k as int, 32 * d as int);
        ghost let f0 = f.view();
        decode_d(f, 256 * i, b, off, d);
        ghost let f1 = f.view();
        decompress_d(f, 256 * i, d);
        ddvec_next(f0, b.view(), bo as int, off as int, (256 * i) as int, k as int, d as int, i as int, f1, f.view());
        off += 32 * d;
    }
}

/// Specify `w = v' - INTT(s-hat^T * NTT(u'))` in `K-PKE.Decrypt` (FIPS 203 Algorithm 15).
pub spec fn w_spec(dk: Seq<Secret<u8>>, c: Seq<Secret<u8>>, co: int, k: int, du: int, dv: int) Seq<Secret<u32>> {
    return padd(
        ddvec(zeros32(256), c, co + 32 * du * k, 1, dv, 0),
        0,
        intt_spec(
            drow(
                zeros32(256),
                0,
                dvec(zeros32(256 * k), dk, 0, k, 12, 0),
                ntt_vec(ddvec(zeros32(256 * k), c, co, k, du, 0), k, false, 0),
                k,
                0,
            ),
            0,
        ),
        0,
        true,
        0,
    );
}

@constant_time
fn w_of(dk: []Secret<u8>, c: []Secret<u8>, co: usize, k: usize, du: usize, dv: usize) Vector<Secret<u32>>
    requires 2 <= k && k <= 4 && d_ok(du as int, false) && d_ok(dv as int, false) && 384 * k as int <= dk.len() as int
    requires co as int + 32 * du as int * k as int + 32 * dv as int <= c.len() as int
    ensures |w| w.len() == 256 && reduced(w.view()) && w.view() == w_spec(
        dk.view(),
        c.view(),
        co as int,
        k as int,
        du as int,
        dv as int,
    )
{
    let co2 = co + 32 * du * k;
    let mut u = new_polys(256 * k);
    decode_decompress(&mut u, c, co, k, du);
    let mut v = new_polys(256);
    decode_decompress(&mut v, c, co2, 1, dv);
    let mut s = new_polys(256 * k);
    decode_vec(&mut s, dk, 0, k);
    ntt_all(&mut u, k, false);
    let mut p = new_polys(256);
    dot(&mut p, 0, &s, &u, k);
    intt(&mut p, 0);
    poly_add(&mut v, 0, &p, 0, true);
    return v;
}

@constant_time
fn kpke_decrypt(dk: []Secret<u8>, c: []Secret<u8>, co: usize, k: usize, du: usize, dv: usize, m: []mut Secret<u8>)
    requires 2 <= k && k <= 4 && d_ok(du as int, false) && d_ok(dv as int, false) && 384 * k as int <= dk.len() as int
    requires co as int + 32 * du as int * k as int + 32 * dv as int <= c.len() as int && m.len() == 32
    ensures m.len() == old(m.len()) && m.view() == evec(
        old(m.view()),
        0,
        cvec(w_spec(dk.view(), c.view(), co as int, k as int, du as int, dv as int), 1, 1, 0),
        1,
        1,
        0,
    )
{
    let mut w = w_of(dk, c, co, k, du, dv);
    compress_encode(m, 0, &mut w, 1, 1);
}

lemma cat_next(a: Seq<Secret<u8>>, b: Seq<Secret<u8>>, j: int)
    requires 0 <= j && j < b.len()
    ensures a.concat(b.take(j + 1)) == a.concat(b.take(j)).push(b[j])
{}

fn cat_bytes(a: []Secret<u8>, b: []Secret<u8>) Vector<Secret<u8>>
    requires a.len() <= 4096 && b.len() <= 4096
    ensures |v| v.len() == a.len() + b.len() && v.view() == a.view().concat(b.view())
{
    let mut v = Vector::<Secret<u8>>::with_capacity(a.len() + b.len());
    for j in 0..a.len()
        invariant v.view() == a.view().take(j as int) && v.len() == j
    {
        take_next(a.view(), j as int);
        v.push(a[j]);
    }
    assert a.view().take(a.len() as int) == a.view() && b.view().take(0) == Seq::<Secret<u8>>::empty() by {};
    assert v.view() == a.view().concat(b.view().take(0)) by {};
    for j in 0..b.len()
        invariant v.view() == a.view().concat(b.view().take(j as int)) && v.len() == a.len() + j
    {
        cat_next(a.view(), b.view(), j as int);
        v.push(b[j]);
    }
    assert b.view().take(b.len() as int) == b.view() by {};
    return v;
}

// Compute FIPS 203 `H(s) = SHA3-256(s)` as a 32-byte `Secret<u8>` vector with unrolled spec proofs.
@constant_time
fn h_of(s: []Secret<u8>) Vector<Secret<u8>>
    ensures |v| v.len() == 32 && v.view() == out_seq(s.view(), 136, 6, 0, 32)
{
    let h = sha3::sha3_256(s);
    let mut v = Vector::<Secret<u8>>::with_capacity(32);
    assert v.view() == out_seq(s.view(), 136, 6, 0, 0) by {};
    assert h[0].value() == sha3::output(s.view(), 136, 6, 0) by {};
    out_seq_next(s.view(), 136, 6, 0, 0);
    v.push(h[0]);
    assert h[1].value() == sha3::output(s.view(), 136, 6, 1) by {};
    out_seq_next(s.view(), 136, 6, 0, 1);
    v.push(h[1]);
    assert h[2].value() == sha3::output(s.view(), 136, 6, 2) by {};
    out_seq_next(s.view(), 136, 6, 0, 2);
    v.push(h[2]);
    assert h[3].value() == sha3::output(s.view(), 136, 6, 3) by {};
    out_seq_next(s.view(), 136, 6, 0, 3);
    v.push(h[3]);
    assert h[4].value() == sha3::output(s.view(), 136, 6, 4) by {};
    out_seq_next(s.view(), 136, 6, 0, 4);
    v.push(h[4]);
    assert h[5].value() == sha3::output(s.view(), 136, 6, 5) by {};
    out_seq_next(s.view(), 136, 6, 0, 5);
    v.push(h[5]);
    assert h[6].value() == sha3::output(s.view(), 136, 6, 6) by {};
    out_seq_next(s.view(), 136, 6, 0, 6);
    v.push(h[6]);
    assert h[7].value() == sha3::output(s.view(), 136, 6, 7) by {};
    out_seq_next(s.view(), 136, 6, 0, 7);
    v.push(h[7]);
    assert h[8].value() == sha3::output(s.view(), 136, 6, 8) by {};
    out_seq_next(s.view(), 136, 6, 0, 8);
    v.push(h[8]);
    assert h[9].value() == sha3::output(s.view(), 136, 6, 9) by {};
    out_seq_next(s.view(), 136, 6, 0, 9);
    v.push(h[9]);
    assert h[10].value() == sha3::output(s.view(), 136, 6, 10) by {};
    out_seq_next(s.view(), 136, 6, 0, 10);
    v.push(h[10]);
    assert h[11].value() == sha3::output(s.view(), 136, 6, 11) by {};
    out_seq_next(s.view(), 136, 6, 0, 11);
    v.push(h[11]);
    assert h[12].value() == sha3::output(s.view(), 136, 6, 12) by {};
    out_seq_next(s.view(), 136, 6, 0, 12);
    v.push(h[12]);
    assert h[13].value() == sha3::output(s.view(), 136, 6, 13) by {};
    out_seq_next(s.view(), 136, 6, 0, 13);
    v.push(h[13]);
    assert h[14].value() == sha3::output(s.view(), 136, 6, 14) by {};
    out_seq_next(s.view(), 136, 6, 0, 14);
    v.push(h[14]);
    assert h[15].value() == sha3::output(s.view(), 136, 6, 15) by {};
    out_seq_next(s.view(), 136, 6, 0, 15);
    v.push(h[15]);
    assert h[16].value() == sha3::output(s.view(), 136, 6, 16) by {};
    out_seq_next(s.view(), 136, 6, 0, 16);
    v.push(h[16]);
    assert h[17].value() == sha3::output(s.view(), 136, 6, 17) by {};
    out_seq_next(s.view(), 136, 6, 0, 17);
    v.push(h[17]);
    assert h[18].value() == sha3::output(s.view(), 136, 6, 18) by {};
    out_seq_next(s.view(), 136, 6, 0, 18);
    v.push(h[18]);
    assert h[19].value() == sha3::output(s.view(), 136, 6, 19) by {};
    out_seq_next(s.view(), 136, 6, 0, 19);
    v.push(h[19]);
    assert h[20].value() == sha3::output(s.view(), 136, 6, 20) by {};
    out_seq_next(s.view(), 136, 6, 0, 20);
    v.push(h[20]);
    assert h[21].value() == sha3::output(s.view(), 136, 6, 21) by {};
    out_seq_next(s.view(), 136, 6, 0, 21);
    v.push(h[21]);
    assert h[22].value() == sha3::output(s.view(), 136, 6, 22) by {};
    out_seq_next(s.view(), 136, 6, 0, 22);
    v.push(h[22]);
    assert h[23].value() == sha3::output(s.view(), 136, 6, 23) by {};
    out_seq_next(s.view(), 136, 6, 0, 23);
    v.push(h[23]);
    assert h[24].value() == sha3::output(s.view(), 136, 6, 24) by {};
    out_seq_next(s.view(), 136, 6, 0, 24);
    v.push(h[24]);
    assert h[25].value() == sha3::output(s.view(), 136, 6, 25) by {};
    out_seq_next(s.view(), 136, 6, 0, 25);
    v.push(h[25]);
    assert h[26].value() == sha3::output(s.view(), 136, 6, 26) by {};
    out_seq_next(s.view(), 136, 6, 0, 26);
    v.push(h[26]);
    assert h[27].value() == sha3::output(s.view(), 136, 6, 27) by {};
    out_seq_next(s.view(), 136, 6, 0, 27);
    v.push(h[27]);
    assert h[28].value() == sha3::output(s.view(), 136, 6, 28) by {};
    out_seq_next(s.view(), 136, 6, 0, 28);
    v.push(h[28]);
    assert h[29].value() == sha3::output(s.view(), 136, 6, 29) by {};
    out_seq_next(s.view(), 136, 6, 0, 29);
    v.push(h[29]);
    assert h[30].value() == sha3::output(s.view(), 136, 6, 30) by {};
    out_seq_next(s.view(), 136, 6, 0, 30);
    v.push(h[30]);
    assert h[31].value() == sha3::output(s.view(), 136, 6, 31) by {};
    out_seq_next(s.view(), 136, 6, 0, 31);
    v.push(h[31]);
    out_seq_len(s.view(), 136, 6, 0, 32);
    return v;
}

/// Return FIPS 203 Table 2 parameter `eta_1` for rank `k` (`3` for ML-KEM-512, `2` for 768/1024).
pub spec fn eta1_of(k: int) int {
    return if k == 2 {
        3
    } else {
        2
    };
}

/// Return FIPS 203 Table 2 parameter `d_u` for rank `k` (`11` for ML-KEM-1024, `10` for 512/768).
pub spec fn du_of(k: int) int {
    return if k == 4 {
        11
    } else {
        10
    };
}

/// Return FIPS 203 Table 2 parameter `d_v` for rank `k` (`5` for ML-KEM-1024, `4` for 512/768).
pub spec fn dv_of(k: int) int {
    return if k == 4 {
        5
    } else {
        4
    };
}

const fn eta1_for(k: usize) usize
    requires 2 <= k && k <= 4
    ensures |r| r as int == eta1_of(k as int) && eta_ok(r as int)
{
    return if k == 2 {
        3
    } else {
        2
    };
}

const fn du_for(k: usize) usize
    requires 2 <= k && k <= 4
    ensures |r| r as int == du_of(k as int) && d_ok(r as int, false)
{
    return if k == 4 {
        11
    } else {
        10
    };
}

const fn dv_for(k: usize) usize
    requires 2 <= k && k <= 4
    ensures |r| r as int == dv_of(k as int) && d_ok(r as int, false)
{
    return if k == 4 {
        5
    } else {
        4
    };
}

/// Specify the encapsulation key `ek` produced by `ML-KEM.KeyGen_internal(d, z)` (FIPS 203 Algorithm 16).
pub spec fn ek_spec(e: Seq<Secret<u8>>, d: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return copied(enc_vec(e, 0, t_hat(rho_of(d, k), sigma_of(d, k), k, eta1_of(k)), k, 0), 384 * k, rho_of(d, k), 0);
}

/// Specify the decapsulation key `dk = dk_PKE || ek || H(ek) || z` (FIPS 203 Algorithm 16).
pub spec fn dk_spec(e: Seq<Secret<u8>>, d: Seq<Secret<u8>>, z: Seq<Secret<u8>>, ek: Seq<Secret<u8>>, k: int) Seq<
    Secret<u8>
> {
    return copied(
        copied(
            copied(enc_vec(e, 0, s_hat(sigma_of(d, k), k, eta1_of(k)), k, 0), 384 * k, ek, 0),
            768 * k + 32,
            out_seq(ek, 136, 6, 0, 32),
            0,
        ),
        768 * k + 64,
        z,
        0,
    );
}

/// Run deterministic `ML-KEM.KeyGen_internal(d, z)` (FIPS 203 Algorithm 16) for rank `k`.
///
/// Note: intended for known-answer tests; production callers should use [`keygen`]. Returns `false`
/// if `SampleNTT` reaches [`SAMPLE_ITERATIONS`].
pub fn keygen_internal(d: []Secret<u8>, z: []Secret<u8>, k: usize, ek: []mut Secret<u8>, dk: []mut Secret<u8>) bool
    requires d.len() == 32 && z.len() == 32 && 2 <= k && k <= 4
    requires ek.len() as int == 384 * k as int + 32 && dk.len() as int == 768 * k as int + 96
    ensures |ok| ek.len() == old(ek.len()) && dk.len() == old(dk.len()) && ok == mat_ok(
        rho_of(d.view(), k as int),
        k as int,
        0,
    )
    ensures |ok| ek.view() == ek_spec(old(ek.view()), d.view(), k as int)
    ensures |ok| dk.view() == dk_spec(old(dk.view()), d.view(), z.view(), ek.view(), k as int)
{
    ghost let ek0 = ek.view();
    ghost let dk0 = dk.view();
    let eta1 = eta1_for(k);
    let ok = kpke_keygen(d, k, eta1, ek, 0, dk, 0);
    assert ek.view() == ek_spec(ek0, d.view(), k as int) by {};
    ghost let dk1 = dk.view();
    assert dk1 == enc_vec(dk0, 0, s_hat(sigma_of(d.view(), k as int), k as int, eta1_of(k as int)), k as int, 0) by {};
    copy_bytes(dk, 384 * k, ek);
    let h = h_of(ek);
    out_seq_len(ek.view(), 136, 6, 0, 32);
    copy_bytes(dk, 768 * k + 32, &h);
    copy_bytes(dk, 768 * k + 64, z);
    return ok;
}

// Compute FIPS 203 `J(s) = SHAKE256(s, 32)` as a 32-byte `Secret<u8>` vector with unrolled spec proofs.
@constant_time
fn j_of(s: []Secret<u8>) Vector<Secret<u8>>
    ensures |v| v.len() == 32 && v.view() == out_seq(s.view(), 136, 0x1f, 0, 32)
{
    let h = sha3::shake256_32(s);
    let mut v = Vector::<Secret<u8>>::with_capacity(32);
    assert v.view() == out_seq(s.view(), 136, 0x1f, 0, 0) by {};
    assert h[0].value() == sha3::output(s.view(), 136, 0x1f, 0) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 0);
    v.push(h[0]);
    assert h[1].value() == sha3::output(s.view(), 136, 0x1f, 1) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 1);
    v.push(h[1]);
    assert h[2].value() == sha3::output(s.view(), 136, 0x1f, 2) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 2);
    v.push(h[2]);
    assert h[3].value() == sha3::output(s.view(), 136, 0x1f, 3) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 3);
    v.push(h[3]);
    assert h[4].value() == sha3::output(s.view(), 136, 0x1f, 4) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 4);
    v.push(h[4]);
    assert h[5].value() == sha3::output(s.view(), 136, 0x1f, 5) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 5);
    v.push(h[5]);
    assert h[6].value() == sha3::output(s.view(), 136, 0x1f, 6) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 6);
    v.push(h[6]);
    assert h[7].value() == sha3::output(s.view(), 136, 0x1f, 7) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 7);
    v.push(h[7]);
    assert h[8].value() == sha3::output(s.view(), 136, 0x1f, 8) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 8);
    v.push(h[8]);
    assert h[9].value() == sha3::output(s.view(), 136, 0x1f, 9) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 9);
    v.push(h[9]);
    assert h[10].value() == sha3::output(s.view(), 136, 0x1f, 10) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 10);
    v.push(h[10]);
    assert h[11].value() == sha3::output(s.view(), 136, 0x1f, 11) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 11);
    v.push(h[11]);
    assert h[12].value() == sha3::output(s.view(), 136, 0x1f, 12) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 12);
    v.push(h[12]);
    assert h[13].value() == sha3::output(s.view(), 136, 0x1f, 13) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 13);
    v.push(h[13]);
    assert h[14].value() == sha3::output(s.view(), 136, 0x1f, 14) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 14);
    v.push(h[14]);
    assert h[15].value() == sha3::output(s.view(), 136, 0x1f, 15) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 15);
    v.push(h[15]);
    assert h[16].value() == sha3::output(s.view(), 136, 0x1f, 16) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 16);
    v.push(h[16]);
    assert h[17].value() == sha3::output(s.view(), 136, 0x1f, 17) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 17);
    v.push(h[17]);
    assert h[18].value() == sha3::output(s.view(), 136, 0x1f, 18) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 18);
    v.push(h[18]);
    assert h[19].value() == sha3::output(s.view(), 136, 0x1f, 19) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 19);
    v.push(h[19]);
    assert h[20].value() == sha3::output(s.view(), 136, 0x1f, 20) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 20);
    v.push(h[20]);
    assert h[21].value() == sha3::output(s.view(), 136, 0x1f, 21) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 21);
    v.push(h[21]);
    assert h[22].value() == sha3::output(s.view(), 136, 0x1f, 22) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 22);
    v.push(h[22]);
    assert h[23].value() == sha3::output(s.view(), 136, 0x1f, 23) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 23);
    v.push(h[23]);
    assert h[24].value() == sha3::output(s.view(), 136, 0x1f, 24) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 24);
    v.push(h[24]);
    assert h[25].value() == sha3::output(s.view(), 136, 0x1f, 25) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 25);
    v.push(h[25]);
    assert h[26].value() == sha3::output(s.view(), 136, 0x1f, 26) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 26);
    v.push(h[26]);
    assert h[27].value() == sha3::output(s.view(), 136, 0x1f, 27) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 27);
    v.push(h[27]);
    assert h[28].value() == sha3::output(s.view(), 136, 0x1f, 28) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 28);
    v.push(h[28]);
    assert h[29].value() == sha3::output(s.view(), 136, 0x1f, 29) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 29);
    v.push(h[29]);
    assert h[30].value() == sha3::output(s.view(), 136, 0x1f, 30) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 30);
    v.push(h[30]);
    assert h[31].value() == sha3::output(s.view(), 136, 0x1f, 31) by {};
    out_seq_next(s.view(), 136, 0x1f, 0, 31);
    v.push(h[31]);
    out_seq_len(s.view(), 136, 0x1f, 0, 32);
    return v;
}

/// Return `true` iff the first `n` secret bytes of `a` and `b` have identical ghost values.
pub spec fn same_upto(a: Seq<Secret<u8>>, b: Seq<Secret<u8>>, n: int) bool
    decreases n
{
    return if n <= 0 || n > a.len() || n > b.len() {
        n <= 0
    } else {
        same_upto(a, b, n - 1) && a[n - 1].value() == b[n - 1].value()
    };
}

lemma or_xor_zero(d: u8, x: u8, y: u8)
    ensures (d | x ^ y) == 0 == (d == 0 && x == y)
{}

@constant_time
fn ct_same(a: []Secret<u8>, b: []Secret<u8>) Secret<bool>
    requires a.len() == b.len()
    ensures |r| r.value() == same_upto(a.view(), b.view(), a.len() as int)
{
    let mut d = Secret::new(0u8);
    for j in 0..a.len()
        invariant d.value() == 0 == same_upto(a.view(), b.view(), j as int)
    {
        or_xor_zero(d.value(), a[j].value(), b[j].value());
        d = d | a[j] ^ b[j];
    }
    return d.eq(Secret::new(0u8));
}

/// Select the first `n` bytes of `a` when `c` holds, else of `b`.
pub spec fn sel_seq(c: bool, a: Seq<Secret<u8>>, b: Seq<Secret<u8>>, n: int) Seq<Secret<u8>>
    decreases n
{
    return if n <= 0 || n > a.len() || n > b.len() {
        Seq::<Secret<u8>>::empty()
    } else {
        sel_seq(c, a, b, n - 1).push(
            Secret::new(
                if c {
                    a[n - 1].value()
                } else {
                    b[n - 1].value()
                },
            ),
        )
    };
}

lemma sel_next(c: bool, a: Seq<Secret<u8>>, b: Seq<Secret<u8>>, n: int)
    requires 0 <= n && n < a.len() && n < b.len()
    ensures sel_seq(c, a, b, n + 1) == sel_seq(c, a, b, n).push(
        Secret::new(
            if c {
                a[n].value()
            } else {
                b[n].value()
            },
        ),
    )
{}

@constant_time
fn ct_select(c: Secret<bool>, a: []Secret<u8>, b: []Secret<u8>) Vector<Secret<u8>>
    requires a.len() == 32 && b.len() == 32
    ensures |v| v.len() == 32 && v.view() == sel_seq(c.value(), a.view(), b.view(), 32)
{
    let mut v = Vector::<Secret<u8>>::with_capacity(a.len());
    assert v.view() == sel_seq(c.value(), a.view(), b.view(), 0) by {};
    for j in 0..a.len()
        invariant v.len() == j && v.view() == sel_seq(c.value(), a.view(), b.view(), j as int)
    {
        sel_next(c.value(), a.view(), b.view(), j as int);
        v.push(Secret::pick(c, a[j], b[j]));
    }
    return v;
}

/// Return the subrange `s[lo..lo + n]` when in bounds, else `s`.
pub spec fn part(s: Seq<Secret<u8>>, lo: int, n: int) Seq<Secret<u8>> {
    return if lo < 0 || n < 0 || lo + n > s.len() {
        s
    } else {
        s.subrange(lo, lo + n)
    };
}

lemma ct_len_le(k: int, du: int, dv: int)
    requires 2 <= k && k <= 4 && du == du_of(k) && dv == dv_of(k)
    ensures ct_len_of(k) <= 1568 && ct_len_of(k) >= 768 && ct_len_of(k) == 32 * du * k + 32 * dv
{
    if k == 2 {
        assert ct_len_of(k) == 768 by {};
    } else if k == 3 {
        assert ct_len_of(k) == 1088 by {};
    } else {
        assert ct_len_of(k) == 1568 by {};
    }
}

/// Specify FIPS 203 `G(s) = SHA3-512(s)` as a 64-byte secret sequence.
pub spec fn g_spec(s: Seq<Secret<u8>>) Seq<Secret<u8>> {
    return out_seq(s, 72, 6, 0, 32).concat(out_seq(s, 72, 6, 32, 32));
}

@constant_time
fn g_of(gin: []Secret<u8>) Vector<Secret<u8>>
    ensures |v| v.len() == 64 && v.view() == g_spec(gin.view())
{
    let gd = sha3::sha3_512(gin);
    let a = g_part0(gd, gin);
    let b = g_part32(gd, gin);
    return cat_bytes(&a, &b);
}

/// Specify `m || H(ek)` passed to `G` in `ML-KEM.Encaps_internal` (FIPS 203 Algorithm 17).
pub spec fn kr_in(ek: Seq<Secret<u8>>, m: Seq<Secret<u8>>) Seq<Secret<u8>> {
    return m.concat(out_seq(ek, 136, 6, 0, 32));
}

/// Return the ciphertext byte length `32 * (d_u * k + d_v)` for rank `k`.
pub spec fn ct_len_of(k: int) int {
    return 32 * du_of(k) * k + 32 * dv_of(k);
}

/// Run deterministic `ML-KEM.Encaps_internal(ek, m)` (FIPS 203 Algorithm 17) without modulus check.
///
/// Note: intended for known-answer tests; production callers should use [`encaps`], which validates
/// `ek` via [`ek_ok`] and draws fresh OS entropy.
pub fn encaps_internal(ek: []Secret<u8>, m: []Secret<u8>, k: usize, c: []mut Secret<u8>, key: []mut Secret<u8>) bool
    requires 2 <= k && k <= 4 && ek.len() as int == 384 * k as int + 32 && m.len() == 32 && key.len() == 32
    requires c.len() as int == ct_len_of(k as int)
    ensures |ok| c.len() == old(c.len()) && key.len() == old(key.len()) && ok == mat_ok(
        rho_ek(ek.view(), k as int),
        k as int,
        0,
    )
    ensures |ok| c.view() == pke_c(
        old(c.view()),
        0,
        ek.view(),
        m.view(),
        part(g_spec(kr_in(ek.view(), m.view())), 32, 32),
        k as int,
        eta1_of(k as int),
        2,
        du_of(k as int),
        dv_of(k as int),
    )
    ensures |ok| key.view() == copied(old(key.view()), 0, part(g_spec(kr_in(ek.view(), m.view())), 0, 32), 0)
{
    let eta1 = eta1_for(k);
    let du = du_for(k);
    let dv = dv_for(k);
    ct_len_le(k as int, du as int, dv as int);
    let hek = h_of(ek);
    out_seq_len(ek.view(), 136, 6, 0, 32);
    let gin = cat_bytes(m, &hek);
    assert gin.view() == kr_in(ek.view(), m.view()) by {};
    let g = g_of(&gin);
    assert g.view().len() == 64 by {};

    assert part(g_spec(kr_in(ek.view(), m.view())), 32, 32) == g.view().subrange(32, 64) && part(
        g_spec(kr_in(ek.view(), m.view())),
        0,
        32,
    ) == g.view().subrange(0, 32) by {};
    let ok = kpke_encrypt(ek, m, &g[32..64], k, eta1, 2, du, dv, c, 0);
    copy_bytes(key, 0, &g[0..32]);
    return ok;
}

/// Specify decrypted message `m'` in `ML-KEM.Decaps_internal(dk, c)` (FIPS 203 Algorithm 18).
pub spec fn m_dec(dk: Seq<Secret<u8>>, c: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return evec(zeros8(32), 0, cvec(w_spec(dk, c, 0, k, du_of(k), dv_of(k)), 1, 1, 0), 1, 1, 0);
}

/// Specify `m' || h` passed to `G` in `ML-KEM.Decaps_internal` (FIPS 203 Algorithm 18).
pub spec fn kr_dec(dk: Seq<Secret<u8>>, c: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return m_dec(dk, c, k).concat(part(dk, 768 * k + 32, 32));
}

/// Specify re-encrypted ciphertext `c'` in `ML-KEM.Decaps_internal` (FIPS 203 Algorithm 18).
pub spec fn c_dec(dk: Seq<Secret<u8>>, c: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return pke_c(
        zeros8(c.len()),
        0,
        part(dk, 384 * k, 384 * k + 32),
        m_dec(dk, c, k),
        part(g_spec(kr_dec(dk, c, k)), 32, 32),
        k,
        eta1_of(k),
        2,
        du_of(k),
        dv_of(k),
    );
}

/// Specify shared key `K'` (or implicit-rejection `J(z || c)` if `c' != c`) in FIPS 203 Algorithm 18.
pub spec fn key_dec(dk: Seq<Secret<u8>>, c: Seq<Secret<u8>>, k: int) Seq<Secret<u8>> {
    return sel_seq(
        same_upto(c, c_dec(dk, c, k), c.len()),
        part(g_spec(kr_dec(dk, c, k)), 0, 32),
        out_seq(part(dk, 768 * k + 64, 32).concat(c), 136, 0x1f, 0, 32),
        32,
    );
}

fn decaps_reencrypt(dk: []Secret<u8>, c: []Secret<u8>, k: usize, cp: []mut Secret<u8>) Vector<Secret<u8>>
    requires 2 <= k && k <= 4 && dk.len() as int == 768 * k as int + 96 && c.len() as int == ct_len_of(k as int)
    requires cp.len() == c.len() && cp.view() == zeros8(c.len() as int)
    ensures |kp| cp.len() == old(cp.len()) && cp.view() == c_dec(dk.view(), c.view(), k as int)
    ensures |kp| kp.len() == 64 && kp.view() == g_spec(kr_dec(dk.view(), c.view(), k as int))
{
    let eta1 = eta1_for(k);
    let du = du_for(k);
    let dv = dv_for(k);
    ct_len_le(k as int, du as int, dv as int);
    let ekp = bytes_at(dk, 384 * k, 384 * k + 32);
    let h = bytes_at(dk, 768 * k + 32, 32);

    assert ekp.view() == part(dk.view(), 384 * k as int, 384 * k as int + 32) && h.view() == part(
        dk.view(),
        768 * k as int + 32,
        32,
    ) by {};
    let mut mp = new_bytes(32);
    kpke_decrypt(dk, c, 0, k, du, dv, &mut mp);
    assert mp.view() == m_dec(dk.view(), c.view(), k as int) by {};
    let gin = cat_bytes(&mp, &h);
    assert gin.view() == kr_dec(dk.view(), c.view(), k as int) by {};
    let g = g_of(&gin);
    assert g.view().len() == 64 by {};
    assert part(g_spec(kr_dec(dk.view(), c.view(), k as int)), 32, 32) == g.view().subrange(32, 64) by {};
    let _ = kpke_encrypt(&ekp, &mp, &g[32..64], k, eta1, 2, du, dv, cp, 0);
    return g;
}

lemma sel_same(c1: bool, c2: bool, a1: Seq<Secret<u8>>, a2: Seq<Secret<u8>>, b: Seq<Secret<u8>>)
    requires c1 == c2 && a1 == a2
    ensures sel_seq(c1, a1, b, 32) == sel_seq(c2, a2, b, 32)
{}

/// Run `ML-KEM.Decaps_internal(dk, c)` (FIPS 203 Algorithm 18) with implicit rejection, without `dk` hash check.
///
/// Note: production callers should use [`decaps`], which verifies `dk` via [`dk_ok`] first.
pub fn decaps_internal(dk: []Secret<u8>, c: []Secret<u8>, k: usize) Vector<Secret<u8>>
    requires 2 <= k && k <= 4 && dk.len() as int == 768 * k as int + 96 && c.len() as int == ct_len_of(k as int)
    ensures |key| key.len() == 32 && key.view() == key_dec(dk.view(), c.view(), k as int)
{
    ct_len_le(k as int, du_of(k as int), dv_of(k as int));
    let mut cp = new_bytes(c.len());
    let kp = decaps_reencrypt(dk, c, k, &mut cp);
    let z = bytes_at(dk, 768 * k + 64, 32);
    let jin = cat_bytes(&z, c);
    assert jin.view() == part(dk.view(), 768 * k as int + 64, 32).concat(c.view()) by {};
    let kbar = j_of(&jin);
    assert kbar.view() == out_seq(part(dk.view(), 768 * k as int + 64, 32).concat(c.view()), 136, 0x1f, 0, 32) by {};
    let same = ct_same(c, &cp);
    assert same.value() == same_upto(c.view(), c_dec(dk.view(), c.view(), k as int), c.len() as int) by {};
    assert kp.view().len() == 64 by {};
    assert part(g_spec(kr_dec(dk.view(), c.view(), k as int)), 0, 32) == kp.view().subrange(0, 32) by {};
    ghost let kv = kbar.view();
    ghost let sv = same.value();
    ghost let av = kp.view().subrange(0, 32);
    let r = ct_select(same, &kp[0..32], &kbar);
    sel_same(
        sv,
        same_upto(c.view(), c_dec(dk.view(), c.view(), k as int), c.len() as int),
        av,
        part(g_spec(kr_dec(dk.view(), c.view(), k as int)), 0, 32),
        kv,
    );
    return r;
}
/// Module rank `k = 2` for ML-KEM-512 (FIPS 203 Table 2).
pub const ML_KEM_512: usize = 2;
/// Module rank `k = 3` for ML-KEM-768 (FIPS 203 Table 2).
pub const ML_KEM_768: usize = 3;
/// Module rank `k = 4` for ML-KEM-1024 (FIPS 203 Table 2).
pub const ML_KEM_1024: usize = 4;

/// Return the encapsulation key byte length for rank `k` (`800`, `1184`, or `1568`; FIPS 203 Table 3).
pub const fn ek_len(k: usize) usize
    requires 2 <= k && k <= 4
    ensures |n| n as int == 384 * k as int + 32
{
    return 384 * k + 32;
}

/// Return the decapsulation key byte length for rank `k` (`1632`, `2400`, or `3168`; FIPS 203 Table 3).
pub const fn dk_len(k: usize) usize
    requires 2 <= k && k <= 4
    ensures |n| n as int == 768 * k as int + 96
{
    return 768 * k + 96;
}

/// Return the ciphertext byte length for rank `k` (`768`, `1088`, or `1568`; FIPS 203 Table 3).
pub const fn ct_len(k: usize) usize
    requires 2 <= k && k <= 4
    ensures |n| n as int == ct_len_of(k as int)
{
    ct_len_le(k as int, du_of(k as int), dv_of(k as int));
    return 32 * du_for(k) * k + 32 * dv_for(k);
}

/// Specify the FIPS 203 Section 7.2 encapsulation-key modulus check (`ByteEncode_12(ByteDecode_12(ek)) == ek`).
pub spec fn ek_ok(ek: Seq<Secret<u8>>, k: int) bool {
    return same_upto(enc_vec(zeros8(384 * k), 0, t_ek(ek, k), k, 0), part(ek, 0, 384 * k), 384 * k);
}

@constant_time
fn modulus_check(ek: []Secret<u8>, k: usize) Secret<bool>
    requires 2 <= k && k <= 4 && ek.len() as int == 384 * k as int + 32
    ensures |r| r.value() == ek_ok(ek.view(), k as int)
{
    let t = t_of(ek, k);
    let mut e = new_bytes(384 * k);
    encode_vec(&mut e, 0, &t, k);
    let p = bytes_at(ek, 0, 384 * k);
    assert p.view() == part(ek.view(), 0, 384 * k as int) by {};
    return ct_same(&e, &p);
}

/// Specify the FIPS 203 Section 7.3 decapsulation-key hash check (`H(ek) == dk[768k + 32 .. 768k + 64]`).
pub spec fn dk_ok(dk: Seq<Secret<u8>>, k: int) bool {
    return same_upto(out_seq(part(dk, 384 * k, 384 * k + 32), 136, 6, 0, 32), part(dk, 768 * k + 32, 32), 32);
}

@constant_time
fn hash_check(dk: []Secret<u8>, k: usize) Secret<bool>
    requires 2 <= k && k <= 4 && dk.len() as int == 768 * k as int + 96
    ensures |r| r.value() == dk_ok(dk.view(), k as int)
{
    let ekp = bytes_at(dk, 384 * k, 384 * k + 32);
    assert ekp.view() == part(dk.view(), 384 * k as int, 384 * k as int + 32) by {};
    let h = h_of(&ekp);
    let hh = bytes_at(dk, 768 * k + 32, 32);
    assert hh.view() == part(dk.view(), 768 * k as int + 32, 32) by {};
    let r = ct_same(&h, &hh);

    assert r.value() == same_upto(
        out_seq(part(dk.view(), 384 * k as int, 384 * k as int + 32), 136, 6, 0, 32),
        part(dk.view(), 768 * k as int + 32, 32),
        32,
    ) by {};
    return r;
}

fn random_into(v: []mut Secret<u8>) bool
    requires v.len() <= 64
    ensures v.len() == old(v.len())
{
    let mut raw = [0u8; 64];
    if entropy::fill(&mut raw[0..v.len()]).is_err() {
        return false;
    }
    for j in 0..v.len()
        invariant v.len() == old(v.len())
    {
        v[j] = Secret::new(raw[j]);
    }
    return true;
}

/// Generate an ML-KEM keypair of rank `k` into `ek` and `dk` from 64 bytes of OS entropy (FIPS 203 Algorithm 19).
///
/// Errors: returns `false` if `k` is invalid, buffer lengths do not match [`ek_len`]/[`dk_len`], OS
/// entropy fails, or `SampleNTT` hits [`SAMPLE_ITERATIONS`].
pub fn keygen(k: usize, ek: []mut Secret<u8>, dk: []mut Secret<u8>) bool
    ensures ek.len() == old(ek.len()) && dk.len() == old(dk.len())
{
    if k < 2 || k > 4 || ek.len() != 384 * k + 32 || dk.len() != 768 * k + 96 {
        return false;
    }
    let mut s = new_bytes(64);
    if !random_into(&mut s) {
        return false;
    }
    let d = bytes_at(&s, 0, 32);
    let z = bytes_at(&s, 32, 32);
    return keygen_internal(&d, &z, k, ek, dk);
}

/// Validate `ek` and encapsulate a 32-byte shared secret `key` and ciphertext `c` (FIPS 203 Algorithm 20).
///
/// Errors: returns `false` if `k` is invalid, lengths mismatch [`ek_len`]/[`ct_len`]/`32`, `ek` fails
/// [`ek_ok`], OS entropy fails, or `SampleNTT` hits [`SAMPLE_ITERATIONS`].
pub fn encaps(ek: []Secret<u8>, k: usize, c: []mut Secret<u8>, key: []mut Secret<u8>) bool
    ensures |ok| c.len() == old(c.len()) && key.len() == old(key.len())
    ensures |ok| ok ==> 2 <= k && k <= 4 && ek.len() as int == 384 * k as int + 32 && ek_ok(ek.view(), k as int)
{
    if k < 2 || k > 4 || ek.len() != 384 * k + 32 || c.len() != ct_len(k) || key.len() != 32 {
        return false;
    }
    if !modulus_check(ek, k).declassify() {
        return false;
    }
    let mut m = new_bytes(32);
    if !random_into(&mut m) {
        return false;
    }
    return encaps_internal(ek, &m, k, c, key);
}

/// Validate `dk` and decapsulate ciphertext `c` into 32-byte shared secret `key` (FIPS 203 Algorithm 21).
///
/// Errors: returns `false` leaving `key` unchanged if `k` is invalid, lengths mismatch [`dk_len`]/[`ct_len`]/`32`,
/// or `dk` fails [`dk_ok`]; malformed ciphertexts trigger constant-time implicit rejection.
pub fn decaps(dk: []Secret<u8>, c: []Secret<u8>, k: usize, key: []mut Secret<u8>) bool
    ensures |ok| key.len() == old(key.len()) && (!ok ==> key.view() == old(key.view()))
    ensures |ok| ok == (2 <= k && k <= 4 && dk.len() as int == 768 * k as int + 96 && c.len() as int == ct_len_of(
        k as int,
    ) && key.len() == 32 && dk_ok(dk.view(), k as int))
    ensures |ok| ok ==> key.view() == copied(old(key.view()), 0, key_dec(dk.view(), c.view(), k as int), 0)
{
    if k < 2 || k > 4 || dk.len() != 768 * k + 96 || c.len() != ct_len(k) || key.len() != 32 {
        return false;
    }
    if !hash_check(dk, k).declassify() {
        return false;
    }
    let kk = decaps_internal(dk, c, k);
    copy_bytes(key, 0, &kk);
    return true;
}
