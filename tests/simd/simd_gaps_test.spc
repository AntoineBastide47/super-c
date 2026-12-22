// Coverage for native SIMD extensions:
// - Gap 1: `simd::native_lanes<T>()` and opt-in runtime width dispatch `simd::dispatch_width`
// - Gap 2: `widening_add`, `widening_mul`, `pairwise_add_widen`, `pairwise_dot`, `dot4_add`
// - Gap 3: `load_interleaved{2,3,4}` and `store_interleaved{2,3,4}` with single bounds check
// - Gap 4: `simd::slide<K>`, `simd::swizzle2_or_zero`, and `simd::swizzle2_checked`
// - Gap 5A: contract-gated strict fast ops (`min_finite`, `max_finite`, `cast_in_range`, `narrow_in_range`)
// - Gap 5B: `std::simd::approx` (all 20 functions, CTFE rejection, UB-free `--emit-c`, prover contracts)
import std::simd;
import std::simd::approx;
import tests::harness as h;
import tests::cli_harness as cli;

// ---- Gap 1: native_lanes<T>() and dispatch_width ------------------------------------------------------

const NL_U8: usize = simd::native_lanes::<u8>();
const NL_I16: usize = simd::native_lanes::<i16>();
const NL_F32: usize = simd::native_lanes::<f32>();
const NL_F64: usize = simd::native_lanes::<f64>();

static_assert(NL_U8 >= 16 && (NL_U8 & NL_U8 - 1) == 0, "native_lanes<u8> power of 2 >= 16");
static_assert(NL_U8 == NL_I16 * 2, "native_lanes scales by element width (u8 vs i16)");
static_assert(NL_U8 == NL_F32 * 4, "native_lanes scales by element width (u8 vs f32)");
static_assert(NL_U8 == NL_F64 * 8, "native_lanes scales by element width (u8 vs f64)");

const fn sum_sq_kernel<const N: usize>(xs: []f32) f32 {
    let mut acc = Simd::<f32, N>::splat(0.0);
    let mut i: usize = 0;
    while i + N <= xs.len() {
        let v = simd::load::<f32, N>(xs, i);
        acc = acc + v * v;
        i += N;
    }
    let mut total = simd::reduce_add_ordered(acc);
    while i < xs.len() {
        total += xs[i] * xs[i];
        i += 1;
    }
    return total;
}

@test
fn gap1_native_lanes_and_dispatch_width() {
    assert(NL_U8 == simd::native_lanes::<u8>());
    assert(NL_F32 == simd::native_lanes::<f32>());

    let mut data: [f32; 37] = [0.0; 37];
    let mut want: f32 = 0.0;
    for i in 0..37usize {
        data[i] = i as f32 * 0.5 - 3.0;
        want += data[i] * data[i];
    }
    let sl = data[0..37];
    let got_native = sum_sq_kernel::<NL_F32>(sl);
    let got_dispatch = simd::dispatch_width::<f32>(
        || sum_sq_kernel::<4>(sl),
        || sum_sq_kernel::<8>(sl),
        || sum_sq_kernel::<16>(sl),
    );
    let d1 = if got_native > want {
        got_native - want
    } else {
        want - got_native
    };
    let d2 = if got_dispatch > want {
        got_dispatch - want
    } else {
        want - got_dispatch
    };
    assert(d1 < 1e-3);
    assert(d2 < 1e-3);
}

// ---- Gap 2: widening_add, widening_mul, pairwise_add_widen, pairwise_dot, dot4_add --------------------

const fn gap2_ctfe_check() bool {
    let a8 = i8x16::from_array([-128, -1, 0, 1, 127, 64, -64, 10, 20, -20, 30, -30, 40, -40, 50, -50]);
    let b8 = i8x16::from_array([-128, -1, 5, 127, 127, 64, -64, -10, 2, -2, 3, -3, 4, -4, 5, -5]);
    let (alo, ahi) = simd::widening_add::<i16>(a8, b8);
    if alo[0] != -256 || alo[1] != -2 || alo[4] != 254 || ahi[0] != 22 || ahi[7] != -55 {
        return false;
    }
    let (mlo, mhi) = simd::widening_mul::<i16>(a8, b8);
    if mlo[0] != 16384 || mlo[4] != 16129 || mhi[0] != 40 || mhi[7] != 250 {
        return false;
    }
    let pw = simd::pairwise_add_widen::<i16>(a8);
    if pw[0] != -129 || pw[1] != 1 || pw[2] != 191 || pw[7] != 0 {
        return false;
    }
    let pd = simd::pairwise_dot::<i16>(a8, b8);
    if pd[0] != 16385 || pd[1] != 127 || pd[2] != 20225 {
        return false;
    }
    let u8a = u8x16::from_array([200, 100, 50, 25, 1, 2, 3, 4, 255, 255, 255, 255, 10, 20, 30, 40]);
    let u8b = u8x16::from_array([100, 200, 10, 20, 5, 6, 7, 8, 255, 255, 255, 255, 2, 3, 4, 5]);
    let (ulo, uhi) = simd::widening_add::<u16>(u8a, u8b);
    if ulo[0] != 300 || uhi[0] != 510 {
        return false;
    }
    let acc = i32x4::from_array([10, 20, 30, 40]);
    let d4 = simd::dot4_add(acc, a8, b8);
    // lane 0: 10 + (-128*-128 + -1*-1 + 0*5 + 1*127) = 10 + 16384 + 1 + 0 + 127 = 16522
    if d4[0] != 16522 {
        return false;
    }
    return true;
}

static_assert(gap2_ctfe_check(), "Gap 2 ops at compile time");

@test
fn gap2_widening_pairwise_dot4() {
    assert(gap2_ctfe_check());

    // Signed/unsigned 8-bit, 16-bit, 32-bit runtime verification against scalar loops.
    let a16 = i16x8::from_array([-32768, 32767, -100, 200, 300, -400, 500, -600]);
    let b16 = i16x8::from_array([-32768, 32767, 50, -60, 70, -80, 90, -100]);
    let (wlo, whi) = simd::widening_add::<i32>(a16, b16);
    let (mlo, mhi) = simd::widening_mul::<i32>(a16, b16);
    for i in 0..4usize {
        assert(wlo[i] == a16[i] as i32 + b16[i] as i32);
        assert(whi[i] == a16[i + 4] as i32 + b16[i + 4] as i32);
        assert(mlo[i] == a16[i] as i32 * b16[i] as i32);
        assert(mhi[i] == a16[i + 4] as i32 * b16[i + 4] as i32);
    }
    let pw16 = simd::pairwise_add_widen::<i32>(a16);
    let pd16 = simd::pairwise_dot::<i32>(a16, b16);
    for i in 0..4usize {
        assert(pw16[i] == a16[2 * i] as i32 + a16[2 * i + 1] as i32);
        let want_pd = a16[2 * i] as i32 * b16[2 * i] as i32 + a16[2 * i + 1] as i32 * b16[2 * i + 1] as i32;
        assert(pd16[i] == want_pd);
    }

    // Mixed-sign dot4_add (u8 x i8 and i8 x u8)
    let ua = u8x16::from_array([1, 2, 3, 4, 250, 251, 252, 253, 10, 20, 30, 40, 5, 6, 7, 8]);
    let sb = i8x16::from_array([-1, 2, -3, 4, -2, 1, -1, 2, 3, -3, 2, -2, 127, -128, 1, -1]);
    let acc = i32x4::from_array([100, -50, 0, 7]);
    let d_us = simd::dot4_add(acc, ua, sb);
    let d_su = simd::dot4_add(acc, sb, ua);
    for k in 0..4usize {
        let mut s = acc[k];
        for j in 0..4usize {
            s = s.wrapping_add(ua[4 * k + j] as i32 * sb[4 * k + j] as i32);
        }
        assert(d_us[k] == s);
        assert(d_su[k] == s);
    }
}

// ---- Gap 3: interleaved multi-way loads & stores ------------------------------------------------------

const fn gap3_ctfe_check() bool {
    let mut buf: [u8; 64] = [0; 64];
    for i in 0..16usize {
        buf[4 * i] = (i * 4) as u8;
        buf[4 * i + 1] = (i * 4 + 1) as u8;
        buf[4 * i + 2] = (i * 4 + 2) as u8;
        buf[4 * i + 3] = (i * 4 + 3) as u8;
    }
    let ch = simd::load_interleaved4::<u8, 16>(buf[0..64], 0);
    let r = ch[0];
    let g = ch[1];
    let b = ch[2];
    let a = ch[3];
    if r[0] != 0 || g[0] != 1 || b[0] != 2 || a[0] != 3 || r[15] != 60 || a[15] != 63 {
        return false;
    }
    let mut out: [u8; 64] = [0; 64];
    simd::store_interleaved4(out[0..64], 0, [a, b, g, r]);
    if out[0] != 3 || out[1] != 2 || out[2] != 1 || out[3] != 0 || out[60] != 63 || out[63] != 60 {
        return false;
    }
    return true;
}

static_assert(gap3_ctfe_check(), "Gap 3 interleaved load/store at compile time");

@test
fn gap3_interleaved_loads_stores() {
    assert(gap3_ctfe_check());

    // 2-way, 3-way, 4-way with non-zero start offset on f32x4 and u8x16.
    let mut fbuf: [f32; 20] = [0.0; 20];
    for i in 0..20usize {
        fbuf[i] = i as f32;
    }
    let c = simd::load_interleaved2::<f32, 4>(fbuf[0..20], 2);
    for k in 0..4usize {
        assert(c[0][k] == fbuf[2 + 2 * k]);
        assert(c[1][k] == fbuf[2 + 2 * k + 1]);
    }
    let mut fout2: [f32; 12] = [0.0; 12];
    simd::store_interleaved2(fout2[0..12], 1, [c[1], c[0]]);
    for k in 0..4usize {
        assert(fout2[1 + 2 * k] == c[1][k]);
        assert(fout2[1 + 2 * k + 1] == c[0][k]);
    }

    let t = simd::load_interleaved3::<f32, 4>(fbuf[0..20], 3);
    for k in 0..4usize {
        assert(t[0][k] == fbuf[3 + 3 * k]);
        assert(t[1][k] == fbuf[3 + 3 * k + 1]);
        assert(t[2][k] == fbuf[3 + 3 * k + 2]);
    }
    let mut fout3: [f32; 16] = [0.0; 16];
    simd::store_interleaved3(fout3[0..16], 2, [t[2], t[1], t[0]]);
    for k in 0..4usize {
        assert(fout3[2 + 3 * k] == t[2][k]);
        assert(fout3[2 + 3 * k + 1] == t[1][k]);
        assert(fout3[2 + 3 * k + 2] == t[0][k]);
    }

    let q = simd::load_interleaved4::<f32, 4>(fbuf[0..20], 4);
    for k in 0..4usize {
        assert(q[0][k] == fbuf[4 + 4 * k]);
        assert(q[1][k] == fbuf[4 + 4 * k + 1]);
        assert(q[2][k] == fbuf[4 + 4 * k + 2]);
        assert(q[3][k] == fbuf[4 + 4 * k + 3]);
    }
    let mut fout4: [f32; 20] = [0.0; 20];
    simd::store_interleaved4(fout4[0..20], 4, [q[3], q[2], q[1], q[0]]);
    for k in 0..4usize {
        assert(fout4[4 + 4 * k] == q[3][k]);
        assert(fout4[4 + 4 * k + 1] == q[2][k]);
        assert(fout4[4 + 4 * k + 2] == q[1][k]);
        assert(fout4[4 + 4 * k + 3] == q[0][k]);
    }
}

// ---- Gap 4: slide<K> and swizzle2_or_zero / swizzle2_checked ------------------------------------------

const fn gap4_ctfe_check() bool {
    let a = u8x16::from_array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
    let b = u8x16::from_array([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]);
    let s0 = simd::slide::<0>(a, b);
    let s3 = simd::slide::<3>(a, b);
    let s16 = simd::slide::<16>(a, b);
    if !s0.equal(a).all() || !s16.equal(b).all() || s3[0] != 3 || s3[12] != 15 || s3[13] != 16 || s3[15] != 18 {
        return false;
    }
    let idx = u8x16::from_array([0, 15, 16, 31, 32, 255, 7, 24, 1, 17, 2, 18, 33, 14, 30, 40]);
    let (res, oob) = simd::swizzle2_checked(a, b, idx);
    if res[0] != 0 || res[1] != 15 || res[2] != 16 || res[3] != 31 || res[4] != 0 || res[5] != 0 || res[7] != 24 {
        return false;
    }
    if oob.get(3) || !oob.get(4) || !oob.get(5) || !oob.get(12) || !oob.get(15) {
        return false;
    }
    return true;
}

static_assert(gap4_ctfe_check(), "Gap 4 slide and swizzle2 at compile time");

@test
fn gap4_slide_and_swizzle2() {
    assert(gap4_ctfe_check());

    let a = i32x4::from_array([10, 20, 30, 40]);
    let b = i32x4::from_array([50, 60, 70, 80]);
    assert(simd::slide::<1>(a, b).equal(i32x4::from_array([20, 30, 40, 50])).all());
    assert(simd::slide::<2>(a, b).equal(i32x4::from_array([30, 40, 50, 60])).all());
    assert(simd::slide::<3>(a, b).equal(i32x4::from_array([40, 50, 60, 70])).all());

    let idx = u32x4::from_array([7, 0, 8, 3]);
    let z = simd::swizzle2_or_zero(a, b, idx);
    let (zc, oob) = simd::swizzle2_checked(a, b, idx);
    assert(z.equal(i32x4::from_array([80, 10, 0, 40])).all());
    assert(zc.equal(z).all());
    assert(oob.to_bits() == 4);
}

// ---- Gap 5A: prover-verified strict fast ops ----------------------------------------------------------

const fn proved_strict_ops(a: f32x4, b: f32x4, n: i32x4) (f32x4, f32x4, i32x4, Simd<i16, 4>)
    requires a.is_finite().all() && b.is_finite().all()
    requires a.greater_equal(f32x4::splat(-1000.0)).all() && a.less_equal(f32x4::splat(1000.0)).all()
    requires n.greater_equal(i32x4::splat(-32768)).all() && n.less_equal(i32x4::splat(32767)).all()
{
    let mn = a.min_finite(b);
    let mx = a.max_finite(b);
    let ci = a.cast_in_range::<i32>();
    let nr = n.narrow_in_range::<i16>();
    return (mn, mx, ci, nr);
}

const fn proved_clamp(x: f32x4, lo: f32x4, hi: f32x4) f32x4
    requires lo.less_equal(hi).all() && x.is_finite().all() && lo.is_finite().all() && hi.is_finite().all()
{
    return simd::clamp(x, lo, hi);
}

static_assert(proved_clamp(f32x4::from_array([-5.0, 2.0, 10.0, 4.0]), f32x4::splat(0.0), f32x4::splat(5.0)).equal(
    f32x4::from_array([0.0, 2.0, 5.0, 4.0]),
).all(), "proved clamp at compile time");

@test
fn gap5a_strict_fast_ops_and_proofs() {
    let a = f32x4::from_array([-12.5, 0.0, 42.9, 999.1]);
    let b = f32x4::from_array([3.0, -4.0, 42.9, 100.0]);
    let n = i32x4::from_array([-32768, -1, 0, 32767]);
    let (mn, mx, ci, nr) = proved_strict_ops(a, b, n);
    assert(mn.equal(f32x4::from_array([-12.5, -4.0, 42.9, 100.0])).all());
    assert(mx.equal(f32x4::from_array([3.0, 0.0, 42.9, 999.1])).all());
    assert(ci.equal(i32x4::from_array([-12, 0, 42, 999])).all());
    assert(nr.equal(Simd::<i16, 4>::from_array([-32768, -1, 0, 32767])).all());
    assert(
        proved_clamp(a, f32x4::splat(0.0), f32x4::splat(50.0)).equal(f32x4::from_array([0.0, 0.0, 42.9, 50.0])).all(),
    );
}

// ---- Gap 5B: std::simd::approx runtime, prover conditional postconditions, CTFE rejection, C-emit -----

fn proved_approx_min(a: f32x4, b: f32x4) f32x4
    requires a.is_finite().all() && b.is_finite().all()
    ensures |r| r.is_finite().all() && r.less_equal(a).all() && r.less_equal(b).all()
{
    return approx::min(a, b);
}

fn proved_approx_clamp(x: f32x4, lo: f32x4, hi: f32x4) f32x4
    requires x.is_finite().all() && lo.is_finite().all() && hi.is_finite().all()
    ensures |r| r.is_finite().all() && r.greater_equal(lo).all()
{
    return approx::clamp(x, lo, hi);
}

fn proved_approx_trunc(a: f32x4) i32x4
    requires a.is_finite().all() && a.greater_equal(f32x4::splat(-1000.0)).all() && a.less_equal(f32x4::splat(1000.0)).all()
    ensures |r| r.equal(a.cast::<i32>()).all()
{
    return approx::trunc_to_i32(a);
}

fn proved_approx_swizzle(v: u8x16) u8x16
    ensures |r| r[0] == v[3] && r[1] == v[2] && r[2] == v[1] && r[3] == v[0]
{
    let idx = u8x16::from_array([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
    return approx::swizzle(v, idx);
}

const fn absf(x: f32) f32 {
    return if x < 0.0 {
        -x
    } else {
        x
    };
}

const fn absd(x: f64) f64 {
    return if x < 0.0 {
        -x
    } else {
        x
    };
}

@test
fn gap5b_approx_runtime_and_proofs() {
    let a = f32x4::from_array([1.0, 4.0, 9.0, 16.0]);
    let b = f32x4::from_array([2.0, 3.0, 10.0, 5.0]);
    let c = f32x4::from_array([0.5, 1.5, 2.5, 3.5]);
    assert(proved_approx_min(a, b).equal(f32x4::from_array([1.0, 3.0, 9.0, 5.0])).all());
    assert(approx::max(a, b).equal(f32x4::from_array([2.0, 4.0, 10.0, 16.0])).all());
    assert(
        proved_approx_clamp(a, f32x4::splat(2.0), f32x4::splat(10.0)).equal(f32x4::from_array([2.0, 4.0, 9.0, 10.0])).all(),
    );
    assert(approx::mul_add(a, b, c).equal(f32x4::from_array([2.5, 13.5, 92.5, 83.5])).all());
    assert(approx::mul_sub(a, b, c).equal(f32x4::from_array([1.5, 10.5, 87.5, 76.5])).all());

    let r0 = approx::rcp(a);
    let r1 = approx::rcp_nr(a);
    let rs0 = approx::rsqrt(a);
    let rs1 = approx::rsqrt_nr(a);
    let q = approx::div(b, a);
    for i in 0..4usize {
        let exact_r = 1.0f32 / a[i];
        let exact_rs = 1.0f32 / a[i].sqrt();
        assert(absf(r0[i] - exact_r) < 0.01 * exact_r);
        assert(absf(r1[i] - exact_r) < 1e-4 * exact_r);
        assert(absf(rs0[i] - exact_rs) < 0.01 * exact_rs);
        assert(absf(rs1[i] - exact_rs) < 1e-4 * exact_rs);
        assert(absf(q[i] - b[i] / a[i]) < 1e-4 * (b[i] / a[i]));
    }

    let da = f64x2::from_array([4.0, 16.0]);
    let db = f64x2::from_array([2.0, 20.0]);
    assert(approx::min(da, db).equal(f64x2::from_array([2.0, 16.0])).all());
    assert(approx::max(da, db).equal(f64x2::from_array([4.0, 20.0])).all());
    assert(absd(approx::rcp_nr(da)[0] - 0.25) < 1e-4);
    assert(absd(approx::rsqrt_nr(da)[0] - 0.5) < 1e-4);

    // Truncations (exact in-range + trap-free on NaN / Inf / out-of-range)
    assert(
        proved_approx_trunc(f32x4::from_array([-3.7, 0.0, 4.9, 100.2])).equal(i32x4::from_array([-3, 0, 4, 100])).all(),
    );
    assert(
        approx::trunc_to_u32(f32x4::from_array([0.0, 1.9, 42.7, 99.1])).equal(u32x4::from_array([0, 1, 42, 99])).all(),
    );
    assert(
        approx::trunc_to_i64(f64x2::from_array([-123456.9, 987654.3])).equal(i64x2::from_array([-123456, 987654])).all(),
    );
    assert(approx::trunc_to_u64(f64x2::from_array([0.5, 987654.3])).equal(u64x2::from_array([0, 987654])).all());
    let _no_trap1 = approx::trunc_to_i32(f32x4::from_array([f32::NAN, f32::INFINITY, -f32::INFINITY, 1e30]));
    let _no_trap2 = approx::trunc_to_u32(f32x4::from_array([f32::NAN, -5.0, f32::INFINITY, 1e30]));
    let _no_trap3 = approx::trunc_to_i64(f64x2::from_array([f64::NAN, 1e300]));
    let _no_trap4 = approx::trunc_to_u64(f64x2::from_array([f64::NAN, -10.0]));

    assert(approx::reduce_min(a) == 1.0);
    assert(approx::reduce_max(a) == 16.0);
    assert(approx::reduce_add(a) == 30.0);
    assert(approx::reduce_mul(a) == 576.0);
    assert(approx::reduce_min(da) == 4.0);
    assert(approx::reduce_max(da) == 16.0);

    assert(
        approx::narrow::<i32, i16, 4>(i32x4::from_array([1, -2, 300, 65537])).equal(
            Simd::<i16, 4>::from_array([1, -2, 300, 1]),
        ).all(),
    );
    let v = u8x16::from_array([10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160]);
    let sw = proved_approx_swizzle(v);
    assert(sw[0] == 40 && sw[1] == 30 && sw[2] == 20 && sw[3] == 10 && sw[15] == 160);
}

// ---- Rung 2: batched compile-time rejections (CTFE + unproved contracts) ------------------------------

@test
fn gap5_compile_time_rejections() {
    let mut b = cli::Batch::new("", "");
    b.add(
        "approx rejected in CTFE",
        "import std::simd::approx;\nconst C: f32x4 = approx::min(f32x4::splat(1.0), f32x4::splat(2.0));\nfn main() i32 { return C[0] as i32; }\n",
        "std::simd::approx operations are not allowed in compile-time evaluation",
    );
    b.add(
        "min_finite requires finite operands",
        "fn f(a: f32x4, b: f32x4) f32x4 { return a.min_finite(b); }\nfn main() i32 { return 0; }\n",
        "cannot prove the 'requires'",
    );
    b.add(
        "cast_in_range requires bounded finite operands",
        "fn f(a: f32x4) i32x4 { return a.cast_in_range::<i32>(); }\nfn main() i32 { return 0; }\n",
        "cannot prove the 'requires'",
    );
    b.add(
        "narrow_in_range requires in-range operands",
        "fn f(a: i32x4) Simd<i16, 4> { return a.narrow_in_range::<i16>(); }\nfn main() i32 { return 0; }\n",
        "cannot prove the 'requires'",
    );
    b.add(
        "approx::min rejects unproved finite ensures",
        "import std::simd::approx;\nfn f(a: f32x4, b: f32x4) f32x4 ensures |r| r.is_finite().all() { return approx::min(a, b); }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    h::expect_build_errs(b);
}

// ---- Rung 3: --emit-c UB-free float-to-int lowering ---------------------------------------------------

@test
fn gap5b_emit_c_uses_ub_free_f2i() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::simd::approx;
@noinline
pub fn t_i32(a: f32x4) i32x4 { return approx::trunc_to_i32(a); }
@noinline
pub fn t_u32(a: f32x4) u32x4 { return approx::trunc_to_u32(a); }
@noinline
pub fn t_i64(a: f64x2) i64x2 { return approx::trunc_to_i64(a); }
@noinline
pub fn t_u64(a: f64x2) u64x2 { return approx::trunc_to_u64(a); }
fn main() i32 {
    let x = f32x4::splat(1.5);
    let y = f64x2::splat(2.5);
    return t_i32(x)[0] + t_u32(x)[0] as i32 + t_i64(y)[0] as i32 + t_u64(y)[0] as i32;
}
)",
    );
    let rb = p.compile_flags_env("", "main.spc", "SC_UNITY_MAX=0");
    assert(rb.ok(), "debug emit-c builds");
    assert(p.gen_has("main.c", "__sc_f2i_i32"), "trunc_to_i32 uses __sc_f2i_i32");
    assert(p.gen_has("main.c", "__sc_f2i_u32"), "trunc_to_u32 uses __sc_f2i_u32");
    assert(p.gen_has("main.c", "__sc_f2i_i64"), "trunc_to_i64 uses __sc_f2i_i64");
    assert(p.gen_has("main.c", "__sc_f2i_u64"), "trunc_to_u64 uses __sc_f2i_u64");
}

// ---- Rung 4: batched runtime trap tests (single bounds check on interleaved load/store) ---------------

@test
fn gap3_interleaved_oob_traps() {
    let mut b = h::ExitBatch::new();
    b.add_trap(
        "load_interleaved4 out of bounds",
        "import std::simd;\nstatic mut SINK: usize = 1;\n@noinline\nfn start() usize { return unsafe SINK; }\nfn main() i32 {\n    let buf: [f32; 16] = [0.0; 16];\n    let ch = simd::load_interleaved4::<f32, 4>(buf[0..16], start());\n    return ch[0][0] as i32;\n}\n",
        "slice range out of bounds",
    );
    b.add_trap(
        "store_interleaved4 out of bounds",
        "import std::simd;\nstatic mut SINK: usize = 1;\n@noinline\nfn start() usize { return unsafe SINK; }\nfn main() i32 {\n    let mut buf: [f32; 16] = [0.0; 16];\n    let v = f32x4::splat(1.0);\n    simd::store_interleaved4(buf[0..16], start(), [v, v, v, v]);\n    return buf[0] as i32;\n}\n",
        "slice range out of bounds",
    );
    b.run();
}
