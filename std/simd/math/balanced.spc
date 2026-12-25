// Balanced SIMD elementary math functions (`<= 3.5 ULP` across all `f32` and `f64` inputs).
// Preserves IEEE/C Annex F special values and subnormals, and produces identical bits on
// every target and at compile time (NaN sign/payload aside). Drops the double-word steps
// of `std::simd::math` for higher throughput at slightly wider ULP error.
import std::simd::math::lane as *;

fn expm1_r<T: Lane, const P: Poly, const N: usize>(r: Simd<T, N>) Simd<T, N> {
    return (r * r).fma(r.fma(T::poly::<P>(r), sp(0.5)), r);
}

fn reduce_ln2<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let k = (x * kc.log2e_hi).round_even();
    return ((-k).fma(Simd::splat(kc.ln2_lo), (-k).fma(Simd::splat(kc.ln2_hi), x)), k);
}

/// Compute `e^x` per lane within `<= 3.5 ULP`.
///
/// ```superc
/// # import std::simd::math::balanced;
/// # fn main() i32 {
/// let v = balanced::exp(f32x4::splat(0.0));
/// assert(v[0] == 1.0);
/// # return 0;
/// # }
/// ```
pub fn exp<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (r, k) = reduce_ln2(x);
    return exp_fin(x, kc.exp_max, kc.exp_min, 0.0, sp::<T, N>(1.0) + expm1_r::<T, {Poly::ExpB}, N>(r), k);
}

/// Compute `2^x` per lane within `<= 3.5 ULP`.
pub fn exp2<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let k = x.round_even();
    let r = (x - k) * kc.ln2_hi;
    return exp_fin(x, kc.exp2_max, kc.exp2_min, 0.0, sp::<T, N>(1.0) + expm1_r::<T, {Poly::ExpB}, N>(r), k);
}

/// Compute `10^x` per lane within `<= 3.5 ULP`.
pub fn exp10<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let k = (x * kc.log2_10).round_even();
    let r = (-k).fma(Simd::splat(kc.lg2_lo), (-k).fma(Simd::splat(kc.lg2_hi), x));
    let s = r * kc.ln10_hi;
    return exp_fin(x, kc.exp10_max, kc.exp10_min, 0.0, sp::<T, N>(1.0) + expm1_r::<T, {Poly::ExpB}, N>(s), k);
}

fn expm1_k<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let (r, k) = reduce_ln2(x);
    let q = expm1_r::<T, {Poly::ExpP}, N>(r);
    let y = sp::<T, N>(1.0) + q;
    let t = T::pow2i(at_most(k, Simd::splat(kc.sub_bits)));
    return (choose(k.greater_than(Simd::splat(kc.sub_bits)), scale(y, k), t.fma(q, t - T::c(1.0))), y, k);
}

/// Compute `e^x - 1` per lane within `<= 3.5 ULP`, preserving accuracy near zero.
pub fn expm1<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (t, _, _) = expm1_k(x);
    return choose(x.equal(sp(0.0)), x, exp_range(x, kc.exp_max, kc.expm1_min, -1.0, t));
}

/// Compute the natural logarithm `ln(x)` per lane within `<= 3.5 ULP`.
pub fn log<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (e, v, _) = T::log_b(x);
    return log_special(x, e.fma(Simd::splat(kc.ln2_hi), e.fma(Simd::splat(kc.ln2_lo), v)));
}

/// Compute the base-2 logarithm `log2(x)` per lane within `<= 3.5 ULP`.
pub fn log2<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (e, v, _) = T::log_b(x);
    return log_special(x, v.fma(Simd::splat(kc.log2e_hi), e));
}

/// Compute the base-10 logarithm `log10(x)` per lane within `<= 3.5 ULP`.
pub fn log10<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (e, v, _) = T::log_b(x);
    return log_special(x, e.fma(Simd::splat(kc.lg2_hi), v.fma(Simd::splat(kc.log10e_hi), e * kc.lg2_lo)));
}

fn log1p_v<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let u = sp::<T, N>(1.0) + x;
    let c = x - (u - T::c(1.0));
    let (e, v, im) = T::log_b(u);
    let cu = c * im * T::pow2i(at_most(at_least(-e, Simd::splat(kc.emin)), Simd::splat(kc.emax)));
    return (e.fma(Simd::splat(kc.ln2_hi), v + e.fma(Simd::splat(kc.ln2_lo), cu)), u);
}

/// Compute `ln(1 + x)` per lane within `<= 3.5 ULP`, preserving accuracy near zero.
pub fn log1p<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (y, u) = log1p_v(x);
    return choose(x.equal(sp(0.0)), x, log_special(u, y));
}

/// Compute `x^y` per lane within `<= 3.5 ULP` (C Annex F: `pow(x, +-0) = 1`, `pow(1, y) = 1`).
pub fn pow<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>) Simd<T, N> {
    let (yi, yo) = pow_parity(y);
    return pow_dw(x, y, sp(0.0), yi, yo);
}

/// Raise each lane of `x` to integer power `n` within `<= 3.5 ULP`.
pub fn powi<T: Lane, const N: usize>(x: Simd<T, N>, n: Simd<i32, N>) Simd<T, N> {
    let (yh, yl) = T::of_i32(n);
    return pow_dw(x, yh, yl, Mask::<N>::splat(true), (n & 1).equal(Simd::splat(1)));
}

fn pow_dw<T: Lane, const N: usize>(x: Simd<T, N>, yh: Simd<T, N>, yl: Simd<T, N>, yint: Mask<N>, yodd: Mask<N>) Simd<
    T,
    N
> {
    let (lh, ll) = T::logk(x.abs());
    let (zh, z0) = two_prod(yh, lh);
    let zl = yh.fma(ll, yl.fma(lh, z0));
    let (r, k) = reduce_ln2(zh);
    return pow_finish(x, yh, yint, yodd, zh, scale(sp::<T, N>(1.0) + expm1_r::<T, {Poly::ExpB}, N>(r + zl), k));
}

/// Compute the real cube root `cbrt(x)` per lane within `<= 3.5 ULP`.
pub fn cbrt<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (c, y, q) = cbrt_start::<T, {Poly::CbrtB}, N>(x.abs());
    let y3 = y * y * y;
    return cbrt_finish(x, y * (y3 + c + c) / (y3 + y3 + c), q);
}

/// Compute `sqrt(x^2 + y^2)` per lane without intermediate overflow or underflow (`<= 3.5 ULP`).
///
/// Note: follows C Annex F so any infinite operand produces `+inf`, even if the other is NaN.
pub fn hypot<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>) Simd<T, N> {
    let hi = x.abs().max_num(y.abs());
    let lo = x.abs().min_num(y.abs());
    let (e, far) = hypot_e(hi);
    let r = if far {
        let hs = scale(hi, -e);
        let ls = scale(lo, -e);
        scale(ls.fma(ls, hs * hs).sqrt(), e)
    } else {
        lo.fma(lo, hi * hi).sqrt()
    };
    return hypot_finish(x, y, r);
}

fn reduce_pio2<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let big = x.abs().greater_equal(Simd::splat(kc.cw_max));
    if unlikely(big.any()) {
        let k = choose(big, sp::<T, N>(0.0), (x * kc.two_over_pi).round_even());
        let fin = x.is_finite();
        let (bq, bh, bl) = T::rem_pio2_big(choose(big & fin, x, Simd::splat(kc.cw_max)));
        let q = k - (k * T::c(0.25)).floor() * T::c(4.0);
        return (choose(big, bq, q), choose(big, choose(fin, bh + bl, x - x), sub_pio2(x, k)));
    }
    let k = (x * kc.two_over_pi).round_even();
    return (k - (k * T::c(0.25)).floor() * T::c(4.0), sub_pio2(x, k));
}

fn sin_r<T: Lane, const N: usize>(r: Simd<T, N>) Simd<T, N> {
    let z = r * r;
    return (z * r).fma(T::poly::<{Poly::SinP}>(z), r);
}

fn cos_r<T: Lane, const N: usize>(r: Simd<T, N>) Simd<T, N> {
    let z = r * r;
    let hz = z * T::c(0.5);
    let w = sp::<T, N>(1.0) - hz;
    return w + (z * z).fma(T::poly::<{Poly::CosP}>(z), sp::<T, N>(1.0) - w - hz);
}

/// Compute the sine of `x` (in radians) per lane within `<= 3.5 ULP`.
pub fn sin<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (q, r) = reduce_pio2(x);
    let v = choose(q.equal(sp(1.0)) | q.equal(sp(3.0)), cos_r(r), sin_r(r));
    let s = choose(q.greater_equal(sp(2.0)), -v, v);
    return choose(x.equal(sp(0.0)), x, s);
}

/// Compute the cosine of `x` (in radians) per lane within `<= 3.5 ULP`.
pub fn cos<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (q, r) = reduce_pio2(x);
    let v = choose(q.equal(sp(1.0)) | q.equal(sp(3.0)), sin_r(r), cos_r(r));
    return choose(q.equal(sp(1.0)) | q.equal(sp(2.0)), -v, v);
}

/// Compute `(sin(x), cos(x))` simultaneously per lane within `<= 3.5 ULP`.
pub fn sincos<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let (q, r) = reduce_pio2(x);
    let odd = q.equal(sp(1.0)) | q.equal(sp(3.0));
    let s0 = sin_r(r);
    let c0 = cos_r(r);
    let s1 = choose(odd, c0, s0);
    let c1 = choose(odd, s0, c0);
    let s = choose(q.greater_equal(sp(2.0)), -s1, s1);
    let c = choose(q.equal(sp(1.0)) | q.equal(sp(2.0)), -c1, c1);
    return (choose(x.equal(sp(0.0)), x, s), c);
}

/// Compute the tangent of `x` (in radians) per lane within `<= 3.5 ULP`.
pub fn tan<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (q, rh, rl) = rem_pio2(x);
    let s0 = sin_r(rh);
    let c0 = cos_r(rh);
    let s = rl.fma(c0, s0);
    let c = (-rl).fma(s0, c0);
    let odd = q.equal(sp(1.0)) | q.equal(sp(3.0));
    let v = choose(odd, -c, s) / choose(odd, s, c);
    return choose(x.equal(sp(0.0)), x, v);
}

/// Compute the arcsine in `[-pi/2, pi/2]` per lane within `<= 3.5 ULP`.
pub fn asin<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let small = a.less_equal(sp(0.5));
    let z = choose(small, a * a, (sp::<T, N>(1.0) - a) * T::c(0.5));
    let s = choose(small, a, z.sqrt());
    let t = (s * z).fma(T::poly::<{Poly::AsinP}>(z), s);
    let big = Simd::<T, N>::splat(kc.pio2_hi) - (t + t - kc.pio2_lo);
    let r = choose(small, t, big);
    return choose(x.equal(sp(0.0)), x, choose(a.greater_than(sp(1.0)) | x.is_nan(), nan(), r.copysign(x)));
}

/// Compute the arccosine in `[0, pi]` per lane within `<= 3.5 ULP`.
pub fn acos<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let small = a.less_equal(sp(0.5));
    let z = choose(small, a * a, (sp::<T, N>(1.0) - a) * T::c(0.5));
    let s = choose(small, x, z.sqrt());
    let t = (s * z).fma(T::poly::<{Poly::AsinP}>(z), s);
    let rs = Simd::<T, N>::splat(kc.pio2_hi) - (t - kc.pio2_lo);
    let rn = Simd::<T, N>::splat(kc.pi_hi) - (t + t - kc.pi_lo);
    let r = choose(small, rs, choose(x.greater_than(sp(0.0)), t + t, rn));
    return choose(a.greater_than(sp(1.0)) | x.is_nan(), nan(), r);
}

fn atan_q<T: Lane, const N: usize>(n: Simd<T, N>, d: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let t = n / d;
    let mid = t.greater_than(Simd::splat(kc.tan_pio8));
    let u = choose(mid, (t - T::c(1.0)) / (t + T::c(1.0)), t);
    let z = u * u;
    let m: Simd<T, N> = choose(mid, sp(0.5), sp(0.0));
    return m * kc.pio2_hi + (z * u).fma(T::poly::<{Poly::AtanP}>(z), m * kc.pio2_lo + u);
}

/// Compute the arctangent in `[-pi/2, pi/2]` per lane within `<= 3.5 ULP`.
pub fn atan<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let inv = a.greater_than(sp(1.0));
    let v = atan_q(choose(inv, sp(1.0), a), choose(inv, a, sp(1.0)));
    let r = choose(inv, Simd::<T, N>::splat(kc.pio2_hi) - (v - kc.pio2_lo), v);
    return choose(x.is_nan() | x.equal(sp(0.0)), x, r.copysign(x));
}

/// Compute the four-quadrant angle of `(x, y)` in `[-pi, pi]` per lane within `<= 3.5 ULP`.
pub fn atan2<T: Lane, const N: usize>(y: Simd<T, N>, x: Simd<T, N>) Simd<T, N> {
    let (n, d, swap) = atan2_nd(y, x);
    return atan2_finish(y, x, swap, choose(n.equal(sp(0.0)), sp(0.0), atan_q(choose(swap, d, n), choose(swap, n, d))));
}

/// Compute the hyperbolic sine `sinh(x)` per lane within `<= 3.5 ULP`.
pub fn sinh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let big = a.greater_than(Simd::splat(kc.hyp_big));
    let (t, y, k) = expm1_k(a);
    let r = choose(big, scale(y, k - T::c(1.0)), (t + t / (t + T::c(1.0))) * T::c(0.5));
    let out = choose(a.greater_than(Simd::splat(kc.cosh_max)), inf(), r);
    return choose(a.less_than(Simd::splat(kc.tiny)) | x.is_nan(), x, out.copysign(x));
}

/// Compute the hyperbolic cosine `cosh(x)` per lane within `<= 3.5 ULP`.
pub fn cosh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let (r, k) = reduce_ln2(a);
    let y = sp::<T, N>(1.0) + expm1_r::<T, {Poly::ExpB}, N>(r);
    let big = a.greater_than(Simd::splat(kc.hyp_big));
    let ks = choose(big, sp(0.0), k);
    let small = y * T::pow2i(ks - T::c(1.0)) + T::pow2i(-ks - T::c(1.0)) / y;
    let r2 = choose(big, scale(y, k - T::c(1.0)), small);
    return choose(x.is_nan(), x, choose(a.greater_than(Simd::splat(kc.cosh_max)), inf(), r2));
}

/// Compute the hyperbolic tangent `tanh(x)` per lane within `<= 3.5 ULP`.
pub fn tanh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let one = a.greater_than(Simd::splat(kc.tanh_one));
    let (t, _, _) = expm1_k(choose(one, sp(0.0), a + a));
    let r = choose(one, sp(1.0), t / (t + T::c(2.0)));
    return choose(a.less_than(Simd::splat(kc.tiny)) | x.is_nan(), x, r.copysign(x));
}

/// Compute the inverse hyperbolic sine `asinh(x)` per lane within `<= 3.5 ULP`.
pub fn asinh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (v, _) = log1p_v(asinh_arg(x.abs()));
    return asinh_finish(x, v);
}

/// Compute the inverse hyperbolic cosine `acosh(x)` per lane within `<= 3.5 ULP` (NaN for `x < 1`).
pub fn acosh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (v, _) = log1p_v(acosh_arg(x));
    return acosh_finish(x, v);
}

/// Compute the inverse hyperbolic tangent `atanh(x)` per lane within `<= 3.5 ULP`.
pub fn atanh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    let (v, _) = log1p_v((a + a) / (sp::<T, N>(1.0) - a));
    return atanh_finish(x, v);
}

fn erfc_k<T: Lane, const N: usize>(a: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let b = at_most(at_least(a, sp(0.5)), Simd::splat(T::kc().erfc_max));
    let (m, e) = T::frexp(b);
    let (g, _) = T::erfc_g(b, (e + T::c(1.0)) * T::c(8.0) + ((m - T::c(1.0)) * T::c(8.0)).floor());
    let (sh, sl) = two_prod(b, b);
    let (r, k) = reduce_ln2(-sh);
    return ((sp::<T, N>(1.0) + expm1_r::<T, {Poly::ExpB}, N>(r - sl)) * g, k);
}

/// Compute the complementary error function `1 - erf(x)` per lane within `<= 3.5 ULP`.
pub fn erfc<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    let lo = a.less_than(sp(0.5));
    let s = if lo.any() {
        sp::<T, N>(1.0) - erf_b(x)
    } else {
        x
    };
    let b = if (!lo).any() {
        let (y, k) = erfc_k(a);
        let c = scale(y, k);
        choose(x.less_than(sp(0.0)), sp::<T, N>(2.0) - c, c)
    } else {
        x
    };
    return choose(lo, s, choose(x.is_nan(), x, b));
}

fn erf_b<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let z = x * x;
    return x.fma(Simd::splat(T::kc().two_sqrtpi_hi), x * z * T::poly::<{Poly::ErfP}>(z));
}
