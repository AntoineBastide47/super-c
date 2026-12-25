// Fast SIMD elementary math functions (`<= 2^-11` relative error on `f32`, `<= 2^-22` on `f64`).
// Preserves NaN and infinity semantics and produces identical bits across targets and CTFE
// (NaN sign/payload aside). Flushes subnormals to zero where noted and omits `erf`/`erfc`.
import std::simd::math::lane as *;
import std::simd::math::balanced as mb;

fn exp_q<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let k = (x * kc.log2e_hi).round_even();
    let r = (-k).fma(Simd::splat(kc.ln2_hi), x);
    return ((r * r).fma(T::poly::<{Poly::ExpF}>(r), r), k);
}

fn ldexp<T: Lane, const N: usize>(y: Simd<T, N>, k: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let emax = Simd::<T, N>::splat(kc.emax);
    let over = at_most(at_least(k - emax, sp(0.0)), emax);
    let v = y * T::pow2i(over) * T::pow2i(at_least(at_most(k, emax), Simd::splat(kc.emin)));
    return choose(k.less_than(Simd::splat(kc.emin)), sp(0.0), v);
}

fn exp_add<T: Lane, const N: usize>(x: Simd<T, N>, c: T, j: f64, y: Simd<T, N>, k: Simd<T, N>) Simd<T, N> {
    let top = (Simd::<T, N>::splat(T::kc().emax) + T::c(1.0 + j)) * c;
    return choose(x.greater_equal(top), inf(), T::add_exp(y, k - T::c(j)));
}

fn exp_fin<T: Lane, const N: usize>(x: Simd<T, N>, lo: T, c: T, r: Simd<T, N>, k: Simd<T, N>) Simd<T, N> {
    let y = exp_add(x, c, 0.0, sp::<T, N>(1.0) + (r * r).fma(T::poly::<{Poly::ExpF}>(r), r), k);
    return choose(x.less_than(Simd::splat(lo)), sp(0.0), y);
}

/// Compute fast `e^x` per lane (subnormal results flush to `0.0`).
///
/// ```superc
/// # import std::simd::math::fast;
/// # fn main() i32 {
/// let v = fast::exp(f32x4::splat(0.0));
/// assert(v[0] == 1.0);
/// # return 0;
/// # }
/// ```
pub fn exp<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let k = (x * kc.log2e_hi).round_even();
    return exp_fin(x, kc.exp_norm, kc.ln2_hi, (-k).fma(Simd::splat(kc.ln2_hi), x), k);
}

/// Compute fast `2^x` per lane (subnormal results flush to `0.0`).
pub fn exp2<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let k = x.round_even();
    return exp_fin(x, kc.emin, T::c(1.0), (x - k) * kc.ln2_hi, k);
}

/// Compute fast `10^x` per lane (subnormal results flush to `0.0`).
pub fn exp10<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let k = (x * kc.log2_10).round_even();
    return exp_fin(x, kc.exp10_norm, kc.lg2_hi, (-k).fma(Simd::splat(kc.lg2_hi), x) * kc.ln10_hi, k);
}

/// Compute fast `e^x - 1` per lane with bounded relative error near zero.
pub fn expm1<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (q, k) = exp_q(x);
    let t = T::pow2i(at_most(k, Simd::splat(kc.sub_bits)));
    let y = choose(
        k.greater_than(Simd::splat(kc.sub_bits)),
        exp_add(x, kc.ln2_hi, 0.0, sp::<T, N>(1.0) + q, k),
        t.fma(q, t - T::c(1.0)),
    );
    return choose(x.equal(sp(0.0)), x, choose(x.less_than(Simd::splat(kc.expm1_min)), sp(-1.0), y));
}

fn log_ev<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let (m0, e0) = T::frexp(x);
    let (f, e) = log_split_m(m0, e0);
    return (e, log1p_s(f));
}

fn log1p_s<T: Lane, const N: usize>(f: Simd<T, N>) Simd<T, N> {
    let s = f / (sp::<T, N>(2.0) + f);
    let z = s * s;
    return (s * z).fma(T::poly::<{Poly::LogF}>(z), s + s);
}

fn log_flush<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>) Simd<T, N> {
    let r = choose(x.equal(inf()), x, choose(x.less_than(Simd::splat(T::kc().min_normal)), -inf::<T, N>(), y));
    return choose(x.greater_equal(sp(0.0)), r, nan());
}

/// Compute fast natural logarithm `ln(x)` per lane (subnormal inputs flush to `0.0`).
pub fn log<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (e, v) = log_ev(x);
    return log_flush(x, e.fma(Simd::splat(T::kc().ln2_hi), v));
}

/// Compute fast base-2 logarithm `log2(x)` per lane (subnormal inputs flush to `0.0`).
pub fn log2<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (e, v) = log_ev(x);
    return log_flush(x, v.fma(Simd::splat(T::kc().log2e_hi), e));
}

/// Compute fast base-10 logarithm `log10(x)` per lane (subnormal inputs flush to `0.0`).
pub fn log10<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (e, v) = log_ev(x);
    return log_flush(x, e.fma(Simd::splat(kc.lg2_hi), v * kc.log10e_hi));
}

fn log1p_v<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let u = sp::<T, N>(1.0) + x;
    let (e, v) = log_ev(u);
    let v0 = log1p_s(x);
    return (choose(e.equal(sp(0.0)), v0, e.fma(Simd::splat(T::kc().ln2_hi), v)), u);
}

/// Compute fast `ln(1 + x)` per lane with bounded relative error near zero.
pub fn log1p<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (y, u) = log1p_v(x);
    let r = choose(u.equal(inf()), u, choose(u.equal(sp(0.0)), -inf::<T, N>(), y));
    return choose(x.equal(sp(0.0)) | x.is_nan(), x, choose(u.greater_equal(sp(0.0)), r, nan()));
}

/// Compute fast `x^y` per lane with C Annex F special-value handling.
pub fn pow<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>) Simd<T, N> {
    let (yi, yo) = pow_parity(y);
    return pow_f(x, y, yi, yo);
}

/// Raise each lane of `x` to integer power `n`.
pub fn powi<T: Lane, const N: usize>(x: Simd<T, N>, n: Simd<i32, N>) Simd<T, N> {
    let (y, _) = T::of_i32(n);
    return pow_f(x, y, Mask::<N>::splat(true), (n & 1).equal(Simd::splat(1)));
}

fn pow_f<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>, yint: Mask<N>, yodd: Mask<N>) Simd<T, N> {
    let z = y * mb::log(x.abs());
    let (q, k) = exp_q(z);
    return pow_finish(x, y, yint, yodd, z, ldexp(sp::<T, N>(1.0) + q, k));
}

/// Compute fast real cube root `cbrt(x)` per lane.
pub fn cbrt<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (c, y, q) = cbrt_start::<T, {Poly::CbrtP}, N>(x.abs());
    return cbrt_finish(x, y - (y * y * y - c) / (y * y * T::c(3.0)), q);
}

/// Compute unscaled `sqrt(x^2 + y^2)` per lane (may overflow/underflow on extreme inputs).
///
/// Note: any infinite operand yields `+inf`, even if the other is NaN.
pub fn hypot<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>) Simd<T, N> {
    return hypot_finish(x, y, x.fma(x, y * y).sqrt());
}

fn sin_r<T: Lane, const N: usize>(r: Simd<T, N>) Simd<T, N> {
    let z = r * r;
    return (r * z).fma(T::poly::<{Poly::SinF}>(z), r);
}

fn odd_neg<T: Lane, const N: usize>(q: Simd<T, N>, v: Simd<T, N>) Simd<T, N> {
    return choose((q * T::c(0.5)).floor().not_equal(q * T::c(0.5)), -v, v);
}

/// Compute fast `sin(x)` per lane for `|x| <= 2^13` (`f32`) or `|x| <= 2^24` (`f64`).
pub fn sin<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let q = (x * T::kc().two_over_pi * T::c(0.5)).round_even();
    return choose(x.equal(sp(0.0)), x, odd_neg(q, sin_r(sub_pio2(x, q + q))));
}

/// Compute fast `cos(x)` per lane for `|x| <= 2^13` (`f32`) or `|x| <= 2^24` (`f64`).
pub fn cos<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let q = (x * T::kc().two_over_pi * T::c(0.5) - T::c(0.5)).round_even();
    return odd_neg(q + T::c(1.0), sin_r(sub_pio2(x, q.fma(sp(2.0), sp(1.0)))));
}

/// Compute fast `(sin(x), cos(x))` per lane for `|x| <= 2^13` (`f32`) or `|x| <= 2^24` (`f64`).
pub fn sincos<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    return (sin(x), cos(x));
}

/// Compute fast `tan(x)` per lane for `|x| <= 2^13` (`f32`) or `|x| <= 2^24` (`f64`).
pub fn tan<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let k = (x * T::kc().two_over_pi).round_even();
    let r = sub_pio2(x, k);
    let z = r * r;
    let t = (r * z).fma(T::poly::<{Poly::TanF}>(z), r);
    return choose(x.equal(sp(0.0)), x, choose((k * T::c(0.5)).floor().not_equal(k * T::c(0.5)), T::c(-1.0) / t, t));
}

/// Compute fast arcsine in `[-pi/2, pi/2]` per lane.
pub fn asin<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let small = a.less_equal(sp(0.5));
    let z = choose(small, a * a, (sp::<T, N>(1.0) - a) * T::c(0.5));
    let s = choose(small, a, z.sqrt());
    let t = (s * z).fma(T::poly::<{Poly::AsinF}>(z), s);
    let r = choose(small, t, Simd::<T, N>::splat(kc.pio2_hi) - (t + t));
    return choose(a.greater_than(sp(1.0)), nan(), choose(x.is_nan(), x, r.copysign(x)));
}

/// Compute fast arccosine in `[0, pi]` per lane.
pub fn acos<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let small = a.less_equal(sp(0.5));
    let z = choose(small, a * a, (sp::<T, N>(1.0) - a) * T::c(0.5));
    let s = choose(small, x, z.sqrt());
    let t = (s * z).fma(T::poly::<{Poly::AsinF}>(z), s);
    let r = choose(
        small,
        Simd::<T, N>::splat(kc.pio2_hi) - t,
        choose(x.greater_than(sp(0.0)), t + t, Simd::<T, N>::splat(kc.pi_hi) - (t + t)),
    );
    return choose(a.greater_than(sp(1.0)), nan(), choose(x.is_nan(), x, r));
}

fn atan_q<T: Lane, const N: usize>(n: Simd<T, N>, d: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let t = n / d;
    let mid = t.greater_than(Simd::splat(kc.tan_pio8));
    let u = choose(mid, (t - T::c(1.0)) / (t + T::c(1.0)), t);
    let z = u * u;
    let m: Simd<T, N> = choose(mid, sp(0.5), sp(0.0));
    return m * kc.pio2_hi + (z * u).fma(T::poly::<{Poly::AtanF}>(z), u);
}

/// Compute fast arctangent in `[-pi/2, pi/2]` per lane.
pub fn atan<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    let inv = a.greater_than(sp(1.0));
    let v = atan_q(choose(inv, sp(1.0), a), choose(inv, a, sp(1.0)));
    let r = choose(inv, Simd::<T, N>::splat(T::kc().pio2_hi) - v, v);
    return choose(x.is_nan() | x.equal(sp(0.0)), x, r.copysign(x));
}

/// Compute fast four-quadrant angle of `(x, y)` in `[-pi, pi]` per lane.
pub fn atan2<T: Lane, const N: usize>(y: Simd<T, N>, x: Simd<T, N>) Simd<T, N> {
    let (n, d, swap) = atan2_nd(y, x);
    return atan2_finish(y, x, swap, choose(n.equal(sp(0.0)), sp(0.0), atan_q(choose(swap, d, n), choose(swap, n, d))));
}

fn expm1_k<T: Lane, const N: usize>(a: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let (q, k) = exp_q(a);
    let t = T::pow2i(at_most(k, Simd::splat(kc.sub_bits)));
    return (t.fma(q, t - T::c(1.0)), sp::<T, N>(1.0) + q, k);
}

/// Compute fast hyperbolic sine `sinh(x)` per lane.
pub fn sinh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let (t, y, k) = expm1_k(a);
    let r = choose(
        a.greater_than(Simd::splat(kc.hyp_big)),
        exp_add(a, kc.ln2_hi, 1.0, y, k),
        (t + t / (t + T::c(1.0))) * T::c(0.5),
    );
    return choose(a.less_than(Simd::splat(kc.tiny)) | x.is_nan(), x, r.copysign(x));
}

/// Compute fast hyperbolic cosine `cosh(x)` per lane.
pub fn cosh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let (q, k) = exp_q(a);
    let y = sp::<T, N>(1.0) + q;
    let big = a.greater_than(Simd::splat(kc.hyp_big));
    let ks = choose(big, sp(0.0), k);
    let r = choose(big, exp_add(a, kc.ln2_hi, 1.0, y, k), y * T::pow2i(ks - T::c(1.0)) + T::pow2i(-ks - T::c(1.0)) / y);
    return choose(x.is_nan(), x, r);
}

/// Compute fast hyperbolic tangent `tanh(x)` per lane.
pub fn tanh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let one = a.greater_than(Simd::splat(kc.tanh_one));
    let (t, _, _) = expm1_k(choose(one, sp(0.0), a + a));
    let r = choose(one, sp(1.0), t / (t + T::c(2.0)));
    return choose(a.less_than(Simd::splat(kc.tiny)) | x.is_nan(), x, r.copysign(x));
}

/// Compute fast inverse hyperbolic sine `asinh(x)` per lane.
pub fn asinh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (v, _) = log1p_v(asinh_arg(x.abs()));
    return asinh_finish(x, v);
}

/// Compute fast inverse hyperbolic cosine `acosh(x)` per lane (NaN for `x < 1`).
pub fn acosh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (v, _) = log1p_v(acosh_arg(x));
    return acosh_finish(x, v);
}

/// Compute fast inverse hyperbolic tangent `atanh(x)` per lane.
pub fn atanh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    let (v, _) = log1p_v((a + a) / (sp::<T, N>(1.0) - a));
    return atanh_finish(x, v);
}
