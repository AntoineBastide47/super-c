// Precise SIMD elementary math functions (`<= 1.0 ULP` across all `f32` and `f64` inputs).
// Preserves IEEE/C Annex F special values and subnormals, and produces identical bits on
// every target and at compile time (NaN sign/payload aside). Also adds matching inherent
// methods (`v.exp()`, etc.) on `Simd<T, N>`; see `std::simd::math::balanced` (<= 3.5 ULP)
// and `std::simd::math::fast` for lower-precision tiers.
import std::simd::math::lane as *;

/// Compute `e^x` per lane within `<= 1.0 ULP`.
///
/// ```superc
/// # import std::simd::math;
/// # fn main() i32 {
/// let v = math::exp(f32x4::splat(0.0));
/// assert(v[0] == 1.0);
/// # return 0;
/// # }
/// ```
pub fn exp<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let k = (x * kc.log2e_hi).round_even();
    let y = exp_rw((-k).fma(Simd::splat(kc.ln2_hi), x), -k * kc.ln2_lo);
    return exp_fin(x, kc.exp_max, kc.exp_min, 0.0, y, k);
}

/// Compute `2^x` per lane within `<= 1.0 ULP`.
pub fn exp2<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let k = x.round_even();
    let r = x - k;
    let (th, t0) = two_prod(r, Simd::splat(kc.ln2_hi));
    let y = exp_rw(th, r.fma(Simd::splat(kc.ln2_lo), t0));
    return exp_fin(x, kc.exp2_max, kc.exp2_min, 0.0, y, k);
}

/// Compute `10^x` per lane within `<= 1.0 ULP`.
pub fn exp10<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let k = (x * kc.log2_10).round_even();
    let r1 = (-k).fma(Simd::splat(kc.lg2_hi), x);
    let t = k * kc.lg2_lo;
    let (r, e) = two_sum(r1, -t);
    let rl = e - k.fma(Simd::splat(kc.lg2_lo), -t);
    let (th, t0) = two_prod(r, Simd::splat(kc.ln10_hi));
    let y = exp_rw(th, r.fma(Simd::splat(kc.ln10_lo), rl.fma(Simd::splat(kc.ln10_hi), t0)));
    return exp_fin(x, kc.exp10_max, kc.exp10_min, 0.0, y, k);
}

/// Compute `e^x - 1` per lane within `<= 1.0 ULP`, preserving accuracy near zero.
pub fn expm1<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let small = x.abs().less_than(sp(0.34));
    let t = if small.any() {
        let (qh, ql) = two_prod(x, x);
        let (a, b) = fast_two_sum(x, qh * T::c(0.5));
        a + (b + (ql * T::c(0.5) + x * qh * T::poly::<{Poly::ExpP}>(x)))
    } else {
        x
    };
    let b = if (!small).any() {
        let (h, l, k) = T::expk(x, sp(0.0));
        let (s, e) = two_sum(scale(h, k), sp(-1.0));
        choose(k.greater_than(Simd::<T, N>::splat(kc.sub_bits) + T::c(1.0)), scale(h + l, k), s + (e + scale(l, k)))
    } else {
        x
    };
    return choose(x.equal(sp(0.0)), x, exp_range(x, kc.exp_max, kc.expm1_min, -1.0, choose(small, t, b)));
}

/// Compute the natural logarithm `ln(x)` per lane within `<= 1.0 ULP`.
pub fn log<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (e, a, b, _) = T::log_parts(x);
    let (eh, el) = two_prod(e, Simd::splat(kc.ln2_hi));
    let (h, l) = two_sum(eh, a);
    return log_special(x, h + (l + (b + e.fma(Simd::splat(kc.ln2_lo), el))));
}

/// Compute the base-2 logarithm `log2(x)` per lane within `<= 1.0 ULP`.
pub fn log2<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (e, a, b, _) = T::log_parts(x);
    let (p, p0) = two_prod(a, Simd::splat(kc.log2e_hi));
    let pl = a.fma(Simd::splat(kc.log2e_lo), b.fma(Simd::splat(kc.log2e_hi), p0));
    let (h, l) = two_sum(e, p);
    return log_special(x, h + (l + pl));
}

/// Compute the base-10 logarithm `log10(x)` per lane within `<= 1.0 ULP`.
pub fn log10<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (e, a, b, _) = T::log_parts(x);
    let (eh, e0) = two_prod(e, Simd::splat(kc.lg2_hi));
    let el = e.fma(Simd::splat(kc.lg2_lo), e0);
    let (p, p0) = two_prod(a, Simd::splat(kc.log10e_hi));
    let pl = a.fma(Simd::splat(kc.log10e_lo), b.fma(Simd::splat(kc.log10e_hi), p0));
    let (h, l) = two_sum(eh, p);
    return log_special(x, h + (l + (pl + el)));
}

/// Compute `ln(1 + x)` per lane within `<= 1.0 ULP`, preserving accuracy near zero.
pub fn log1p<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (uh, ul) = two_sum(sp(1.0), x);
    let (e, a, b, _) = T::log_parts(uh);
    let (eh, el) = two_prod(e, Simd::splat(kc.ln2_hi));
    let (h, l) = two_sum(eh, a);
    let y = h + (l + (b + ul / uh + e.fma(Simd::splat(kc.ln2_lo), el)));
    return choose(x.equal(sp(0.0)), x, log_special(uh, y));
}

/// Compute `x^y` per lane within `<= 1.0 ULP` (C Annex F: `pow(x, +-0) = 1`, `pow(1, y) = 1`).
pub fn pow<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>) Simd<T, N> {
    let (yi, yo) = pow_parity(y);
    return pow_dw(x, y, sp(0.0), yi, yo);
}

/// Raise each lane of `x` to integer power `n` within `<= 1.0 ULP`.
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
    let (h, l, k) = T::expk(zh, zl);
    return pow_finish(x, yh, yint, yodd, zh, scale(h + l, k));
}

/// Compute the real cube root `cbrt(x)` per lane within `<= 1.0 ULP`.
pub fn cbrt<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (c, y0, q) = cbrt_start::<T, {Poly::CbrtP}, N>(x.abs());
    let y = y0 - (y0 * y0 * y0 - c) / (y0 * y0 * T::c(3.0));
    let (y2h, y2l) = two_prod(y, y);
    let res = y2h.fma(y, -c) + y2l * y;
    return cbrt_finish(x, y - res / (y * y * T::c(3.0)), q);
}

/// Compute `sqrt(x^2 + y^2)` per lane without intermediate overflow or underflow (`<= 1.0 ULP`).
///
/// Note: follows C Annex F so any infinite operand produces `+inf`, even if the other is NaN.
pub fn hypot<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>) Simd<T, N> {
    let hi = x.abs().max_num(y.abs());
    let lo = x.abs().min_num(y.abs());
    let (e, far) = hypot_e(hi);
    let r = if far {
        scale(hypot_dw(scale(hi, -e), scale(lo, -e)), e)
    } else {
        hypot_dw(hi, lo)
    };
    return hypot_finish(x, y, r);
}

const fn hypot_dw<T: Lane, const N: usize>(hi: Simd<T, N>, lo: Simd<T, N>) Simd<T, N> {
    let (h2, h2l) = two_prod(hi, hi);
    let (l2, l2l) = two_prod(lo, lo);
    let (sh, sl) = fast_two_sum(h2, l2);
    return (sh + (sl + (h2l + l2l))).sqrt();
}

/// Compute the sine of `x` (in radians) per lane within `<= 1.0 ULP`.
pub fn sin<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (s, _) = sincos(x);
    return s;
}

/// Compute the cosine of `x` (in radians) per lane within `<= 1.0 ULP`.
pub fn cos<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (_, c) = sincos(x);
    return c;
}

/// Compute `(sin(x), cos(x))` simultaneously per lane within `<= 1.0 ULP`.
pub fn sincos<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let (q, rh, rl) = rem_pio2(x);
    let odd = q.equal(sp(1.0)) | q.equal(sp(3.0));
    let s0 = sin_core(rh, rl);
    let c0 = cos_core(rh, rl);
    let s1 = choose(odd, c0, s0);
    let c1 = choose(odd, s0, c0);
    let s = choose(q.greater_equal(sp(2.0)), -s1, s1);
    let c = choose(q.equal(sp(1.0)) | q.equal(sp(2.0)), -c1, c1);
    return (choose(x.equal(sp(0.0)), x, s), c);
}

/// Compute the tangent of `x` (in radians) per lane within `<= 1.0 ULP`.
pub fn tan<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let (q, rh, rl) = rem_pio2(x);
    let uh = rh * T::c(0.5);
    let ul = rl * T::c(0.5);
    let z = uh * uh;
    let (th, tl) = fast_two_sum(uh, (z * uh).fma(T::poly::<{Poly::TanP}>(z), ul.fma(z, ul)));
    let (t2h, t20) = two_prod(th, th);
    let t2l = (th + th).fma(tl, t20);
    let (dh, d0) = fast_two_sum(sp(1.0), -t2h);
    let dl = d0 - t2l;
    let odd = q.equal(sp(1.0)) | q.equal(sp(3.0));
    let (vh, vl) = dw_div(
        choose(odd, -dh, th + th),
        choose(odd, -dl, tl + tl),
        choose(odd, th + th, dh),
        choose(odd, tl + tl, dl),
    );
    return choose(x.abs().less_than(Simd::splat(T::kc().tiny)), x, vh + vl);
}

/// Compute the arcsine in `[-pi/2, pi/2]` per lane within `<= 1.0 ULP`.
pub fn asin<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let small = a.less_equal(sp(0.5));
    let z = choose(small, a * a, (sp::<T, N>(1.0) - a) * T::c(0.5));
    let (sh, sl) = dw_sqrt(z, sp(0.0));
    let s = choose(small, a, sh);
    let t = s * z * T::poly::<{Poly::AsinP}>(z);
    let (h, l) = fast_two_sum(Simd::splat(kc.pio2_hi), -(sh + sh));
    let big = h + (l + (kc.pio2_lo - (sl + sl) - (t + t)));
    let r = choose(small, a + t, big);
    return choose(x.equal(sp(0.0)), x, choose(a.greater_than(sp(1.0)) | x.is_nan(), nan(), r.copysign(x)));
}

/// Compute the arccosine in `[0, pi]` per lane within `<= 1.0 ULP`.
pub fn acos<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let small = a.less_equal(sp(0.5));
    let z = choose(small, a * a, (sp::<T, N>(1.0) - a) * T::c(0.5));
    let (sh, sl) = dw_sqrt(z, sp(0.0));
    let s = choose(small, x, sh);
    let t = s * z * T::poly::<{Poly::AsinP}>(z);
    let (h1, l1) = two_sum(Simd::splat(kc.pio2_hi), -x);
    let rs = h1 + (l1 + (kc.pio2_lo - t));
    let (h2, l2) = fast_two_sum(sh + sh, t + t);
    let rp = h2 + (l2 + (sl + sl));
    let (h3, l3) = fast_two_sum(Simd::<T, N>::splat(kc.pi_hi), -(sh + sh));
    let rn = h3 + (l3 + (kc.pi_lo - (sl + sl) - (t + t)));
    let r = choose(small, rs, choose(x.greater_than(sp(0.0)), rp, rn));
    return choose(a.greater_than(sp(1.0)) | x.is_nan(), nan(), r);
}

/// Compute the arctangent in `[-pi/2, pi/2]` per lane within `<= 1.0 ULP`.
pub fn atan<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    let ai = a.equal(inf());
    let (h, l) = atan_dw(choose(ai, sp(1.0), a), choose(ai, sp(0.0), sp(1.0)));
    return choose(x.is_nan(), x, choose(x.equal(sp(0.0)), x, (h + l).copysign(x)));
}

fn atan_dw<T: Lane, const N: usize>(n: Simd<T, N>, d: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let far = n.greater_than(d * kc.tan_3pio8);
    let mid = !far & n.greater_than(d * kc.tan_pio8);
    let (nh, nl) = two_sum(n, -d);
    let (dh, dl) = two_sum(n, d);
    let (qh, ql) = dw_div(
        choose(far, -d, choose(mid, nh, n)),
        choose(mid, nl, sp(0.0)),
        choose(far, n, choose(mid, dh, d)),
        choose(mid, dl, sp(0.0)),
    );
    let z = qh * qh;
    let t = (z * qh).fma(T::poly::<{Poly::AtanP}>(z), ql);
    let m: Simd<T, N> = choose(far, sp(1.0), choose(mid, sp(0.5), sp(0.0)));
    let (h, l) = two_sum(m * kc.pio2_hi, qh);
    return (h, l + (m * kc.pio2_lo + t));
}

/// Compute the four-quadrant angle of `(x, y)` in `[-pi, pi]` per lane within `<= 1.0 ULP`.
pub fn atan2<T: Lane, const N: usize>(y: Simd<T, N>, x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (n, d, swap) = atan2_nd(y, x);
    let sn = choose(swap, d, n);
    let sd = choose(swap, n, d);
    let far = sd.greater_than(Simd::splat(kc.hyp_hi)) | sd.less_than(Simd::splat(kc.hyp_lo));
    let mut ns = sn;
    let mut ds = sd;
    if unlikely(far.any()) {
        let (_, e0) = frexp_any(choose(sd.equal(sp(0.0)), sp(1.0), sd));
        let e = choose(far, e0, sp(0.0));
        ns = scale(sn, -e);
        ds = scale(sd, -e);
    }
    let (ah, al) = atan_dw(ns, ds);
    let small = ns.less_than(ds * kc.tiny);
    let mut h0 = ah;
    let mut l0 = al;
    if unlikely(small.any()) {
        h0 = choose(small, sn / sd, ah);
        l0 = choose(small, sp(0.0), al);
    }
    let zero = n.equal(sp(0.0));
    let rh0 = choose(zero, sp(0.0), h0);
    let rl0 = choose(zero, sp(0.0), l0);
    let (h1, l1) = fast_two_sum(Simd::splat(kc.pio2_hi), -rh0);
    let rh1 = choose(swap, h1, rh0);
    let rl1 = choose(swap, l1 + (kc.pio2_lo - rl0), rl0);
    let (h2, l2) = fast_two_sum(Simd::<T, N>::splat(kc.pi_hi), -rh1);
    let neg = sp::<T, N>(1.0).copysign(x).less_than(sp(0.0));
    let r = choose(neg, h2 + (l2 + (kc.pi_lo - rl1)), rh1 + rl1);
    return choose(x.is_nan() | y.is_nan(), x + y, r.copysign(y));
}

/// Compute the hyperbolic sine `sinh(x)` per lane within `<= 1.0 ULP`.
pub fn sinh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let small = a.less_equal(sp(0.5));
    let s = if small.any() {
        let z = a * a;
        (a * z).fma(T::poly::<{Poly::SinhP}>(z), a)
    } else {
        a
    };
    let b = if (!small).any() {
        hyp_sum(a, T::c(-1.0))
    } else {
        a
    };
    let r = choose(small, s, b);
    return choose(
        a.less_than(Simd::splat(kc.tiny)) | x.is_nan(),
        x,
        choose(a.greater_than(Simd::splat(kc.cosh_max)), inf(), r).copysign(x),
    );
}

/// Compute the hyperbolic cosine `cosh(x)` per lane within `<= 1.0 ULP`.
pub fn cosh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    return choose(x.is_nan(), x, choose(a.greater_than(Simd::splat(kc.cosh_max)), inf(), hyp_sum(a, T::c(1.0))));
}

fn hyp_sum<T: Lane, const N: usize>(a: Simd<T, N>, sg: T) Simd<T, N> {
    let kc = T::kc();
    let big = a.greater_than(Simd::splat(kc.hyp_big));
    let (h, l, k) = T::expk(a, sp(0.0));
    let p = T::pow2i(choose(big, sp(0.0), k));
    let (eh, el) = fast_two_sum(h * p, l * p);
    let q = sp::<T, N>(1.0) / eh;
    let (s, e) = two_sum(eh, (-q * el).fma(q, q) * sg);
    return choose(big, scale(h + l, k - T::c(1.0)), (s + (e + el)) * T::c(0.5));
}

/// Compute the hyperbolic tangent `tanh(x)` per lane within `<= 1.0 ULP`.
pub fn tanh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let small = a.less_equal(sp(0.55));
    let s = if small.any() {
        let z = a * a;
        (a * z).fma(T::poly::<{Poly::TanhP}>(z), a)
    } else {
        a
    };
    let b = if (!small).any() {
        let (h, l, k) = T::expk(choose(a.greater_than(Simd::splat(kc.tanh_one)), sp(0.0), a + a), sp(0.0));
        let p = T::pow2i(k);
        let (dh0, d0) = two_sum(h * p, sp(1.0));
        let (dh, dl) = fast_two_sum(dh0, d0 + l * p);
        let (qh, ql) = dw_div(sp(2.0), sp(0.0), dh, dl);
        let (oh, ol) = fast_two_sum(sp(1.0), -qh);
        oh + (ol - ql)
    } else {
        a
    };
    let r = choose(small, s, choose(a.greater_than(Simd::splat(kc.tanh_one)), sp(1.0), b));
    return choose(a.less_than(Simd::splat(kc.tiny)) | x.is_nan(), x, r.copysign(x));
}

/// Compute the inverse hyperbolic sine `asinh(x)` per lane within `<= 1.0 ULP`.
pub fn asinh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let big = a.greater_than(Simd::splat(kc.big));
    let ab = choose(big, sp(1.0), a);
    let (sh, s0) = two_prod(ab, ab);
    let (vh, v0) = two_sum(sh, sp(1.0));
    let (rh, rl) = dw_sqrt(vh, v0 + s0);
    let (wh, w0) = two_sum(ab, rh);
    let r = log_big(big, a, wh, w0 + rl);
    return choose(a.less_than(Simd::splat(kc.tiny)) | x.is_nan() | a.equal(inf()), x, r.copysign(x));
}

/// Compute the inverse hyperbolic cosine `acosh(x)` per lane within `<= 1.0 ULP` (NaN for `x < 1`).
pub fn acosh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let big = x.greater_than(Simd::splat(kc.big));
    let xb = choose(big, sp(1.0), x);
    let (sh, s0) = two_prod(xb, xb);
    let (vh, v0) = two_sum(sh, sp(-1.0));
    let (rh, rl) = dw_sqrt(vh, v0 + s0);
    let (wh, w0) = two_sum(xb, rh);
    let out = choose(x.equal(inf()), x, log_big(big, x, wh, w0 + rl));
    return choose(x.greater_equal(sp(1.0)), out, nan());
}

fn log_big<T: Lane, const N: usize>(big: Mask<N>, a: Simd<T, N>, h: Simd<T, N>, l: Simd<T, N>) Simd<T, N> {
    return log_hl(choose(big, a, h), choose(big, sp(0.0), l), choose(big, sp(1.0), sp(0.0)));
}

/// Compute the inverse hyperbolic tangent `atanh(x)` per lane within `<= 1.0 ULP`.
pub fn atanh<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let (nh, nl) = two_sum(sp(1.0), a);
    let (dh, dl) = two_sum(sp(1.0), -a);
    let (qh, ql) = dw_div(nh, nl, dh, dl);
    let r = log_hl(qh, ql, sp(0.0)) * T::c(0.5);
    let out = choose(a.equal(sp(1.0)), inf(), choose(a.greater_than(sp(1.0)), nan(), r));
    return choose(a.less_than(Simd::splat(kc.tiny)) | x.is_nan(), x, out.copysign(x));
}

/// Compute the error function `erf(x)` per lane within `<= 1.0 ULP`.
pub fn erf<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    let lo = a.less_than(sp(0.5)) | x.is_nan();
    let s = if lo.any() {
        let (sh, sl) = erf_small(x);
        sh + sl
    } else {
        x
    };
    let b = if (!lo).any() {
        let (h, l, k) = erfc_dw(a);
        let (oh, ol) = fast_two_sum(sp(1.0), -scale(h, k));
        oh + (ol - scale(l, k))
    } else {
        x
    };
    return choose(lo, s, b).copysign(x);
}

/// Compute the complementary error function `1 - erf(x)` per lane within `<= 1.0 ULP`.
pub fn erfc<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    let lo = a.less_than(sp(0.5));
    let s = if lo.any() {
        let (sh, sl) = erf_small(x);
        let (oh, ol) = fast_two_sum(sp(1.0), -sh);
        oh + (ol - sl)
    } else {
        x
    };
    let b = if (!lo).any() {
        let (h, l, k) = erfc_dw(a);
        let (nh, nl) = fast_two_sum(sp(2.0), -scale(h, k));
        choose(x.less_than(sp(0.0)), nh + (nl - scale(l, k)), scale(h + l, k))
    } else {
        x
    };
    return choose(lo, s, choose(x.is_nan(), x, b));
}

extend<T: Lane, const N: usize> Simd<T, N> {
    /// Compute `e^self` per lane via [`exp`].
    pub fn exp(self: Self) Self {
        return exp(self);
    }

    /// Compute `2^self` per lane via [`exp2`].
    pub fn exp2(self: Self) Self {
        return exp2(self);
    }

    /// Compute `10^self` per lane via [`exp10`].
    pub fn exp10(self: Self) Self {
        return exp10(self);
    }

    /// Compute `e^self - 1` per lane via [`expm1`].
    pub fn expm1(self: Self) Self {
        return expm1(self);
    }

    /// Compute `ln(self)` per lane via [`log`].
    pub fn log(self: Self) Self {
        return log(self);
    }

    /// Compute `log2(self)` per lane via [`log2`].
    pub fn log2(self: Self) Self {
        return log2(self);
    }

    /// Compute `log10(self)` per lane via [`log10`].
    pub fn log10(self: Self) Self {
        return log10(self);
    }

    /// Compute `ln(1 + self)` per lane via [`log1p`].
    pub fn log1p(self: Self) Self {
        return log1p(self);
    }

    /// Compute `self^y` per lane via [`pow`].
    pub fn pow(self: Self, y: Self) Self {
        return pow(self, y);
    }

    /// Raise each lane to integer power `n` via [`powi`].
    pub fn powi(self: Self, n: Simd<i32, N>) Self {
        return powi(self, n);
    }

    /// Compute the cube root per lane via [`cbrt`].
    pub fn cbrt(self: Self) Self {
        return cbrt(self);
    }

    /// Compute `sqrt(self^2 + y^2)` per lane via [`hypot`].
    pub fn hypot(self: Self, y: Self) Self {
        return hypot(self, y);
    }

    /// Compute `sin(self)` per lane via [`sin`].
    pub fn sin(self: Self) Self {
        return sin(self);
    }

    /// Compute `cos(self)` per lane via [`cos`].
    pub fn cos(self: Self) Self {
        return cos(self);
    }

    /// Compute `tan(self)` per lane via [`tan`].
    pub fn tan(self: Self) Self {
        return tan(self);
    }

    /// Compute `(sin(self), cos(self))` per lane via [`sincos`].
    pub fn sincos(self: Self) (Self, Self) {
        let (s, c) = sincos(self);
        return (s, c);
    }

    /// Compute `asin(self)` per lane via [`asin`].
    pub fn asin(self: Self) Self {
        return asin(self);
    }

    /// Compute `acos(self)` per lane via [`acos`].
    pub fn acos(self: Self) Self {
        return acos(self);
    }

    /// Compute `atan(self)` per lane via [`atan`].
    pub fn atan(self: Self) Self {
        return atan(self);
    }

    /// Compute `atan2(self, x)` per lane via [`atan2`].
    pub fn atan2(self: Self, x: Self) Self {
        return atan2(self, x);
    }

    /// Compute `sinh(self)` per lane via [`sinh`].
    pub fn sinh(self: Self) Self {
        return sinh(self);
    }

    /// Compute `cosh(self)` per lane via [`cosh`].
    pub fn cosh(self: Self) Self {
        return cosh(self);
    }

    /// Compute `tanh(self)` per lane via [`tanh`].
    pub fn tanh(self: Self) Self {
        return tanh(self);
    }

    /// Compute `asinh(self)` per lane via [`asinh`].
    pub fn asinh(self: Self) Self {
        return asinh(self);
    }

    /// Compute `acosh(self)` per lane via [`acosh`].
    pub fn acosh(self: Self) Self {
        return acosh(self);
    }

    /// Compute `atanh(self)` per lane via [`atanh`].
    pub fn atanh(self: Self) Self {
        return atanh(self);
    }

    /// Compute `erf(self)` per lane via [`erf`].
    pub fn erf(self: Self) Self {
        return erf(self);
    }

    /// Compute `erfc(self)` per lane via [`erfc`].
    pub fn erfc(self: Self) Self {
        return erfc(self);
    }
}
