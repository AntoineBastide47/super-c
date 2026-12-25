// Shared kernels and [`Lane`] abstraction for `std::simd::math`, `balanced`, and `fast`.
// Provides double-word arithmetic, exponent scaling, exponential/logarithm building blocks,
// and Payne-Hanek `pi/2` reduction. Every block uses fixed portable operations (one rounding
// per `fma`) so outputs match bit-for-bit across all targets and CTFE (NaN payloads aside).
import std::simd::math::coeffs_f32 as c32;
import std::simd::math::coeffs_f64 as c64;

/// Per-lane-type range thresholds, double-word constants, and reduction multipliers.
pub struct Konsts<T> {
    pub emin: T, /// minimum normal unbiased exponent
    pub emax: T, /// maximum finite unbiased exponent
    pub min_normal: T, /// smallest positive normal value
    pub sub_scale: T, /// power-of-two multiplier lifting subnormals to normal range
    pub sub_bits: T, /// exponent shift matching `sub_scale`
    pub ln2_hi: T, /// high part of `ln(2)`
    pub ln2_lo: T, /// low part of `ln(2)`
    pub exp_max: T, /// overflow threshold for `exp`
    pub exp_min: T, /// underflow threshold for `exp`
    pub exp2_max: T, /// overflow threshold for `exp2`
    pub exp2_min: T, /// underflow threshold for `exp2`
    pub log2_10: T, /// `log2(10)` multiplier for `exp10` reduction
    pub lg2_hi: T, /// high part of `log10(2)`
    pub lg2_lo: T, /// low part of `log10(2)`
    pub ln10_hi: T, /// high part of `ln(10)`
    pub ln10_lo: T, /// low part of `ln(10)`
    pub exp10_max: T, /// overflow threshold for `exp10`
    pub exp10_min: T, /// underflow threshold for `exp10`
    pub expm1_min: T, /// threshold below which `expm1` rounds to `-1.0`
    pub sqrt2: T, /// `sqrt(2)` cutoff for logarithm mantissa centering
    pub log2e_hi: T, /// high part of `log2(e)`
    pub log2e_lo: T, /// low part of `log2(e)`
    pub log10e_hi: T, /// high part of `log10(e)`
    pub log10e_lo: T, /// low part of `log10(e)`
    pub two_thirds_hi: T, /// high part of `2/3`
    pub two_thirds_lo: T, /// low part of `2/3`
    pub two_fifths_hi: T, /// high part of `2/5`
    pub two_fifths_lo: T, /// low part of `2/5`
    pub two_over_pi: T, /// `2/pi` multiplier for quadrant reduction
    pub pio2_1: T, /// first Cody-Waite chunk of `pi/2`
    pub pio2_2: T, /// second Cody-Waite chunk of `pi/2`
    pub pio2_3: T, /// third Cody-Waite chunk of `pi/2`
    pub pio2_4: T, /// fourth Cody-Waite chunk of `pi/2`
    pub pio2_2f: T, /// high-precision second `pi/2` chunk for `rem_pio2_cw`
    pub pio2_3f: T, /// high-precision third `pi/2` chunk for `rem_pio2_cw`
    pub cw_max: T, /// magnitude cutoff switching from Cody-Waite to Payne-Hanek
    pub pio2_hi: T, /// high part of `pi/2`
    pub pio2_lo: T, /// low part of `pi/2`
    pub pi_hi: T, /// high part of `pi`
    pub pi_lo: T, /// low part of `pi`
    pub tan_pio8: T, /// `tan(pi/8)` cutoff for `atan` range split
    pub tan_3pio8: T, /// `tan(3*pi/8)` cutoff for `atan` range split
    pub tiny: T, /// magnitude below which odd functions return `x` directly
    pub big: T, /// magnitude above which inverse hyperbolic functions use `ln(2x)`
    pub hyp_big: T, /// magnitude above which `e^-|x|` is negligible in `sinh`/`cosh`
    pub cosh_max: T, /// overflow threshold for `sinh`/`cosh`
    pub tanh_one: T, /// magnitude above which `tanh` saturates to `+-1.0`
    pub two_sqrtpi_hi: T, /// high part of `2/sqrt(pi)`
    pub two_sqrtpi_lo: T, /// low part of `2/sqrt(pi)`
    pub erfc_max: T, /// clamp bound for `erfc` piecewise table lookup
    pub hyp_lo: T, /// low scaling threshold for `hypot` and `atan2`
    pub hyp_hi: T, /// high scaling threshold for `hypot` and `atan2`
    pub exp_norm: T, /// normal-range floor for fast `exp`
    pub exp10_norm: T, /// normal-range floor for fast `exp10`
    pub inv_ln2n: T, /// `128 / ln(2)` multiplier for table-driven `f64` `exp`
    pub ln2n_hi: T, /// high part of `ln(2) / 128`
    pub ln2n_lo: T, /// low part of `ln(2) / 128`
    pub inv_lg2n: T, /// `128 / log10(2)` multiplier for table-driven `f64` `exp10`
    pub lg2n_hi: T, /// high part of `log10(2) / 128`
    pub lg2n_lo: T, /// low part of `log10(2) / 128`
}

/// Identifies a minimax polynomial coefficient table evaluated via [`Lane::poly`].
pub enum Poly {
    ExpP, /// precise `exp`/`expm1` polynomial
    LogP, /// precise `log` polynomial
    LogkP, /// extended-precision `log` polynomial for `pow`
    SinP, /// precise/balanced `sin` polynomial
    CosP, /// precise/balanced `cos` polynomial
    TanP, /// precise `tan` polynomial
    AsinP, /// precise/balanced `asin`/`acos` polynomial
    AtanP, /// precise/balanced `atan`/`atan2` polynomial
    ErfP, /// `erf` polynomial on `|x| < 0.5`
    ExpT, /// table-reduced `f64` `exp` polynomial
    LogT, /// table-reduced `f64` `log` polynomial
    LogTP, /// extended table-reduced `f64` `log` polynomial for `pow`
    SinhP, /// precise `sinh` polynomial on `|x| <= 0.5`
    TanhP, /// precise `tanh` polynomial on `|x| <= 0.55`
    ExpF, /// fast `exp` polynomial
    ExpB, /// balanced `exp` polynomial
    LogF, /// fast `log` polynomial
    SinF, /// fast `sin`/`cos` polynomial
    TanF, /// fast `tan` polynomial
    AsinF, /// fast `asin`/`acos` polynomial
    AtanF, /// fast `atan`/`atan2` polynomial
    CbrtP, /// precise/fast `cbrt` initial seed polynomial
    CbrtB, /// balanced `cbrt` initial seed polynomial
}

/// Per-lane-type constants, polynomials, and bit-level primitives backing SIMD math kernels.
pub interface Lane: SimdFloat {
    /// Convert a compile-time `f64` literal into this lane type.
    fn c(v: f64) Self;
    /// Return the static [`Konsts`] table for this lane type.
    fn kc() &'static Konsts<Self>;
    /// Evaluate minimax polynomial `P` at `z`.
    fn poly<const P: Poly, const N: usize>(z: Simd<Self, N>) Simd<Self, N>;
    /// Compute `2^k` for integer-valued `k` within `[emin, emax]`.
    fn pow2i<const N: usize>(k: Simd<Self, N>) Simd<Self, N>;
    /// Split normal positive `x` into `(mantissa in [1, 2), exponent)`.
    fn frexp<const N: usize>(x: Simd<Self, N>) (Simd<Self, N>, Simd<Self, N>);
    /// Reduce large finite `x` modulo `pi/2` into `(quadrant, r_hi, r_lo)`.
    fn rem_pio2_big<const N: usize>(x: Simd<Self, N>) (Simd<Self, N>, Simd<Self, N>, Simd<Self, N>);
    /// Convert signed 32-bit integers into exact double-word `(hi, lo)` values.
    fn of_i32<const N: usize>(n: Simd<i32, N>) (Simd<Self, N>, Simd<Self, N>);
    /// Add integer-valued exponent delta `k` directly into the exponent bits of `y`.
    fn add_exp<const N: usize>(y: Simd<Self, N>, k: Simd<Self, N>) Simd<Self, N>;
    /// Evaluate scaled `erfc(a) * e^(a^2)` as a double word from piecewise table index `i`.
    fn erfc_g<const N: usize>(a: Simd<Self, N>, i: Simd<Self, N>) (Simd<Self, N>, Simd<Self, N>);
    /// Compute `e^(xh + xl)` as `(hi, lo, k)` where the result is `(hi + lo) * 2^k`.
    fn expk<const N: usize>(xh: Simd<Self, N>, xl: Simd<Self, N>) (Simd<Self, N>, Simd<Self, N>, Simd<Self, N>);
    /// Decompose `ln(x)` into `(e, hi, lo, inv_m)` for precise logarithm evaluation.
    fn log_parts<const N: usize>(x: Simd<Self, N>) (Simd<Self, N>, Simd<Self, N>, Simd<Self, N>, Simd<Self, N>);
    /// Compute extended-precision double-word `ln(x)` for `pow`.
    fn logk<const N: usize>(x: Simd<Self, N>) (Simd<Self, N>, Simd<Self, N>);
    /// Decompose `ln(x)` into `(e, v, inv_m)` for balanced logarithm evaluation.
    fn log_b<const N: usize>(x: Simd<Self, N>) (Simd<Self, N>, Simd<Self, N>, Simd<Self, N>);
    /// Convert non-negative integer-valued lanes `k` into `u32` table indices.
    fn index<const N: usize>(k: Simd<Self, N>) Simd<u32, N>;
    /// Return a vector of `+inf` lanes.
    fn inf<const N: usize>() Simd<Self, N>;
    /// Return a vector of quiet `NaN` lanes.
    fn nan<const N: usize>() Simd<Self, N>;
}

/// Broadcast `v` converted to lane type `T` across `N` lanes.
pub fn sp<T: Lane, const N: usize>(v: f64) Simd<T, N> {
    return Simd::splat(T::c(v));
}

/// Return a vector of `+inf` lanes for type `T`.
pub fn inf<T: Lane, const N: usize>() Simd<T, N> {
    return T::inf::<N>();
}

/// Clamp each lane below at `lo` (NaN maps to `lo`).
pub const fn at_least<T: Lane, const N: usize>(v: Simd<T, N>, lo: Simd<T, N>) Simd<T, N> {
    return choose(v.greater_than(lo), v, lo);
}

/// Clamp each lane above at `hi` (NaN maps to `hi`).
pub const fn at_most<T: Lane, const N: usize>(v: Simd<T, N>, hi: Simd<T, N>) Simd<T, N> {
    return choose(v.less_than(hi), v, hi);
}

/// Evaluate polynomial `c[0] + c[1]*z + ... + c[K-1]*z^(K-1)` via Estrin/Horner pairing.
pub const fn horner<T: SimdFloat, const N: usize, const K: usize>(z: Simd<T, N>, c: &[T; K]) Simd<T, N> {
    let mut v: [Simd<T, N>; K] = [Simd::<T, N>::splat(c[0]); K];
    for i in 1..K {
        v[i] = Simd::splat(c[i]);
    }
    return eval_pairs(z, &mut v, K);
}

/// Evaluate degree `n - 1` polynomial stored in `v[0..n]` by pairwise Estrin reduction then Horner in `z^2`.
pub const fn eval_pairs<T: SimdFloat, const N: usize, const K: usize>(z: Simd<T, N>, v: &mut [Simd<T, N>; K], n: usize) Simd<
    T,
    N
> {
    for j in 0..n / 2 {
        v[j] = v[2 * j + 1].fma(z, v[2 * j]);
    }
    if n % 2 == 1 {
        v[n / 2] = v[n - 1];
    }
    let m = (n + 1) / 2;
    let z2 = z * z;
    let mut r = v[m - 1];
    for j in 1..m {
        r = r.fma(z2, v[m - 1 - j]);
    }
    return r;
}

/// Evaluate piecewise double-word polynomial row `i` (stride `S`) of table `t` at `a`.
pub fn table_poly<T: Lane, const N: usize, const S: usize>(a: Simd<T, N>, i: Simd<T, N>, t: []T) (
    Simd<T, N>,
    Simd<T, N>
) {
    let b = T::index(i * T::c(S as f64)).to_array();
    let u = a - col::<T, N>(t, &b, 0);
    let n = S - 3;
    let u2 = u * u;
    let mut r = if n % 2 == 1 {
        col::<T, N>(t, &b, 2 + n)
    } else {
        col::<T, N>(t, &b, 2 + n).fma(u, col::<T, N>(t, &b, 1 + n))
    };
    for jj in 1..(n + 1) / 2 {
        let j = (n + 1) / 2 - 1 - jj;
        r = r.fma(u2, col::<T, N>(t, &b, 4 + 2 * j).fma(u, col::<T, N>(t, &b, 3 + 2 * j)));
    }
    let (h, l) = fast_two_sum(col::<T, N>(t, &b, 1), u.fma(r, col::<T, N>(t, &b, 2)));
    return (h, l);
}

fn col<T: Lane, const N: usize>(t: []T, b: &[u32; N], k: usize) Simd<T, N> {
    let mut v: [T; N] = [T::c(0.0); N];
    for j in 0..N {
        v[j] = t[b[j] as usize + k];
    }
    return Simd::from_array(v);
}

/// Compute error-free sum `(s, e)` with `s + e == a + b` (Knuth TwoSum).
pub const fn two_sum<T: Lane, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let s = a + b;
    let bb = s - a;
    return (s, a - (s - bb) + (b - bb));
}

/// Compute error-free sum `(s, e)` assuming `|a| >= |b|` (Dekker FastTwoSum).
pub const fn fast_two_sum<T: Lane, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let s = a + b;
    return (s, b - (s - a));
}

/// Compute error-free product `(p, e)` with `p + e == a * b` via one FMA.
pub const fn two_prod<T: Lane, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let p = a * b;
    return (p, a.fma(b, -p));
}

/// Divide double-word `(h, l)` by `(dh, dl)` returning a normalized double-word quotient.
pub fn dw_div<T: Lane, const N: usize>(h: Simd<T, N>, l: Simd<T, N>, dh: Simd<T, N>, dl: Simd<T, N>) (
    Simd<T, N>,
    Simd<T, N>
) {
    let r = sp::<T, N>(1.0) / dh;
    let q = h * r;
    let (zh, zl) = fast_two_sum(q, (-q).fma(dl, (-q).fma(dh, h) + l) * r);
    return (zh, zl);
}

/// Compute double-word square root of non-negative double-word `(h, l)`.
pub fn dw_sqrt<T: Lane, const N: usize>(h: Simd<T, N>, l: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let s = h.sqrt();
    return (s, choose(h.equal(sp(0.0)), h, ((-s).fma(s, h) + l) / (s + s)));
}

/// Return a vector of quiet `NaN` lanes for type `T`.
pub fn nan<T: Lane, const N: usize>() Simd<T, N> {
    return T::nan::<N>();
}

/// Split any positive finite `x` (including subnormals) into `(mantissa in [1, 2), exponent)`.
pub fn frexp_any<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let sub = x.less_than(Simd::splat(kc.min_normal));
    let (m, e) = T::frexp(choose(sub, x * kc.sub_scale, x));
    return (m, e - choose(sub, Simd::splat(kc.sub_bits), sp::<T, N>(0.0)));
}

/// Scale `y` by `2^k`, splitting `k` in two steps when outside `[emin, emax]`.
pub fn scale<T: Lane, const N: usize>(y: Simd<T, N>, k: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let far = (k - T::c(0.5)).abs().greater_than(Simd::<T, N>::splat(kc.emax) - T::c(0.5));
    if unlikely(far.any()) {
        let kk = at_most(
            at_least(k, Simd::<T, N>::splat(kc.emin) * T::c(2.0)),
            Simd::<T, N>::splat(kc.emax) * T::c(2.0),
        );
        let h = choose(far, (kk * T::c(0.5)).floor(), sp(0.0));
        return y * T::pow2i(h) * T::pow2i(kk - h);
    }
    return y * T::pow2i(k);
}

/// Clamp exponential outputs to `+inf` above `hi` and `under` below `lo`.
pub fn exp_range<T: Lane, const N: usize>(x: Simd<T, N>, hi: T, lo: T, under: f64, y: Simd<T, N>) Simd<T, N> {
    return choose(x.greater_than(Simd::splat(hi)), inf(), choose(x.less_than(Simd::splat(lo)), sp(under), y));
}

/// Finalize `y * 2^k` for exponential kernels, handling subnormal and overflow lanes on the slow path.
pub fn exp_fin<T: Lane, const N: usize>(x: Simd<T, N>, hi: T, lo: T, under: f64, y: Simd<T, N>, k: Simd<T, N>) Simd<
    T,
    N
> {
    let kc = T::kc();
    let r = y * T::pow2i(k);
    let out = k.greater_than(Simd::splat(kc.emax)) | k.less_than(Simd::splat(kc.emin));
    if unlikely(out.any()) {
        return choose(out, exp_range(x, hi, lo, under, scale(y, k)), r);
    }
    return r;
}

/// Evaluate `e^(r + rl)` as a double word `(hi, lo)` on the reduced exponential interval.
pub fn exp_core<T: Lane, const N: usize>(r: Simd<T, N>, rl: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let (r2h, r2l) = two_prod(r, r);
    let (h, l) = fast_two_sum(sp::<T, N>(1.0), r);
    let (h2, l2) = fast_two_sum(h, r2h * T::c(0.5));
    let lo = l2 + (l + (r2h * r).fma(T::poly::<{Poly::ExpP}>(r), r2l * T::c(0.5)));
    return (h2, rl.fma(h2 + lo, lo));
}

/// Evaluate `e^(r + rl)` rounded to a single lane value on the reduced exponential interval.
pub fn exp_rw<T: Lane, const N: usize>(r: Simd<T, N>, rl: Simd<T, N>) Simd<T, N> {
    let w = r * r * r.fma(T::poly::<{Poly::ExpP}>(r), sp(0.5));
    let (h, lo) = fast_two_sum(sp::<T, N>(1.0), r);
    return h + (lo + rl.fma(h + w, w));
}

/// Polynomial fallback for [`Lane::expk`]: reduce `xh + xl` mod `ln(2)` and return `(hi, lo, k)`.
pub fn expk_p<T: Lane, const N: usize>(xh: Simd<T, N>, xl: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let k = (xh * kc.log2e_hi).round_even();
    let r1 = (-k).fma(Simd::splat(kc.ln2_hi), xh);
    let t = k * kc.ln2_lo;
    let (r, e) = two_sum(r1, -t);
    let (h, l) = exp_core(r, e + xl - k.fma(Simd::splat(kc.ln2_lo), -t));
    return (h, l, k);
}

/// Apply IEEE special-value rules for logarithm results (`+inf`, `0 -> -inf`, `< 0 -> NaN`).
pub fn log_special<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>) Simd<T, N> {
    let r = choose(x.equal(inf()), x, choose(x.equal(sp(0.0)), -inf::<T, N>(), y));
    return choose(x.greater_equal(sp(0.0)), r, nan());
}

/// Split positive `x` (including subnormals) into `(f in [sqrt(2)/2 - 1, sqrt(2) - 1], e)`.
pub fn log_split<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let (m0, e0) = frexp_any(x);
    let (f, e) = log_split_m(m0, e0);
    return (f, e);
}

/// Re-center mantissa `m0 in [1, 2)` around `1` by adjusting exponent `e0` above `sqrt(2)`.
pub fn log_split_m<T: Lane, const N: usize>(m0: Simd<T, N>, e0: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let big = m0.greater_than(Simd::splat(T::kc().sqrt2));
    return (choose(big, m0 * T::c(0.5), m0) - T::c(1.0), choose(big, e0 + T::c(1.0), e0));
}

/// Polynomial fallback for [`Lane::log_parts`] returning `(e, hi, lo, inv_m)`.
pub fn log_parts_p<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Simd<T, N>, Simd<T, N>) {
    let (f, e) = log_split(x);
    let s = f / (sp::<T, N>(2.0) + f);
    let z = s * s;
    let (qh, ql) = two_prod(f * T::c(0.5), f);
    let t = s * (qh + z * T::poly::<{Poly::LogP}>(z));
    let (a, b) = two_sum(f, -qh);
    return (e, a, b - ql + t, (-(s + s) * (sp::<T, N>(1.0) - s)).fma(s.fma(s, sp(1.0)), sp(1.0)));
}

/// Evaluate `(ln(1 + f), 1 / (1 + f))` on the centered mantissa range.
pub fn log1p_f<T: Lane, const N: usize>(f: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let s = f / (sp::<T, N>(2.0) + f);
    let z = s * s;
    let hf = f * f * T::c(0.5);
    return (
        f - (hf - s * z.fma(T::poly::<{Poly::LogP}>(z), hf)),
        (-(s + s) * (sp::<T, N>(1.0) - s)).fma(s.fma(s, sp(1.0)), sp(1.0))
    );
}

/// Compute `ln((h + l) * 2^de)` accurately from double-word `(h, l)` and exponent offset `de`.
pub fn log_hl<T: Lane, const N: usize>(h: Simd<T, N>, l: Simd<T, N>, de: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let (e0, a, b, im) = T::log_parts(h);
    let c = l * T::pow2i(at_most(at_least(-e0, Simd::splat(kc.emin)), Simd::splat(kc.emax))) * im;
    let e = e0 + de;
    let (eh, el) = two_prod(e, Simd::splat(kc.ln2_hi));
    let (hh, hl) = two_sum(eh, a);
    return hh + (hl + (b + c + e.fma(Simd::splat(kc.ln2_lo), el)));
}

/// Polynomial fallback for [`Lane::logk`]: compute double-word `ln(x)` for `pow`.
pub fn logk_p<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let (f, e) = log_split(x);
    let (dh, d0) = two_sum(sp::<T, N>(2.0), f);
    let (sh, sl) = dw_div(f, sp(0.0), dh, d0);
    let (zh, z0) = two_prod(sh, sh);
    let zl = (sh + sh).fma(sl, z0);
    let (ch, c0) = two_prod(sh, zh);
    let cl = sh.fma(zl, sl.fma(zh, c0));
    let (vh, v0) = two_prod(ch, zh);
    let vl = ch.fma(zl, cl.fma(zh, v0));
    let (uh, u0) = two_prod(ch, Simd::splat(kc.two_thirds_hi));
    let ul = ch.fma(Simd::splat(kc.two_thirds_lo), cl.fma(Simd::splat(kc.two_thirds_hi), u0));
    let (wh, w0) = two_prod(vh, Simd::splat(kc.two_fifths_hi));
    let wl = vh.fma(Simd::splat(kc.two_fifths_lo), vl.fma(Simd::splat(kc.two_fifths_hi), w0));
    let tail = vh * zh * T::poly::<{Poly::LogkP}>(zh);
    let (ah, al) = two_sum(sh + sh, uh);
    let (bh, bl) = two_sum(ah, wh);
    let (eh, el) = two_prod(e, Simd::splat(kc.ln2_hi));
    let (hh, hl) = two_sum(eh, bh);
    let lo = hl + (bl + al + (sl + sl) + ul + wl + tail + e.fma(Simd::splat(kc.ln2_lo), el));
    let (rh, rl) = fast_two_sum(hh, lo);
    return (rh, rl);
}

/// Evaluate `erf(x)` as a double word `(hi, lo)` on `|x| < 0.5`.
pub fn erf_small<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let z = x * x;
    let (ph, p0) = two_prod(x, Simd::splat(kc.two_sqrtpi_hi));
    let (h, l) = fast_two_sum(ph, p0 + x.fma(Simd::splat(kc.two_sqrtpi_lo), x * z * T::poly::<{Poly::ErfP}>(z)));
    return (h, l);
}

/// Compute `erfc(a)` for `a >= 0.5` as `(hi, lo, k)` representing `(hi + lo) * 2^k`.
pub fn erfc_dw<T: Lane, const N: usize>(a: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Simd<T, N>) {
    let b = at_most(at_least(a, sp(0.5)), Simd::splat(T::kc().erfc_max));
    let (m, e) = T::frexp(b);
    let (gh, gl) = T::erfc_g(b, (e + T::c(1.0)) * T::c(8.0) + ((m - T::c(1.0)) * T::c(8.0)).floor());
    let (sh, sl) = two_prod(b, b);
    let (eh, el, k) = T::expk(-sh, -sl);
    let (ph, p0) = two_prod(eh, gh);
    return (ph, p0 + eh.fma(gl, el * gh), k);
}

/// Finalize `pow(x, y)` applying overflow/underflow bounds and C Annex F special cases.
pub fn pow_finish<T: Lane, const N: usize>(
    x: Simd<T, N>,
    y: Simd<T, N>,
    yint: Mask<N>,
    yodd: Mask<N>,
    zh: Simd<T, N>,
    m0: Simd<T, N>,
) Simd<T, N> {
    let kc = T::kc();
    let m = choose(
        zh.greater_than(Simd::<T, N>::splat(kc.exp_max) + T::c(1.0)),
        inf(),
        choose(zh.less_than(Simd::<T, N>::splat(kc.exp_min) - T::c(1.0)), sp(0.0), m0),
    );
    let plain = x.greater_than(sp(0.0)) & x.less_than(inf()) & y.abs().less_than(inf()) & y.not_equal(sp(0.0)) & x.not_equal(
        sp(1.0),
    );
    if likely(plain.all()) {
        return m;
    }
    return pow_special(x, y, yint, yodd, m);
}

fn pow_special<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>, yint: Mask<N>, yodd: Mask<N>, m0: Simd<T, N>) Simd<
    T,
    N
> {
    let a = x.abs();
    let mut m = m0;
    let ylt = y.less_than(sp(0.0));
    m = choose(a.equal(sp(0.0)), choose(ylt, inf(), sp(0.0)), m);
    m = choose(a.equal(inf()), choose(ylt, sp(0.0), inf()), m);
    m = choose(
        y.abs().equal(inf()),
        choose(a.equal(sp(1.0)), sp(1.0), choose(a.less_than(sp(1.0)) ^ ylt, sp(0.0), inf())),
        m,
    );
    let neg = sp::<T, N>(1.0).copysign(x).less_than(sp(0.0));
    let r = choose(neg & yodd, -m, m);
    let bad = x.is_nan() | y.is_nan() | neg & !yint & x.not_equal(sp(0.0)) & a.not_equal(inf());
    return choose(y.equal(sp(0.0)) | x.equal(sp(1.0)), sp(1.0), choose(bad, nan(), r));
}

/// Compute `x - j * (pi/2)` via four-part Cody-Waite FMA subtraction.
pub fn sub_pio2<T: Lane, const N: usize>(x: Simd<T, N>, j: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let r = (-j).fma(Simd::splat(kc.pio2_2), (-j).fma(Simd::splat(kc.pio2_1), x));
    return (-j).fma(Simd::splat(kc.pio2_4), (-j).fma(Simd::splat(kc.pio2_3), r));
}

/// Reduce `x` modulo `pi/2` into `(quadrant, r_hi, r_lo)`, using Payne-Hanek above `cw_max`.
pub fn rem_pio2<T: Lane, const N: usize>(x: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let big = x.abs().greater_equal(Simd::splat(kc.cw_max));
    if unlikely(big.any()) {
        let (q, rh, rl) = rem_pio2_cw(x, choose(big, sp::<T, N>(0.0), (x * kc.two_over_pi).round_even()));
        let fin = x.is_finite();
        let (bq, bh, bl) = T::rem_pio2_big(choose(big & fin, x, Simd::splat(kc.cw_max)));
        return (choose(big, bq, q), choose(big, choose(fin, bh, x - x), rh), choose(big, bl, rl));
    }
    let (q, rh, rl) = rem_pio2_cw(x, (x * kc.two_over_pi).round_even());
    return (q, rh, rl);
}

@always_inline
fn rem_pio2_run<const M: usize>(a: []f32, c: usize) (Simd<f32, M>, Simd<f32, M>, Simd<f32, M>) {
    let (dq, dh, dl) = rem_pio2(load::<f32, M>(a, c).cast::<f64>());
    let rh = dh.cast::<f32>();
    return (dq.cast::<f32>(), rh, (dh - rh.cast::<f64>() + dl).cast::<f32>());
}

fn rem_pio2_cw<T: Lane, const N: usize>(x: Simd<T, N>, k: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Simd<T, N>) {
    let kc = T::kc();
    let r1 = (-k).fma(Simd::splat(kc.pio2_1), x);
    let (ph, pl) = two_prod(k, Simd::splat(kc.pio2_2f));
    let (s, e) = two_sum(r1, -ph);
    let (rh, rl) = fast_two_sum(s, (-k).fma(Simd::splat(kc.pio2_3f), e - pl));
    return (k - (k * T::c(0.25)).floor() * T::c(4.0), rh, rl);
}

/// Decompose `|x|` for `cbrt` into `(scaled_mantissa, initial_root, exponent_div_3)`.
pub fn cbrt_start<T: Lane, const P: Poly, const N: usize>(a: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Simd<T, N>) {
    let (m, e) = frexp_any(a);
    let q = (e * T::c(1.0 / 3.0)).round_even();
    let r = e - q * T::c(3.0);
    let up = r.equal(sp(1.0));
    let dn = r.equal(sp(-1.0));
    let s: Simd<T, N> = choose(up, sp(1.2599210498948731648), choose(dn, sp(0.79370052598409973738), sp(1.0)));
    let p2: Simd<T, N> = choose(up, sp(2.0), choose(dn, sp(0.5), sp(1.0)));
    return (m * p2, T::poly::<P>(m) * s, q);
}

/// Rescale and restore sign for `cbrt(x)`, preserving `+-0`, `+-inf`, and `NaN`.
pub fn cbrt_finish<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>, q: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    return choose(a.equal(sp(0.0)) | a.equal(inf()) | x.is_nan(), x + x, (y * T::pow2i(q)).copysign(x));
}

/// Compute scaling exponent `e` and whether any lane of `hi` requires rescaling in `hypot`.
pub fn hypot_e<T: Lane, const N: usize>(hi: Simd<T, N>) (Simd<T, N>, bool) {
    let kc = T::kc();
    let far = hi.greater_than(Simd::splat(kc.hyp_hi)) | hi.less_than(Simd::splat(kc.hyp_lo)) & hi.not_equal(sp(0.0));
    let (_, e) = frexp_any(choose(far, hi, sp(1.0)));
    return (e, far.any());
}

/// Apply C Annex F `inf`/`NaN` precedence to a computed `hypot` magnitude `r`.
pub fn hypot_finish<T: Lane, const N: usize>(x: Simd<T, N>, y: Simd<T, N>, r: Simd<T, N>) Simd<T, N> {
    return choose(x.abs().equal(inf()) | y.abs().equal(inf()), inf(), choose(x.is_nan() | y.is_nan(), x + y, r));
}

/// Normalize `(y, x)` magnitudes and infinities for `atan2`, returning `(num, den, swapped)`.
pub fn atan2_nd<T: Lane, const N: usize>(y: Simd<T, N>, x: Simd<T, N>) (Simd<T, N>, Simd<T, N>, Mask<N>) {
    let xi = x.abs().equal(inf());
    let yi = y.abs().equal(inf());
    let n = choose(yi, sp(1.0), choose(xi, sp(0.0), y.abs()));
    let d = choose(xi, sp(1.0), choose(yi, sp(0.0), x.abs()));
    return (n, d, n.greater_than(d));
}

/// Reconstruct the signed four-quadrant `atan2(y, x)` angle from octant value `v`.
pub fn atan2_finish<T: Lane, const N: usize>(y: Simd<T, N>, x: Simd<T, N>, swap: Mask<N>, v: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let neg = sp::<T, N>(1.0).copysign(x).less_than(sp(0.0));
    let m: Simd<T, N> = choose(swap, sp(1.0), choose(neg, sp(2.0), sp(0.0)));
    let r = m * kc.pio2_hi + (m * kc.pio2_lo + choose(swap ^ neg, -v, v));
    return choose(x.is_nan() | y.is_nan(), x + y, r.copysign(y));
}

/// Classify exponent `y` into `(is_integer, is_odd_integer)` masks for `pow`.
pub fn pow_parity<T: Lane, const N: usize>(y: Simd<T, N>) (Mask<N>, Mask<N>) {
    let yi = y.trunc().equal(y);
    let half = y * T::c(0.5);
    return (yi, yi & half.trunc().not_equal(half));
}

/// Compute stable `log1p` argument for `asinh(a)` avoiding cancellation near zero and overflow.
pub fn asinh_arg<T: Lane, const N: usize>(a: Simd<T, N>) Simd<T, N> {
    let two = a.greater_than(sp(2.0));
    let z = a * a;
    let w = (z + T::c(1.0)).sqrt();
    let q = choose(two, sp(1.0), z) / choose(two, w + a, w + T::c(1.0));
    return choose(
        a.greater_than(Simd::splat(T::kc().big)),
        a - T::c(1.0),
        choose(two, a.fma(sp(2.0), sp(-1.0)) + q, a + q),
    );
}

/// Restore sign, large-argument `ln(2)` offset, and special values for `asinh(x)`.
pub fn asinh_finish<T: Lane, const N: usize>(x: Simd<T, N>, v: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let a = x.abs();
    let r = choose(a.greater_than(Simd::splat(kc.big)), v + kc.ln2_hi, v);
    return choose(a.less_than(Simd::splat(kc.tiny)) | x.is_nan() | a.equal(inf()), x, r.copysign(x));
}

/// Compute stable `log1p` argument for `acosh(x)` avoiding cancellation near `x = 1`.
pub fn acosh_arg<T: Lane, const N: usize>(x: Simd<T, N>) Simd<T, N> {
    let t = x - T::c(1.0);
    let w = (t * (t + T::c(2.0))).sqrt();
    let two = x.fma(sp(2.0), sp(-1.0)) - T::c(1.0) / (x + w);
    return choose(x.greater_than(Simd::splat(T::kc().big)), t, choose(x.greater_than(sp(2.0)), two, t + w));
}

/// Apply domain check (`x < 1 -> NaN`), `ln(2)` offset, and `+inf` rule for `acosh(x)`.
pub fn acosh_finish<T: Lane, const N: usize>(x: Simd<T, N>, v: Simd<T, N>) Simd<T, N> {
    let kc = T::kc();
    let r = choose(x.greater_than(Simd::splat(kc.big)), v + kc.ln2_hi, v);
    return choose(x.greater_equal(sp(1.0)), choose(x.equal(inf()), x, r), nan());
}

/// Restore sign and apply `|x| >= 1` domain rules for `atanh(x)`.
pub fn atanh_finish<T: Lane, const N: usize>(x: Simd<T, N>, v: Simd<T, N>) Simd<T, N> {
    let a = x.abs();
    let out = choose(a.equal(sp(1.0)), inf(), choose(a.greater_than(sp(1.0)), nan(), v * T::c(0.5)));
    return choose(a.less_than(Simd::splat(T::kc().tiny)) | x.is_nan(), x, out.copysign(x));
}

/// Evaluate `sin(rh + rl)` on `|rh| <= pi/4`.
pub fn sin_core<T: Lane, const N: usize>(rh: Simd<T, N>, rl: Simd<T, N>) Simd<T, N> {
    let z = rh * rh;
    return rh + (z * rh).fma(T::poly::<{Poly::SinP}>(z), (-(z * T::c(0.5))).fma(rl, rl));
}

/// Evaluate `cos(rh + rl)` on `|rh| <= pi/4`.
pub fn cos_core<T: Lane, const N: usize>(rh: Simd<T, N>, rl: Simd<T, N>) Simd<T, N> {
    let z = rh * rh;
    let hz = z * T::c(0.5);
    let w = sp::<T, N>(1.0) - hz;
    return w + (sp::<T, N>(1.0) - w - hz + (z * z).fma(T::poly::<{Poly::CosP}>(z), -(rh * rl)));
}

// Exact integer-valued `f64 <-> i64` via `1.5 * 2^52` bias (AVX2 lacks `vcvttpd2qq`/`vcvtqq2pd`).
const fn f2i<const N: usize>(k: Simd<f64, N>) Simd<i64, N> {
    return (choose(k.equal(k), k, Simd::splat(0.0)) + 0x1.8p52).to_bits().wrapping_sub(
        Simd::splat(0x4338000000000000u64),
    ).bitcast::<i64, N>();
}

const fn i2f<const N: usize>(i: Simd<i64, N>) Simd<f64, N> {
    return Simd::<f64, N>::from_bits(i.bitcast::<u64, N>().wrapping_add(Simd::splat(0x4338000000000000u64))) - 0x1.8p52;
}

fn log_cell<const N: usize>(x: Simd<f64, N>) (Simd<f64, N>, Simd<f64, N>, Simd<f64, N>, Simd<f64, N>, Simd<f64, N>) {
    let sub = x.less_than(Simd::splat(0x1p-1022)) & x.greater_than(Simd::splat(0.0));
    let (xs, ds) = if unlikely(sub.any()) {
        (choose(sub, x * 0x1p54, x), choose(sub, Simd::<f64, N>::splat(-54.0), Simd::splat(0.0)))
    } else {
        (x, Simd::<f64, N>::splat(0.0))
    };
    let ix = xs.to_bits();
    let tmp = ix.wrapping_sub(Simd::splat(0x3fe6000000000000u64));
    let i = tmp >> 45 & 127;
    let b = ((i << 1) + i).cast::<u32>().to_array();
    let z = Simd::<f64, N>::from_bits(ix.wrapping_sub(tmp & 0xfff0000000000000u64));
    let invc = col::<f64, N>(c64::LOG_TAB, &b, 0);
    let kf = i2f(tmp.bitcast::<i64, N>() >> 52) + ds;
    return (
        kf,
        z.fma(invc, Simd::splat(-1.0)),
        col::<f64, N>(c64::LOG_TAB, &b, 1),
        col::<f64, N>(c64::LOG_TAB, &b, 2),
        invc
    );
}

extend f32 as Lane {
    pub fn c(v: f64) f32 {
        return v as f32;
    }

    pub fn kc() &'static Konsts<f32> {
        return &c32::K;
    }

    pub fn poly<const P: Poly, const N: usize>(z: Simd<f32, N>) Simd<f32, N> {
        return c32::poly::<P, N>(z);
    }

    pub fn pow2i<const N: usize>(k: Simd<f32, N>) Simd<f32, N> {
        return Simd::<f32, N>::from_bits((k + 12583039.0).to_bits() << 23);
    }

    pub fn frexp<const N: usize>(x: Simd<f32, N>) (Simd<f32, N>, Simd<f32, N>) {
        let b = x.to_bits();
        return (
            Simd::<f32, N>::from_bits(b & 0x007FFFFF | 0x3F800000),
            ((b >> 23).bitcast::<i32, N>() - 127).cast::<f32>()
        );
    }

    pub fn rem_pio2_big<const N: usize>(x: Simd<f32, N>) (Simd<f32, N>, Simd<f32, N>, Simd<f32, N>) {
        let a = x.to_array();
        let mut q = a;
        let mut h = a;
        let mut l = a;
        if N == 2 {
            let (rq, rh, rl) = rem_pio2_run::<2>(a, 0);
            store(q, 0, rq);
            store(h, 0, rh);
            store(l, 0, rl);
        } else if N == 4 {
            let (rq, rh, rl) = rem_pio2_run::<4>(a, 0);
            store(q, 0, rq);
            store(h, 0, rh);
            store(l, 0, rl);
        } else {
            let (rq, rh, rl) = rem_pio2_run::<8>(a, 0);
            store(q, 0, rq);
            store(h, 0, rh);
            store(l, 0, rl);
            if N == 16 {
                let (sq, sh, sl) = rem_pio2_run::<8>(a, 8);
                store(q, 8, sq);
                store(h, 8, sh);
                store(l, 8, sl);
            }
        }
        return (Simd::<f32, N>::from_array(q), Simd::<f32, N>::from_array(h), Simd::<f32, N>::from_array(l));
    }

    pub fn add_exp<const N: usize>(y: Simd<f32, N>, k: Simd<f32, N>) Simd<f32, N> {
        let e = choose(k.equal(k), (k + 12582912.0).to_bits() << 23, Simd::splat(0));
        return Simd::<f32, N>::from_bits(y.to_bits().wrapping_add(e));
    }

    pub fn erfc_g<const N: usize>(a: Simd<f32, N>, i: Simd<f32, N>) (Simd<f32, N>, Simd<f32, N>) {
        let (h, l) = c32::erfc_g(a, i);
        return (h, l);
    }

    pub fn expk<const N: usize>(xh: Simd<f32, N>, xl: Simd<f32, N>) (Simd<f32, N>, Simd<f32, N>, Simd<f32, N>) {
        let (h, l, k) = expk_p(xh, xl);
        return (h, l, k);
    }

    pub fn log_parts<const N: usize>(x: Simd<f32, N>) (Simd<f32, N>, Simd<f32, N>, Simd<f32, N>, Simd<f32, N>) {
        let (e, a, b, im) = log_parts_p(x);
        return (e, a, b, im);
    }

    pub fn logk<const N: usize>(x: Simd<f32, N>) (Simd<f32, N>, Simd<f32, N>) {
        let (h, l) = logk_p(x);
        return (h, l);
    }

    pub fn index<const N: usize>(k: Simd<f32, N>) Simd<u32, N> {
        return k.cast::<u32>();
    }

    pub fn inf<const N: usize>() Simd<f32, N> {
        return Simd::<f32, N>::from_bits(Simd::splat(0x7F800000));
    }

    pub fn nan<const N: usize>() Simd<f32, N> {
        return Simd::<f32, N>::from_bits(Simd::splat(0x7FC00000));
    }

    pub fn log_b<const N: usize>(x: Simd<f32, N>) (Simd<f32, N>, Simd<f32, N>, Simd<f32, N>) {
        let (f, e) = log_split(x);
        let (v, im) = log1p_f(f);
        return (e, v, im);
    }

    pub fn of_i32<const N: usize>(n: Simd<i32, N>) (Simd<f32, N>, Simd<f32, N>) {
        let (h, l) = two_sum((n >> 8 << 8).cast::<f32>(), (n & 0xFF).cast::<f32>());
        return (h, l);
    }
}

extend f64 as Lane {
    pub fn c(v: f64) f64 {
        return v;
    }

    pub fn kc() &'static Konsts<f64> {
        return &c64::K;
    }

    pub fn poly<const P: Poly, const N: usize>(z: Simd<f64, N>) Simd<f64, N> {
        return c64::poly::<P, N>(z);
    }

    pub fn pow2i<const N: usize>(k: Simd<f64, N>) Simd<f64, N> {
        return Simd::<f64, N>::from_bits((k + 6755399441056767.0).to_bits() << 52);
    }

    pub fn frexp<const N: usize>(x: Simd<f64, N>) (Simd<f64, N>, Simd<f64, N>) {
        let b = x.to_bits();
        return (
            Simd::<f64, N>::from_bits(b & 0x000FFFFFFFFFFFFF | 0x3FF0000000000000),
            i2f((b >> 52).bitcast::<i64, N>() - 1023)
        );
    }

    pub fn rem_pio2_big<const N: usize>(x: Simd<f64, N>) (Simd<f64, N>, Simd<f64, N>, Simd<f64, N>) {
        let b = x.to_bits() & 0x7FFFFFFFFFFFFFFF;
        let mant = b & 0x000FFFFFFFFFFFFF | 0x0010000000000000;
        let j0 = (b >> 52) - 1013;
        let w = j0 >> 5;
        let sh = 32 - (j0 & 31);
        let all = Mask::<N>::splat(true);
        let zero = Simd::<u64, N>::splat(0);
        let mut lim: [Simd<u64, N>; 7] = [zero; 7];
        // Safety: `w + k + 1` stays within `TWO_OVER_PI[0..40]` for all finite `f64` exponents above `cw_max`.
        let mut prev = unsafe gather_unchecked(c64::TWO_OVER_PI, w, all, zero);
        for k in 0..7 {
            let next = unsafe gather_unchecked(c64::TWO_OVER_PI, w + (k as u64 + 1), all, zero);
            lim[6 - k] = (prev << 32 | next) >> sh & 0xFFFFFFFF;
            prev = next;
        }
        let m0 = mant & 0xFFFFFFFF;
        let m1 = mant >> 32;
        let mut acc: [Simd<u64, N>; 9] = [zero; 9];
        for k in 0..7 {
            let p0 = m0.wrapping_mul(lim[k]);
            let p1 = m1.wrapping_mul(lim[k]);
            acc[k] = acc[k].wrapping_add(p0 & 0xFFFFFFFF);
            acc[k + 1] = acc[k + 1].wrapping_add((p0 >> 32).wrapping_add(p1 & 0xFFFFFFFF));
            acc[k + 2] = acc[k + 2].wrapping_add(p1 >> 32);
        }
        for c in 0..8 {
            acc[c + 1] = acc[c + 1].wrapping_add(acc[c] >> 32);
            acc[c] = acc[c] & 0xFFFFFFFF;
        }
        let a1 = acc[1];
        let a2 = acc[2];
        let a3 = acc[3];
        let a4 = acc[4];
        let a5 = acc[5];
        let a6 = acc[6];
        let q0 = (a6 >> 30).cast::<f64>();
        let fh = ((a6 & 0x3FFFFFFF) << 23 | a5 >> 9).cast::<f64>() * 0x1p-53;
        let fm = ((a5 & 0x1FF) << 44 | a4 << 12 | a3 >> 20).cast::<f64>() * 0x1p-106;
        let fl = ((a3 & 0xFFFFF) << 33 | a2 << 1 | a1 >> 31).cast::<f64>() * 0x1p-159;
        let kc = &c64::K;
        let up = fh.greater_equal(Simd::splat(0.5));
        let q1 = choose(up, q0 + 1.0, q0);
        let q = choose(q1.greater_equal(Simd::splat(4.0)), q1 - 4.0, q1);
        let (h, l) = fast_two_sum(choose(up, fh - 1.0, fh), fm);
        let (p, p0) = two_prod(h, Simd::splat(kc.pio2_hi));
        let (rh, rl) = fast_two_sum(p, h.fma(Simd::splat(kc.pio2_lo), (l + fl).fma(Simd::splat(kc.pio2_hi), p0)));
        let neg = x.less_than(Simd::splat(0.0));
        let qn = choose(q.equal(Simd::splat(0.0)), q, 4.0 - q);
        return (choose(neg, qn, q), choose(neg, -rh, rh), choose(neg, -rl, rl));
    }

    pub fn add_exp<const N: usize>(y: Simd<f64, N>, k: Simd<f64, N>) Simd<f64, N> {
        let e = choose(k.equal(k), (k + 6755399441055744.0).to_bits() << 52, Simd::splat(0));
        return Simd::<f64, N>::from_bits(y.to_bits().wrapping_add(e));
    }

    pub fn erfc_g<const N: usize>(a: Simd<f64, N>, i: Simd<f64, N>) (Simd<f64, N>, Simd<f64, N>) {
        let (h, l) = c64::erfc_g(a, i);
        return (h, l);
    }

    pub fn expk<const N: usize>(xh: Simd<f64, N>, xl: Simd<f64, N>) (Simd<f64, N>, Simd<f64, N>, Simd<f64, N>) {
        let kc = &c64::K;
        let kn = (xh * kc.inv_ln2n).round_even();
        let r = (-kn).fma(Simd::splat(kc.ln2n_hi), xh) + (-kn).fma(Simd::splat(kc.ln2n_lo), xl);
        let ki = f2i(kn);
        let b = ((ki & 127) << 1).cast::<u32>().to_array();
        let th = col::<f64, N>(c64::EXP_TAB, &b, 0);
        let tmp = col::<f64, N>(c64::EXP_TAB, &b, 1) + r + r * r * c64::poly::<{Poly::ExpT}, N>(r);
        return (th, th * tmp, i2f(ki >> 7));
    }

    pub fn log_parts<const N: usize>(x: Simd<f64, N>) (Simd<f64, N>, Simd<f64, N>, Simd<f64, N>, Simd<f64, N>) {
        let (kf, r, lch, lcl, invc) = log_cell(x);
        let (a, a0) = two_sum(lch, r);
        return (kf, a, a0 + (lcl + r * r * r.fma(c64::poly::<{Poly::LogT}, N>(r), Simd::splat(-0.5))), invc * (1.0 - r));
    }

    pub fn logk<const N: usize>(x: Simd<f64, N>) (Simd<f64, N>, Simd<f64, N>) {
        let kc = &c64::K;
        let (kf, r, lch, lcl, _) = log_cell(x);
        let (eh, e0) = two_prod(kf, Simd::splat(kc.ln2_hi));
        let (s1, e1) = two_sum(eh, lch);
        let (s2, e2) = two_sum(s1, r);
        let (qh, ql) = two_prod(r, r);
        let (s3, e3) = two_sum(s2, qh * -0.5);
        let lo = kf.fma(Simd::splat(kc.ln2_lo), e0) + lcl + e1 + e2 + e3 + ql * -0.5 + r * qh * c64::poly::<
            {Poly::LogTP},
            N
        >(r);
        let (h, l) = fast_two_sum(s3, lo);
        return (h, l);
    }

    pub fn index<const N: usize>(k: Simd<f64, N>) Simd<u32, N> {
        return f2i(k).cast::<u32>();
    }

    pub fn inf<const N: usize>() Simd<f64, N> {
        return Simd::<f64, N>::from_bits(Simd::splat(0x7FF0000000000000));
    }

    pub fn nan<const N: usize>() Simd<f64, N> {
        return Simd::<f64, N>::from_bits(Simd::splat(0x7FF8000000000000));
    }

    pub fn log_b<const N: usize>(x: Simd<f64, N>) (Simd<f64, N>, Simd<f64, N>, Simd<f64, N>) {
        let (kf, r, lch, lcl, invc) = log_cell(x);
        return (
            kf,
            lch + (r + (lcl + r * r * r.fma(c64::poly::<{Poly::LogT}, N>(r), Simd::splat(-0.5)))),
            invc * (1.0 - r)
        );
    }

    pub fn of_i32<const N: usize>(n: Simd<i32, N>) (Simd<f64, N>, Simd<f64, N>) {
        return (i2f(n.cast::<i64>()), Simd::<f64, N>::splat(0.0));
    }
}
