// Common math operations on scalars, vectors, and matrices: rounding, min/max, clamp, mix, step,
// float classification, bit reinterpretation, texture wrap, and component reductions.
// `min`, `max`, and `clamp` compare with `<`: a NaN first argument propagates while a NaN second argument loses.
// `abs` evaluates `x >= 0 ? x : -x`, preserving `-0.0` and NaN.

import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;

/// Specification of component-wise minimum: `(y < x) ? y : x`.
pub spec fn spec_min<T: Scalar>(x: T, y: T) T {
    return if y.less(x) {
        y
    } else {
        x
    };
}

/// Specification of component-wise maximum: `(x < y) ? y : x`.
pub spec fn spec_max<T: Scalar>(x: T, y: T) T {
    return if x.less(y) {
        y
    } else {
        x
    };
}

/// Specification of component-wise step: `0` when `x < edge`, else `1`.
pub spec fn spec_step<T: Scalar>(edge: T, x: T) T {
    return if x.less(edge) {
        T::zero()
    } else {
        T::one()
    };
}

const fn min_of<T: Scalar>(x: T, y: T) T
    ensures |r| r == spec_min(x, y)
    panics if false
{
    if y.less(x) {
        return y;
    }
    return x;
}

const fn max_of<T: Scalar>(x: T, y: T) T
    ensures |r| r == spec_max(x, y)
    panics if false
{
    if x.less(y) {
        return y;
    }
    return x;
}

fn abs_of<T: Scalar>(x: T) T {
    if x.greater_equal(T::zero()) {
        return x;
    }
    return -x;
}

fn lerp<T: Scalar, U: Float>(x: T, y: T, a: U) T {
    return (x.cast::<U>() * (U::one() - a) + y.cast::<U>() * a).cast::<T>();
}

fn fract_of<T: Float>(x: T) T {
    return x - x.floor();
}

fn mod_of<T: Float>(x: T, y: T) T {
    return x - y * (x / y).floor();
}

/// Types accepted by [`abs`]: scalars, vectors, and matrices.
pub interface Abs: Copy {
    /// Returns the component-wise absolute value of `self`.
    fn abs(self: Self) Self;
}

/// Returns the component-wise absolute value `x >= 0 ? x : -x`.
///
/// `-0.0` stays `-0.0`, NaN stays NaN, and unsigned values are returned unchanged.
pub fn abs<G: Abs>(x: G) G {
    return x.abs();
}

extend<T: Scalar> T as Abs {
    pub fn abs(self: T) T {
        return abs_of(self);
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Abs {
    pub fn abs(self: Vec<T, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            r.e[i] = abs_of(self.e[i]);
        }
        return r;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Abs {
    pub fn abs(self: Mat<T, C, R>) Mat<T, C, R> {
        let mut m = self;
        for i in 0..C {
            m.c[i] = Abs::abs(self.c[i]);
        }
        return m;
    }
}

/// Returns `1`, `0`, or `-1` per component via `(0 < x) - (x < 0)`.
///
/// Zero and NaN produce `+0.0`. Unsigned `T` is a compile-time error.
pub fn sign<T: Scalar, G: Gen<T>>(x: G) G {
    static_assert(T::is_signed(), "'sign' only accepts signed inputs");
    let mut r = x;
    for i in 0..G::len() {
        let v = x.at(i);
        let p = if T::zero().less(v) {
            T::one()
        } else {
            T::zero()
        };
        let n = if v.less(T::zero()) {
            T::one()
        } else {
            T::zero()
        };
        r.put(i, p - n);
    }
    return r;
}

/// Rounds each component toward negative infinity.
pub fn floor<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).floor());
    }
    return r;
}

/// Rounds each component toward positive infinity.
pub fn ceil<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).ceil());
    }
    return r;
}

/// Rounds each component toward zero.
pub const fn trunc<T: Float, G: Gen<T>>(x: G) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == x.gen_at(i).trunc() }
{
    let mut r = x;
    for i in 0..G::len()
        invariant forall k in 0..i { r.gen_at(k) == x.gen_at(k).trunc() }
    {
        r.put(i, x.at(i).trunc());
    }
    return r;
}

/// Rounds each component to the nearest integer, ties away from zero.
pub fn round<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).round());
    }
    return r;
}

/// Rounds each component to the nearest integer, ties to even.
///
/// NaN yields `+0.0`; infinity or an `f64` half-integer outside `i32` range yields `+/- 2^31`.
pub fn round_even<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        let v = x.at(i);
        let integer = v.cast::<i32>();
        let integer_part = integer.cast::<T>();
        let fractional = fract_of(v);
        let half = T::from_f64(0.5);
        let rounded = if fractional.greater(half) || fractional.less(half) {
            v.round()
        } else if integer % 2 == 0 {
            integer_part
        } else if v.less_equal(T::zero()) {
            integer_part - T::one()
        } else {
            integer_part + T::one()
        };
        r.put(i, rounded);
    }
    return r;
}

/// Returns `x - floor(x)` component-wise.
pub fn fract<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, fract_of(x.at(i)));
    }
    return r;
}

/// Returns `x - y * floor(x / y)` component-wise, broadcasting scalar `y`.
pub fn mod<T: Float, G: Gen<T>, B: Arg<G>>(x: G, y: B) G {
    let d = y.to_gen();
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, mod_of(x.at(i), d.at(i)));
    }
    return r;
}

/// Splits each component into `(fractional, integral)` parts, both carrying the sign of `x`.
pub fn modf<T: Float, G: Gen<T>>(x: G) (G, G) {
    let mut f = x;
    let mut n = x;
    for i in 0..G::len() {
        let (a, b) = x.at(i).modf();
        f.put(i, a);
        n.put(i, b);
    }
    return (f, n);
}

/// Returns `(y < x) ? y : x` component-wise, broadcasting scalar `y`.
pub const fn min<T: Scalar, G: Gen<T>, B: Arg<G>>(x: G, y: B) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == spec_min(x.gen_at(i), y.to_gen().gen_at(i)) }
    panics if false
{
    let b = y.to_gen();
    let mut r = x;
    for i in 0..G::len()
        invariant forall k in 0..G::gen_len() { b.gen_at(k) == y.to_gen().gen_at(k) }
        invariant forall k in 0..i { r.gen_at(k) == spec_min(x.gen_at(k), b.gen_at(k)) }
    {
        r.put(i, min_of(x.at(i), b.at(i)));
    }
    return r;
}

/// Returns `(x < y) ? y : x` component-wise, broadcasting scalar `y`.
pub const fn max<T: Scalar, G: Gen<T>, B: Arg<G>>(x: G, y: B) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == spec_max(x.gen_at(i), y.to_gen().gen_at(i)) }
    panics if false
{
    let b = y.to_gen();
    let mut r = x;
    for i in 0..G::len()
        invariant forall k in 0..G::gen_len() { b.gen_at(k) == y.to_gen().gen_at(k) }
        invariant forall k in 0..i { r.gen_at(k) == spec_max(x.gen_at(k), b.gen_at(k)) }
    {
        r.put(i, max_of(x.at(i), b.at(i)));
    }
    return r;
}

/// Returns `min(max(x, lo), hi)` component-wise, broadcasting scalar bounds.
pub const fn clamp<T: Scalar, G: Gen<T>, B: Arg<G>>(x: G, lo: B, hi: B) G
    ensures |r| forall i in 0..G::gen_len() {
        r.gen_at(i) == spec_min(spec_max(x.gen_at(i), lo.to_gen().gen_at(i)), hi.to_gen().gen_at(i))
    }
    panics if false
{
    let l = lo.to_gen();
    let h = hi.to_gen();
    let mut r = x;
    for i in 0..G::len()
        invariant forall k in 0..G::gen_len() {
            l.gen_at(k) == lo.to_gen().gen_at(k) && h.gen_at(k) == hi.to_gen().gen_at(k)
        }
        invariant forall k in 0..i { r.gen_at(k) == spec_min(spec_max(x.gen_at(k), l.gen_at(k)), h.gen_at(k)) }
    {
        r.put(i, min_of(max_of(x.at(i), l.at(i)), h.at(i)));
    }
    return r;
}

/// Specification of unit-interval clamping: `spec_min(spec_max(x, 0), 1)`.
pub spec fn spec_clamp_unit<T: Scalar>(x: T) T {
    return spec_min(spec_max(x, T::zero()), T::one());
}

/// Clamps each component to `[0, 1]`.
pub const fn clamp_unit<T: Scalar, G: Gen<T>>(x: G) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == spec_clamp_unit(x.gen_at(i)) }
    panics if false
{
    let mut r = x;
    for i in 0..G::len()
        invariant forall k in 0..i { r.gen_at(k) == spec_clamp_unit(x.gen_at(k)) }
    {
        r.put(i, min_of(max_of(x.at(i), T::zero()), T::one()));
    }
    return r;
}

/// Interpolation contract for [`mix`] with interpolant type `A`.
pub interface Mix<A>: Copy {
    /// Interpolates between `self` and `y` using `a`.
    fn mix(self: Self, y: Self, a: A) Self;
}

/// Linearly interpolates `x * (1 - a) + y * a` for float `a`, selects `a ? y : x` for bool `a`, or slerps quaternions.
///
/// Float interpolation computes in the interpolant's float type and converts back; pass `0.5f64` for `f64` interpolation.
pub fn mix<G: Mix<A>, A>(x: G, y: G, a: A) G {
    return x.mix(y, a);
}

extend<T: Scalar, U: Float> T as Mix<U> {
    pub fn mix(self: T, y: T, a: U) T {
        return lerp(self, y, a);
    }
}

extend<T: Scalar> T as Mix<bool> {
    pub const fn mix(self: T, y: T, a: bool) T
        ensures |r| r == if a {
            y
        } else {
            self
        }
        panics if false
    {
        if a {
            return y;
        }
        return self;
    }
}

extend<T: Scalar, U: Float, const N: usize> Vec<T, N> as Mix<U> {
    pub fn mix(self: Vec<T, N>, y: Vec<T, N>, a: U) Vec<T, N> {
        return mix_vec(self, y, Vec::<U, N>::splat(a));
    }
}

extend<T: Scalar, U: Float, const N: usize> Vec<T, N> as Mix<Vec<U, N>> {
    pub fn mix(self: Vec<T, N>, y: Vec<T, N>, a: Vec<U, N>) Vec<T, N> {
        return mix_vec(self, y, a);
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Mix<bool> {
    pub const fn mix(self: Vec<T, N>, y: Vec<T, N>, a: bool) Vec<T, N>
        ensures |r| forall i in 0..N {
            r.e[i] == if a {
                y.e[i]
            } else {
                self.e[i]
            }
        }
        panics if false
    {
        if a {
            return y;
        }
        return self;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Mix<Vec<bool, N>> {
    pub const fn mix(self: Vec<T, N>, y: Vec<T, N>, a: Vec<bool, N>) Vec<T, N>
        ensures |r| forall i in 0..N {
            r.e[i] == if a.e[i] {
                y.e[i]
            } else {
                self.e[i]
            }
        }
        panics if false
    {
        let mut r = self;
        for i in 0..N
            invariant forall k in 0..i {
                r.e[k] == if a.e[k] {
                    y.e[k]
                } else {
                    self.e[k]
                }
            }
            invariant forall k in i..N { r.e[k] == self.e[k] }
        {
            if a.e[i] {
                r.e[i] = y.e[i];
            }
        }
        return r;
    }
}

extend<T: Scalar, U: Float, const C: usize, const R: usize> Mat<T, C, R> as Mix<U> {
    pub fn mix(self: Mat<T, C, R>, y: Mat<T, C, R>, a: U) Mat<T, C, R> {
        return mix_mat(self, y, Mat::<U, C, R> { c: [Vec::<U, R>::splat(a); C] });
    }
}

extend<T: Scalar, U: Float> Mat<T, 2, 2> as Mix<Mat<U, 2, 2>> {
    pub fn mix(self: Mat<T, 2, 2>, y: Mat<T, 2, 2>, a: Mat<U, 2, 2>) Mat<T, 2, 2> {
        return mix_mat(self, y, a);
    }
}

extend<T: Scalar, U: Float> Mat<T, 3, 3> as Mix<Mat<U, 3, 3>> {
    pub fn mix(self: Mat<T, 3, 3>, y: Mat<T, 3, 3>, a: Mat<U, 3, 3>) Mat<T, 3, 3> {
        return mix_mat(self, y, a);
    }
}

extend<T: Scalar, U: Float> Mat<T, 4, 4> as Mix<Mat<U, 4, 4>> {
    pub fn mix(self: Mat<T, 4, 4>, y: Mat<T, 4, 4>, a: Mat<U, 4, 4>) Mat<T, 4, 4> {
        return mix_mat(self, y, a);
    }
}

fn mix_vec<T: Scalar, U: Float, const N: usize>(x: Vec<T, N>, y: Vec<T, N>, a: Vec<U, N>) Vec<T, N> {
    let mut r = x;
    for i in 0..N {
        r.e[i] = lerp(x.e[i], y.e[i], a.e[i]);
    }
    return r;
}

fn mix_mat<T: Scalar, U: Float, const C: usize, const R: usize>(x: Mat<T, C, R>, y: Mat<T, C, R>, a: Mat<U, C, R>) Mat<
    T,
    C,
    R
> {
    let mut m = x;
    for i in 0..C {
        m.c[i] = mix_vec(x.c[i], y.c[i], a.c[i]);
    }
    return m;
}

/// Returns `x < edge ? 0 : 1` component-wise, broadcasting scalar `edge`.
pub const fn step<T: Scalar, G: Gen<T>, B: Arg<G>>(edge: B, x: G) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == spec_step(edge.to_gen().gen_at(i), x.gen_at(i)) }
    panics if false
{
    let e = edge.to_gen();
    let mut r = x;
    for i in 0..G::len()
        invariant forall k in 0..G::gen_len() { e.gen_at(k) == edge.to_gen().gen_at(k) }
        invariant forall k in 0..i { r.gen_at(k) == spec_step(e.gen_at(k), x.gen_at(k)) }
    {
        let v = if x.at(i).less(e.at(i)) {
            T::zero()
        } else {
            T::one()
        };
        r.put(i, v);
    }
    return r;
}

/// Returns Hermite interpolation `t * t * (3 - 2 * t)` with `t = clamp((x - edge0) / (edge1 - edge0), 0, 1)`.
pub fn smoothstep<T: Float, G: Gen<T>, B: Arg<G>>(edge0: B, edge1: B, x: G) G {
    let e0 = edge0.to_gen();
    let e1 = edge1.to_gen();
    let mut r = x;
    for i in 0..G::len() {
        let t = min_of(max_of((x.at(i) - e0.at(i)) / (e1.at(i) - e0.at(i)), T::zero()), T::one());
        r.put(i, t * t * (T::from_i64(3) - T::from_i64(2) * t));
    }
    return r;
}

/// Float classification contract for [`isnan`] and [`isinf`] on scalars, vectors, and quaternions.
pub interface Classify: Copy {
    /// Boolean mask type matching `Self`'s shape.
    type Bools;
    /// Returns `true` per NaN component.
    const fn isnan(self: Self) Self::Bools
        panics if false;
    /// Returns `true` per infinite component.
    const fn isinf(self: Self) Self::Bools
        panics if false;
}

/// Returns `true` for each NaN component.
pub const fn isnan<G: Classify>(x: G) G::Bools
    ensures |r| r == x.isnan()
    panics if false
{
    return x.isnan();
}

/// Returns `true` for each infinite component.
pub const fn isinf<G: Classify>(x: G) G::Bools
    ensures |r| r == x.isinf()
    panics if false
{
    return x.isinf();
}

extend<T: Float> T as Classify {
    type Bools = bool;
    pub const fn isnan(self: T) bool
        ensures |r| r == self.is_nan()
    {
        return self.is_nan();
    }
    pub const fn isinf(self: T) bool
        ensures |r| r == self.is_inf()
    {
        return self.is_inf();
    }
}

extend<T: Float, const N: usize> Vec<T, N> as Classify {
    type Bools = Vec<bool, N>;
    pub const fn isnan(self: Vec<T, N>) Vec<bool, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].is_nan() }
    {
        let mut r = Vec::<bool, N>::splat(false);
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].is_nan() }
        {
            r.e[i] = self.e[i].is_nan();
        }
        return r;
    }
    pub const fn isinf(self: Vec<T, N>) Vec<bool, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].is_inf() }
    {
        let mut r = Vec::<bool, N>::splat(false);
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].is_inf() }
        {
            r.e[i] = self.e[i].is_inf();
        }
        return r;
    }
}

/// `f32` scalar or vector types accepted by [`float_bits_to_int`] and [`float_bits_to_uint`].
pub interface FloatBits: Copy {
    /// Same-shape signed 32-bit integer type.
    type Ints;
    /// Same-shape unsigned 32-bit integer type.
    type UInts;
    /// Reinterprets each `f32` component's bits as `i32`.
    const fn float_bits_to_int(self: Self) Self::Ints;
    /// Reinterprets each `f32` component's bits as `u32`.
    const fn float_bits_to_uint(self: Self) Self::UInts;
}

/// Reinterprets each `f32` component's bit pattern as `i32`.
pub const fn float_bits_to_int<G: FloatBits>(v: G) G::Ints {
    return v.float_bits_to_int();
}

/// Reinterprets each `f32` component's bit pattern as `u32`.
pub const fn float_bits_to_uint<G: FloatBits>(v: G) G::UInts {
    return v.float_bits_to_uint();
}

extend f32 as FloatBits {
    type Ints = i32;
    type UInts = u32;
    pub const fn float_bits_to_int(self: f32) i32
        ensures |r| r == self.bits_int()
    {
        return self.bits_int();
    }
    pub const fn float_bits_to_uint(self: f32) u32
        ensures |r| r == self.bits_uint()
    {
        return self.bits_uint();
    }
}

extend<const N: usize> Vec<f32, N> as FloatBits {
    type Ints = Vec<i32, N>;
    type UInts = Vec<u32, N>;
    pub const fn float_bits_to_int(self: Vec<f32, N>) Vec<i32, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].bits_int() }
    {
        let mut r = Vec::<i32, N>::zero();
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].bits_int() }
        {
            r.e[i] = self.e[i].bits_int();
        }
        return r;
    }
    pub const fn float_bits_to_uint(self: Vec<f32, N>) Vec<u32, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].bits_uint() }
    {
        let mut r = Vec::<u32, N>::zero();
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].bits_uint() }
        {
            r.e[i] = self.e[i].bits_uint();
        }
        return r;
    }
}

/// `i32` or `u32` scalar or vector types accepted by [`int_bits_to_float`] and [`uint_bits_to_float`].
pub interface IntBits<I>: Copy {
    /// Same-shape `f32` scalar or vector type.
    type Floats;
    /// Reinterprets each integer component's bit pattern as `f32`.
    const fn bits_to_float(self: Self) Self::Floats;
}

/// Reinterprets each `i32` component's bit pattern as `f32`.
pub const fn int_bits_to_float<G: IntBits<i32>>(v: G) G::Floats {
    return v.bits_to_float();
}

/// Reinterprets each `u32` component's bit pattern as `f32`.
pub const fn uint_bits_to_float<G: IntBits<u32>>(v: G) G::Floats {
    return v.bits_to_float();
}

extend i32 as IntBits<i32> {
    type Floats = f32;
    pub const fn bits_to_float(self: i32) f32
        ensures |r| r.to_bits() == self as u32
    {
        return f32::from_bits_int(self);
    }
}

extend u32 as IntBits<u32> {
    type Floats = f32;
    pub const fn bits_to_float(self: u32) f32
        ensures |r| r.to_bits() == self
    {
        return f32::from_bits_uint(self);
    }
}

extend<const N: usize> Vec<i32, N> as IntBits<i32> {
    type Floats = Vec<f32, N>;
    pub const fn bits_to_float(self: Vec<i32, N>) Vec<f32, N>
        ensures |r| forall i in 0..N { r.e[i].to_bits() == self.e[i] as u32 }
    {
        let mut r = Vec::<f32, N>::zero();
        for i in 0..N
            invariant forall k in 0..i { r.e[k].to_bits() == self.e[k] as u32 }
        {
            r.e[i] = f32::from_bits_int(self.e[i]);
        }
        return r;
    }
}

extend<const N: usize> Vec<u32, N> as IntBits<u32> {
    type Floats = Vec<f32, N>;
    pub const fn bits_to_float(self: Vec<u32, N>) Vec<f32, N>
        ensures |r| forall i in 0..N { r.e[i].to_bits() == self.e[i] }
    {
        let mut r = Vec::<f32, N>::zero();
        for i in 0..N
            invariant forall k in 0..i { r.e[k].to_bits() == self.e[k] }
        {
            r.e[i] = f32::from_bits_uint(self.e[i]);
        }
        return r;
    }
}

/// Float scalar or vector types accepted by [`fma`].
pub interface Fma: Copy {
    /// Computes `self * b + c`.
    fn fma(self: Self, b: Self, c: Self) Self;
}

/// Computes `a * b + c` with one rounding for scalars and two roundings (product then sum) for vectors.
pub fn fma<G: Fma>(a: G, b: G, c: G) G {
    return a.fma(b, c);
}

extend<T: Float> T as Fma {
    pub fn fma(self: T, b: T, c: T) T {
        return self.fma(b, c);
    }
}

extend<T: Float, const N: usize> Vec<T, N> as Fma {
    pub fn fma(self: Vec<T, N>, b: Vec<T, N>, c: Vec<T, N>) Vec<T, N> {
        return self * b + c;
    }
}

/// Float scalar or vector types paired with same-shape `i32`/`u32` types for [`frexp`], [`ldexp`], [`iround`], and [`uround`].
pub interface IntShaped: Copy {
    /// Same-shape `i32` scalar or vector type.
    type Ints;
    /// Same-shape `u32` scalar or vector type.
    type UInts;
    /// Splits each component into `(mantissa, exponent)`.
    fn frexp(self: Self) (Self, Self::Ints);
    /// Scales each component by `2^exp`.
    fn ldexp(self: Self, exp: Self::Ints) Self;
    /// Truncates `self + 0.5` to signed 32-bit integers.
    fn iround(self: Self) Self::Ints;
    /// Truncates `self + 0.5` to unsigned 32-bit integers.
    fn uround(self: Self) Self::UInts;
}

/// Splits each component into `(mantissa, exponent)` with `|mantissa|` in `[0.5, 1)` for finite non-zeros.
///
/// Zero, infinity, and NaN return themselves with exponent `0`.
pub fn frexp<G: IntShaped>(x: G) (G, G::Ints) {
    let (m, e) = x.frexp();
    return (m, e);
}

/// Returns `x * 2^exp` per component.
pub fn ldexp<G: IntShaped>(x: G, exp: G::Ints) G {
    return x.ldexp(exp);
}

/// Truncates `x + 0.5` to `i32` per component.
///
/// Panics: if any component is negative or NaN.
pub fn iround<G: IntShaped>(x: G) G::Ints {
    return x.iround();
}

/// Truncates `x + 0.5` to `u32` per component.
///
/// Panics: if any component is negative or NaN.
pub fn uround<G: IntShaped>(x: G) G::UInts {
    return x.uround();
}

fn iround_of<T: Float>(x: T) i32 {
    assert(T::zero().less_equal(x), "iround: x must not be negative");
    return (x + T::from_f64(0.5)).cast::<i32>();
}

fn uround_of<T: Float>(x: T) u32 {
    assert(T::zero().less_equal(x), "uround: x must not be negative");
    return (x + T::from_f64(0.5)).cast::<u32>();
}

extend<T: Float> T as IntShaped {
    type Ints = i32;
    type UInts = u32;
    pub fn frexp(self: T) (T, i32) {
        let (m, e) = Float::frexp(self);
        return (m, e);
    }
    pub fn ldexp(self: T, exp: i32) T {
        return Float::ldexp(self, exp);
    }
    pub fn iround(self: T) i32 {
        return iround_of(self);
    }
    pub fn uround(self: T) u32 {
        return uround_of(self);
    }
}

extend<T: Float, const N: usize> Vec<T, N> as IntShaped {
    type Ints = Vec<i32, N>;
    type UInts = Vec<u32, N>;
    pub fn frexp(self: Vec<T, N>) (Vec<T, N>, Vec<i32, N>) {
        let mut m = self;
        let mut e = Vec::<i32, N>::zero();
        for i in 0..N {
            let (a, b) = self.e[i].frexp();
            m.e[i] = a;
            e.e[i] = b;
        }
        return (m, e);
    }
    pub fn ldexp(self: Vec<T, N>, exp: Vec<i32, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            r.e[i] = self.e[i].ldexp(exp.e[i]);
        }
        return r;
    }
    pub fn iround(self: Vec<T, N>) Vec<i32, N> {
        let mut r = Vec::<i32, N>::zero();
        for i in 0..N {
            r.e[i] = iround_of(self.e[i]);
        }
        return r;
    }
    pub fn uround(self: Vec<T, N>) Vec<u32, N> {
        let mut r = Vec::<u32, N>::zero();
        for i in 0..N {
            r.e[i] = uround_of(self.e[i]);
        }
        return r;
    }
}

/// Returns `min(min(a, b), c)` component-wise.
pub const fn min3<T: Scalar, G: Gen<T>>(a: G, b: G, c: G) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == spec_min(spec_min(a.gen_at(i), b.gen_at(i)), c.gen_at(i)) }
    panics if false
{
    let mut r = a;
    for i in 0..G::len()
        invariant forall k in 0..i { r.gen_at(k) == spec_min(spec_min(a.gen_at(k), b.gen_at(k)), c.gen_at(k)) }
    {
        r.put(i, min_of(min_of(a.at(i), b.at(i)), c.at(i)));
    }
    return r;
}

/// Returns `min(min(a, b), min(c, d))` component-wise.
pub const fn min4<T: Scalar, G: Gen<T>>(a: G, b: G, c: G, d: G) G
    ensures |r| forall i in 0..G::gen_len() {
        r.gen_at(i) == spec_min(spec_min(a.gen_at(i), b.gen_at(i)), spec_min(c.gen_at(i), d.gen_at(i)))
    }
    panics if false
{
    let mut r = a;
    for i in 0..G::len()
        invariant forall k in 0..i {
            r.gen_at(k) == spec_min(spec_min(a.gen_at(k), b.gen_at(k)), spec_min(c.gen_at(k), d.gen_at(k)))
        }
    {
        r.put(i, min_of(min_of(a.at(i), b.at(i)), min_of(c.at(i), d.at(i))));
    }
    return r;
}

/// Returns `max(max(a, b), c)` component-wise.
pub const fn max3<T: Scalar, G: Gen<T>>(a: G, b: G, c: G) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == spec_max(spec_max(a.gen_at(i), b.gen_at(i)), c.gen_at(i)) }
    panics if false
{
    let mut r = a;
    for i in 0..G::len()
        invariant forall k in 0..i { r.gen_at(k) == spec_max(spec_max(a.gen_at(k), b.gen_at(k)), c.gen_at(k)) }
    {
        r.put(i, max_of(max_of(a.at(i), b.at(i)), c.at(i)));
    }
    return r;
}

/// Returns `max(max(a, b), max(c, d))` component-wise.
pub const fn max4<T: Scalar, G: Gen<T>>(a: G, b: G, c: G, d: G) G
    ensures |r| forall i in 0..G::gen_len() {
        r.gen_at(i) == spec_max(spec_max(a.gen_at(i), b.gen_at(i)), spec_max(c.gen_at(i), d.gen_at(i)))
    }
    panics if false
{
    let mut r = a;
    for i in 0..G::len()
        invariant forall k in 0..i {
            r.gen_at(k) == spec_max(spec_max(a.gen_at(k), b.gen_at(k)), spec_max(c.gen_at(k), d.gen_at(k)))
        }
    {
        r.put(i, max_of(max_of(a.at(i), b.at(i)), max_of(c.at(i), d.at(i))));
    }
    return r;
}

/// Returns the smaller value per component, ignoring NaN when the other operand is a number.
pub fn fmin<T: Float, G: Gen<T>, B: Arg<G>>(a: G, b: B) G {
    let v = b.to_gen();
    let mut r = a;
    for i in 0..G::len() {
        r.put(i, a.at(i).fmin(v.at(i)));
    }
    return r;
}

/// Returns the larger value per component, ignoring NaN when the other operand is a number.
pub fn fmax<T: Float, G: Gen<T>, B: Arg<G>>(a: G, b: B) G {
    let v = b.to_gen();
    let mut r = a;
    for i in 0..G::len() {
        r.put(i, a.at(i).fmax(v.at(i)));
    }
    return r;
}

/// Returns `fmin(fmax(x, lo), hi)` component-wise, ignoring NaN bounds when a number is present.
pub fn fclamp<T: Float, G: Gen<T>, B: Arg<G>>(x: G, lo: B, hi: B) G {
    let l = lo.to_gen();
    let h = hi.to_gen();
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).fmax(l.at(i)).fmin(h.at(i)));
    }
    return r;
}

/// Float scalar or vector types accepted by [`fmin3`], [`fmin4`], [`fmax3`], and [`fmax4`].
pub interface FMinMax: Copy {
    /// Returns the smallest of three values, ignoring NaNs.
    fn fmin3(self: Self, b: Self, c: Self) Self;
    /// Returns the smallest of four values, ignoring NaNs.
    fn fmin4(self: Self, b: Self, c: Self, d: Self) Self;
    /// Returns the largest of three values, ignoring NaNs.
    fn fmax3(self: Self, b: Self, c: Self) Self;
    /// Returns the largest of four values, ignoring NaNs.
    fn fmax4(self: Self, b: Self, c: Self, d: Self) Self;
}

/// Returns the smallest of `a`, `b`, and `c` per component, ignoring NaNs.
///
/// Scalars evaluate `min(min(a, b), c)` when all arguments are non-NaN; vectors evaluate `fmin(fmin(a, b), c)`.
pub fn fmin3<G: FMinMax>(a: G, b: G, c: G) G {
    return a.fmin3(b, c);
}

/// Returns the smallest of `a`, `b`, `c`, and `d` per component, ignoring NaNs.
///
/// Scalars evaluate `min(min(a, b), min(c, d))` when all arguments are non-NaN; vectors evaluate `fmin(fmin(a, b), fmin(c, d))`.
pub fn fmin4<G: FMinMax>(a: G, b: G, c: G, d: G) G {
    return a.fmin4(b, c, d);
}

/// Returns the largest of `a`, `b`, and `c` per component, ignoring NaNs, matching [`fmin3`] evaluation order.
pub fn fmax3<G: FMinMax>(a: G, b: G, c: G) G {
    return a.fmax3(b, c);
}

/// Returns the largest of `a`, `b`, `c`, and `d` per component, ignoring NaNs, matching [`fmin4`] evaluation order.
pub fn fmax4<G: FMinMax>(a: G, b: G, c: G, d: G) G {
    return a.fmax4(b, c, d);
}

extend<T: Float> T as FMinMax {
    pub fn fmin3(self: T, b: T, c: T) T {
        if self.is_nan() {
            return b.fmin(c);
        }
        if b.is_nan() {
            return self.fmin(c);
        }
        if c.is_nan() {
            return min_of(self, b);
        }
        return min_of(min_of(self, b), c);
    }
    pub fn fmin4(self: T, b: T, c: T, d: T) T {
        if self.is_nan() {
            return b.fmin3(c, d);
        }
        if b.is_nan() {
            return min_of(self, c.fmin(d));
        }
        if c.is_nan() {
            return min_of(self, b).fmin(d);
        }
        if d.is_nan() {
            return min_of(min_of(self, b), c);
        }
        return min_of(min_of(self, b), min_of(c, d));
    }
    pub fn fmax3(self: T, b: T, c: T) T {
        if self.is_nan() {
            return b.fmax(c);
        }
        if b.is_nan() {
            return self.fmax(c);
        }
        if c.is_nan() {
            return max_of(self, b);
        }
        return max_of(max_of(self, b), c);
    }
    pub fn fmax4(self: T, b: T, c: T, d: T) T {
        if self.is_nan() {
            return b.fmax3(c, d);
        }
        if b.is_nan() {
            return max_of(self, c.fmax(d));
        }
        if c.is_nan() {
            return max_of(self, b).fmax(d);
        }
        if d.is_nan() {
            return max_of(max_of(self, b), c);
        }
        return max_of(max_of(self, b), max_of(c, d));
    }
}

extend<T: Float, const N: usize> Vec<T, N> as FMinMax {
    pub fn fmin3(self: Vec<T, N>, b: Vec<T, N>, c: Vec<T, N>) Vec<T, N> {
        return fmin(fmin(self, b), c);
    }
    pub fn fmin4(self: Vec<T, N>, b: Vec<T, N>, c: Vec<T, N>, d: Vec<T, N>) Vec<T, N> {
        return fmin(fmin(self, b), fmin(c, d));
    }
    pub fn fmax3(self: Vec<T, N>, b: Vec<T, N>, c: Vec<T, N>) Vec<T, N> {
        return fmax(fmax(self, b), c);
    }
    pub fn fmax4(self: Vec<T, N>, b: Vec<T, N>, c: Vec<T, N>, d: Vec<T, N>) Vec<T, N> {
        return fmax(fmax(self, b), fmax(c, d));
    }
}

/// Wraps texture coordinates into `[0, 1)` via `fract(x)`.
pub fn repeat<T: Float, G: Gen<T>>(x: G) G {
    return fract(x);
}

/// Wraps mirrored texture coordinates via `fract(abs(x))`.
pub fn mirror_clamp<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, fract_of(abs_of(x.at(i))));
    }
    return r;
}

/// Mirrors texture coordinates on alternating unit intervals.
///
/// Evaluates `mod(floor(abs(x)), 2) + rest >= 1 ? 1 - rest : rest` where `rest = abs(x) - floor(abs(x))`.
pub fn mirror_repeat<T: Float, G: Gen<T>>(x: G) G {
    let two = T::from_i64(2);
    let mut r = x;
    for i in 0..G::len() {
        let a = abs_of(x.at(i));
        let clamped = mod_of(a.floor(), two);
        let floored = a.floor();
        let rest = a - floored;
        let mirror = clamped + rest;
        let v = if mirror.greater_equal(T::one()) {
            T::one() - rest
        } else {
            rest
        };
        r.put(i, v);
    }
    return r;
}

/// Scalar types convertible by [`comp_normalize`] and [`comp_scale`].
pub interface CompScalar: Scalar {
    /// Normalizes an integer component to `[-1, 1]` (signed) or `[0, 1]` (unsigned), or casts floats unchanged.
    fn comp_normalize<F: Float>(self: Self) F;
    /// Scales a normalized float to integer range (saturating out-of-range values), or casts floats unchanged.
    fn comp_scale<F: Float>(x: F) Self;
}

/// Normalizes integer vector components to `[-1, 1]` (signed) or `[0, 1]` (unsigned), or casts float vectors to `F`.
pub fn comp_normalize<F: Float, T: CompScalar, const N: usize>(v: Vec<T, N>) Vec<F, N> {
    let mut r = Vec::<F, N>::zero();
    for i in 0..N {
        r.e[i] = v.e[i].comp_normalize::<F>();
    }
    return r;
}

/// Scales normalized float components into integer type `T` (truncating and saturating out-of-range values), or casts to float `T`.
pub fn comp_scale<T: CompScalar, F: Float, const N: usize>(v: Vec<F, N>) Vec<T, N> {
    let mut r = Vec::<T, N>::zero();
    for i in 0..N {
        r.e[i] = T::comp_scale(v.e[i]);
    }
    return r;
}

extend<T: Int> T as CompScalar {
    pub fn comp_normalize<F: Float>(self: T) F {
        let hi = T::max_value().cast::<F>();
        if T::is_signed() {
            let lo = T::min_value().cast::<F>();
            return (self.cast::<F>() - lo) / (hi - lo) * F::from_i64(2) - F::one();
        }
        return self.cast::<F>() / hi;
    }
    pub fn comp_scale<F: Float>(x: F) T {
        if T::is_signed() {
            let hi = T::max_value().cast::<F>() + F::from_f64(0.5);
            return (x * hi - F::from_f64(0.5)).cast::<T>();
        }
        return (x * T::max_value().cast::<F>()).cast::<T>();
    }
}

extend f32 as CompScalar {
    pub fn comp_normalize<F: Float>(self: f32) F {
        return self.cast::<F>();
    }
    pub fn comp_scale<F: Float>(x: F) f32 {
        return x.cast::<f32>();
    }
}

extend f64 as CompScalar {
    pub fn comp_normalize<F: Float>(self: f64) F {
        return self.cast::<F>();
    }
    pub fn comp_scale<F: Float>(x: F) f64 {
        return x.cast::<f64>();
    }
}

/// Sums all components of `v` from left to right starting at `0`.
pub fn comp_add<T: Scalar, const N: usize>(v: Vec<T, N>) T {
    let mut r = T::zero();
    for i in 0..N {
        r = r + v.e[i];
    }
    return r;
}

/// Multiplies all components of `v` from left to right starting at `1`.
pub fn comp_mul<T: Scalar, const N: usize>(v: Vec<T, N>) T {
    let mut r = T::one();
    for i in 0..N {
        r = r * v.e[i];
    }
    return r;
}

/// Folds [`min`] across all components of `v` left to right (a NaN `v[0]` propagates; later NaNs lose).
pub const fn comp_min<T: Scalar, const N: usize>(v: Vec<T, N>) T
    ensures |r| N == 1 ==> r == v.e[0]
    panics if N == 0
{
    let mut r = v.e[0];
    for i in 1..N
        invariant N == 1 ==> r == v.e[0]
    {
        r = min_of(r, v.e[i]);
    }
    return r;
}

/// Folds [`max`] across all components of `v` left to right.
pub const fn comp_max<T: Scalar, const N: usize>(v: Vec<T, N>) T
    ensures |r| N == 1 ==> r == v.e[0]
    panics if N == 0
{
    let mut r = v.e[0];
    for i in 1..N
        invariant N == 1 ==> r == v.e[0]
    {
        r = max_of(r, v.e[i]);
    }
    return r;
}

/// Returns the smallest component of `v`, ignoring NaNs unless every component is NaN.
pub fn fcomp_min<T: Float, const N: usize>(v: Vec<T, N>) T {
    let mut r = v.e[0];
    for i in 1..N {
        r = r.fmin(v.e[i]);
    }
    return r;
}

/// Returns the largest component of `v`, ignoring NaNs unless every component is NaN.
pub fn fcomp_max<T: Float, const N: usize>(v: Vec<T, N>) T {
    let mut r = v.e[0];
    for i in 1..N {
        r = r.fmax(v.e[i]);
    }
    return r;
}

/// Proves [`clamp`] on `f32` stays in `[lo, hi]` for non-NaN inputs with `lo <= hi`.
pub lemma clamp_f32_range(x: f32, lo: f32, hi: f32)
    requires !x.is_nan() && !lo.is_nan() && !hi.is_nan() && lo <= hi
    ensures lo <= spec_min(spec_max(x, lo), hi) && spec_min(spec_max(x, lo), hi) <= hi
{}

/// Proves [`clamp`] on `f64` stays in `[lo, hi]` for non-NaN inputs with `lo <= hi`.
pub lemma clamp_f64_range(x: f64, lo: f64, hi: f64)
    requires !x.is_nan() && !lo.is_nan() && !hi.is_nan() && lo <= hi
    ensures lo <= spec_min(spec_max(x, lo), hi) && spec_min(spec_max(x, lo), hi) <= hi
{}

/// Proves [`clamp_unit`] on `f32` lands in `[0, 1]` for any non-NaN input.
pub lemma clamp_unit_f32_range(x: f32)
    requires !x.is_nan()
    ensures 0.0f32 <= spec_clamp_unit(x) && spec_clamp_unit(x) <= 1.0f32
{}

/// Proves [`clamp_unit`] on `f64` lands in `[0, 1]` for any non-NaN input.
pub lemma clamp_unit_f64_range(x: f64)
    requires !x.is_nan()
    ensures 0.0f64 <= spec_clamp_unit(x) && spec_clamp_unit(x) <= 1.0f64
{}

/// Proves [`step`] on `f32` returns either `0.0` or `1.0`.
pub lemma step_f32_range(edge: f32, x: f32)
    ensures spec_step(edge, x) == 0.0f32 || spec_step(edge, x) == 1.0f32
{}

/// Proves [`step`] on `f64` returns either `0.0` or `1.0`.
pub lemma step_f64_range(edge: f64, x: f64)
    ensures spec_step(edge, x) == 0.0f64 || spec_step(edge, x) == 1.0f64
{}

/// Proves linear interpolation endpoint identities `a = 0` and `a = 1` on finite `f32`.
pub lemma lerp_f32_endpoints(x: f32, y: f32)
    requires x.is_finite() && y.is_finite()
    ensures x * (1.0f32 - 0.0f32) + y * 0.0f32 == x
    ensures x * (1.0f32 - 1.0f32) + y * 1.0f32 == y
{}

/// Proves the `a = 0` endpoint identity for linear interpolation on finite `f64`.
pub lemma lerp_f64_zero(x: f64, y: f64)
    requires x.is_finite() && y.is_finite()
    ensures x * (1.0f64 - 0.0f64) + y * 0.0f64 == x
{
    assert(x * (1.0f64 - 0.0f64) == x);
    assert(y * 0.0f64 == 0.0f64);
}

/// Proves the `a = 1` endpoint identity for linear interpolation on finite `f64`.
pub lemma lerp_f64_one(x: f64, y: f64)
    requires x.is_finite() && y.is_finite()
    ensures x * (1.0f64 - 1.0f64) + y * 1.0f64 == y
{
    assert(x * (1.0f64 - 1.0f64) == 0.0f64);
    assert(y * 1.0f64 == y);
}
