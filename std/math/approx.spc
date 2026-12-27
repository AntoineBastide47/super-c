// Opt-in approximate and raw-hardware math operations on `std::math` types (`Vec`, `Mat`, `Quat`, `DualQuat`, `LargeVec`).
// Free functions only; excluded from `std::math::all`; none run in compile-time evaluation.
// Every function is safe, trap-free, and UB-free, including under `--emit-c`.
// Edge-case bits (NaNs, signed zeros, FMA contraction, reciprocal estimates) depend on the target ISA;
// vector elementary functions delegate to `std::simd::math::fast` (`<= 2^-11` rel on `f32`, `<= 2^-22` on `f64`).

import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
import std::math::quat as *;
import std::math::dual_quat as *;
import std::math::fused as *;
import std::simd;
import std::simd::approx as sa;
import std::simd::math::fast as smf;
import std::simd::math::lane as sml;

@always_inline
fn scalar_rcp<T: SimdFloat + Float>(x: T) T {
    if sizeof(T) == 4 {
        return sa::rcp(Simd::<T, 4>::splat(x)).extract::<0>();
    }
    return sa::rcp(Simd::<T, 2>::splat(x)).extract::<0>();
}

@always_inline
fn scalar_rcp_nr<T: SimdFloat + Float>(x: T) T {
    if sizeof(T) == 4 {
        return sa::rcp_nr(Simd::<T, 4>::splat(x)).extract::<0>();
    }
    return sa::rcp_nr(Simd::<T, 2>::splat(x)).extract::<0>();
}

@always_inline
fn scalar_rsqrt_nr<T: SimdFloat + Float>(x: T) T {
    if sizeof(T) == 4 {
        return sa::rsqrt_nr(Simd::<T, 4>::splat(x)).extract::<0>();
    }
    return sa::rsqrt_nr(Simd::<T, 2>::splat(x)).extract::<0>();
}

@always_inline
fn scalar_min<T: SimdFloat + Float>(a: T, b: T) T {
    if sizeof(T) == 4 {
        return sa::min(Simd::<T, 4>::splat(a), Simd::<T, 4>::splat(b)).extract::<0>();
    }
    return sa::min(Simd::<T, 2>::splat(a), Simd::<T, 2>::splat(b)).extract::<0>();
}

@always_inline
fn scalar_max<T: SimdFloat + Float>(a: T, b: T) T {
    if sizeof(T) == 4 {
        return sa::max(Simd::<T, 4>::splat(a), Simd::<T, 4>::splat(b)).extract::<0>();
    }
    return sa::max(Simd::<T, 2>::splat(a), Simd::<T, 2>::splat(b)).extract::<0>();
}

@always_inline
fn scalar_mul_add<T: SimdFloat + Float>(a: T, b: T, c: T) T {
    if sizeof(T) == 4 {
        return sa::mul_add(Simd::<T, 4>::splat(a), Simd::<T, 4>::splat(b), Simd::<T, 4>::splat(c)).extract::<0>();
    }
    return sa::mul_add(Simd::<T, 2>::splat(a), Simd::<T, 2>::splat(b), Simd::<T, 2>::splat(c)).extract::<0>();
}

@always_inline
fn scalar_mul_sub<T: SimdFloat + Float>(a: T, b: T, c: T) T {
    if sizeof(T) == 4 {
        return sa::mul_sub(Simd::<T, 4>::splat(a), Simd::<T, 4>::splat(b), Simd::<T, 4>::splat(c)).extract::<0>();
    }
    return sa::mul_sub(Simd::<T, 2>::splat(a), Simd::<T, 2>::splat(b), Simd::<T, 2>::splat(c)).extract::<0>();
}

@always_inline
const fn pack2_4<T: SimdFloat + Float, const N: usize>(v: Vec<T, N>, pad: T) Simd<T, 4> {
    if N >= 2 {
        return Simd::<T, 4>::from_array([v.at(0), v.at(1), pad, pad]);
    }
    return Simd::<T, 4>::splat(pad);
}

@always_inline
fn unpack2_4<T: SimdFloat + Float, const N: usize>(s: Simd<T, 4>) Vec<T, N> {
    let mut r = Vec::<T, N>::zero();
    if N >= 2 {
        r.put(0, s.extract::<0>());
        r.put(1, s.extract::<1>());
    }
    return r;
}

@always_inline
fn rsqrt_nr_splat4<T: SimdFloat + Float>(x: T) Simd<T, 4> {
    if sizeof(T) == 4 {
        return sa::rsqrt_nr(Simd::<T, 4>::splat(x));
    }
    return Simd::<T, 4>::splat(sa::rsqrt_nr(Simd::<T, 2>::splat(x)).extract::<0>());
}

@always_inline
fn pack2<T: SimdFloat + Float, const N: usize>(v: Vec<T, N>) Simd<T, 2> {
    if N >= 2 {
        return Simd::<T, 2>::from_array([v.at(0), v.at(1)]);
    }
    return Simd::<T, 2>::splat(T::zero());
}

@always_inline
fn unpack2<T: SimdFloat + Float, const N: usize>(s: Simd<T, 2>) Vec<T, N> {
    let mut r = Vec::<T, N>::zero();
    if N >= 2 {
        r.put(0, s.extract::<0>());
        r.put(1, s.extract::<1>());
    }
    return r;
}

@always_inline
const fn pack3<T: SimdFloat + Float, const N: usize>(v: Vec<T, N>, pad: T) Simd<T, 4> {
    if N >= 3 {
        return Simd::<T, 4>::from_array([v.at(0), v.at(1), v.at(2), pad]);
    }
    return Simd::<T, 4>::splat(pad);
}

@always_inline
fn unpack3<T: SimdFloat + Float, const N: usize>(s: Simd<T, 4>) Vec<T, N> {
    let mut r = Vec::<T, N>::zero();
    if N >= 3 {
        r.put(0, s.extract::<0>());
        r.put(1, s.extract::<1>());
        r.put(2, s.extract::<2>());
    }
    return r;
}

@always_inline
fn pack4<T: SimdFloat + Float, const N: usize>(v: Vec<T, N>) Simd<T, 4> {
    if N >= 4 {
        return Simd::<T, 4>::from_array([v.at(0), v.at(1), v.at(2), v.at(3)]);
    }
    return Simd::<T, 4>::splat(T::zero());
}

@always_inline
fn unpack4<T: SimdFloat + Float, const N: usize>(s: Simd<T, 4>) Vec<T, N> {
    let mut r = Vec::<T, N>::zero();
    if N >= 4 {
        r.put(0, s.extract::<0>());
        r.put(1, s.extract::<1>());
        r.put(2, s.extract::<2>());
        r.put(3, s.extract::<3>());
    }
    return r;
}

@always_inline
const fn pack_quat<T: SimdFloat + Float>(q: Quat<T>) Simd<T, 4> {
    return Simd::<T, 4>::from_array([q.x, q.y, q.z, q.w]);
}

@always_inline
const fn unpack_quat<T: SimdFloat + Float>(s: Simd<T, 4>) Quat<T> {
    return Quat::<T> { x: s.extract::<0>(), y: s.extract::<1>(), z: s.extract::<2>(), w: s.extract::<3>() };
}

/// Dispatch interface for approximate reciprocal, inverse square root, and division.
pub interface ApproxRecip: Copy {
    /// Estimates `1 / self` with raw hardware precision (typically 8–14 bits).
    fn approx_rcp(self: Self) Self;
    /// Estimates `1 / self` with one Newton-Raphson refinement step.
    fn approx_rcp_nr(self: Self) Self;
    /// Estimates `1 / sqrt(self)` with one Newton-Raphson refinement step.
    fn approx_inversesqrt(self: Self) Self;
    /// Approximates `self / rhs` via `self * approx_rcp_nr(rhs)`.
    fn approx_div(self: Self, rhs: Self) Self;
}

/// Estimates `1 / x` per component with raw hardware precision (typically 8–14 bits).
///
/// Note: exact bits and special-value outputs depend on the target ISA.
///
/// ```superc
/// # import std::math::approx;
/// # import std::math::vec as v;
/// # fn main() i32 {
/// let r = approx::rcp(v::vec4::new(2.0, 4.0, 8.0, 1.0));
/// assert(r.x() > 0.49 && r.x() < 0.51);
/// # return 0;
/// # }
/// ```
@always_inline
pub fn rcp<G: ApproxRecip>(x: G) G {
    return x.approx_rcp();
}

/// Estimates `1 / x` per component refined with one Newton-Raphson step (~16–23 bits on `f32`, ~16 bits on `f64`).
///
/// Note: non-finite or zero inputs produce target-defined results without trapping.
@always_inline
pub fn rcp_nr<G: ApproxRecip>(x: G) G {
    return x.approx_rcp_nr();
}

/// Estimates `1 / sqrt(x)` per component refined with one Newton-Raphson step (~16–23 bits on `f32`, ~16 bits on `f64`).
///
/// Note: non-positive or non-finite inputs produce target-defined results without trapping.
@always_inline
pub fn inversesqrt<G: ApproxRecip>(x: G) G {
    return x.approx_inversesqrt();
}

/// Approximates `a / b` per component as `a * rcp_nr(b)`.
///
/// Note: inherits the precision and special-value behavior of [`rcp_nr`].
@always_inline
pub fn div<G: ApproxRecip>(a: G, b: G) G {
    return a.approx_div(b);
}

extend f32 as ApproxRecip {
    @always_inline
    pub fn approx_rcp(self: f32) f32 {
        return scalar_rcp(self);
    }
    @always_inline
    pub fn approx_rcp_nr(self: f32) f32 {
        return scalar_rcp_nr(self);
    }
    @always_inline
    pub fn approx_inversesqrt(self: f32) f32 {
        return scalar_rsqrt_nr(self);
    }
    @always_inline
    pub fn approx_div(self: f32, rhs: f32) f32 {
        return self * scalar_rcp_nr(rhs);
    }
}

extend f64 as ApproxRecip {
    @always_inline
    pub fn approx_rcp(self: f64) f64 {
        return scalar_rcp(self);
    }
    @always_inline
    pub fn approx_rcp_nr(self: f64) f64 {
        return scalar_rcp_nr(self);
    }
    @always_inline
    pub fn approx_inversesqrt(self: f64) f64 {
        return scalar_rsqrt_nr(self);
    }
    @always_inline
    pub fn approx_div(self: f64, rhs: f64) f64 {
        return self * scalar_rcp_nr(rhs);
    }
}

extend<T: SimdFloat + Float, const N: usize> Vec<T, N> as ApproxRecip {
    @always_inline
    pub fn approx_rcp(self: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            if sizeof(T) == 4 {
                return unpack2_4::<T, N>(sa::rcp(pack2_4(self, T::one())));
            }
            return unpack2::<T, N>(sa::rcp(pack2(self)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::rcp(pack3(self, T::one())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::rcp(pack4(self)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_rcp(self.e[i]);
        }
        return r;
    }

    @always_inline
    pub fn approx_rcp_nr(self: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            if sizeof(T) == 4 {
                return unpack2_4::<T, N>(sa::rcp_nr(pack2_4(self, T::one())));
            }
            return unpack2::<T, N>(sa::rcp_nr(pack2(self)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::rcp_nr(pack3(self, T::one())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::rcp_nr(pack4(self)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_rcp_nr(self.e[i]);
        }
        return r;
    }

    @always_inline
    pub fn approx_inversesqrt(self: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            if sizeof(T) == 4 {
                return unpack2_4::<T, N>(sa::rsqrt_nr(pack2_4(self, T::one())));
            }
            return unpack2::<T, N>(sa::rsqrt_nr(pack2(self)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::rsqrt_nr(pack3(self, T::one())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::rsqrt_nr(pack4(self)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_rsqrt_nr(self.e[i]);
        }
        return r;
    }

    @always_inline
    pub fn approx_div(self: Vec<T, N>, rhs: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            if sizeof(T) == 4 {
                return unpack2_4::<T, N>(sa::div(pack2_4(self, T::zero()), pack2_4(rhs, T::one())));
            }
            return unpack2::<T, N>(sa::div(pack2(self), pack2(rhs)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::div(pack3(self, T::zero()), pack3(rhs, T::one())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::div(pack4(self), pack4(rhs)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = self.e[i] * scalar_rcp_nr(rhs.e[i]);
        }
        return r;
    }
}

/// Dispatch interface for [`min`], [`max`], and [`clamp`] using raw hardware min/max instructions.
pub interface ApproxMinMax: Copy {
    /// Returns the component-wise minimum using raw hardware instructions.
    fn approx_min(self: Self, rhs: Self) Self;
    /// Returns the component-wise maximum using raw hardware instructions.
    fn approx_max(self: Self, rhs: Self) Self;
    /// Clamps each component to `[lo, hi]` via raw hardware min/max instructions.
    fn approx_clamp(self: Self, lo: Self, hi: Self) Self;
}

/// Returns the component-wise minimum using raw hardware vector instructions.
///
/// Note: NaN and signed-zero selection is target-dependent.
@always_inline
pub fn min<G: ApproxMinMax>(a: G, b: G) G {
    return a.approx_min(b);
}

/// Returns the component-wise maximum using raw hardware vector instructions.
///
/// Note: NaN and signed-zero selection is target-dependent.
@always_inline
pub fn max<G: ApproxMinMax>(a: G, b: G) G {
    return a.approx_max(b);
}

/// Clamps each component of `x` to `[lo, hi]` via hardware [`min`] and [`max`].
///
/// Note: NaN and signed-zero behavior is target-dependent.
@always_inline
pub fn clamp<G: ApproxMinMax>(x: G, lo: G, hi: G) G {
    return x.approx_clamp(lo, hi);
}

extend f32 as ApproxMinMax {
    @always_inline
    pub fn approx_min(self: f32, rhs: f32) f32 {
        return scalar_min(self, rhs);
    }
    @always_inline
    pub fn approx_max(self: f32, rhs: f32) f32 {
        return scalar_max(self, rhs);
    }
    @always_inline
    pub fn approx_clamp(self: f32, lo: f32, hi: f32) f32 {
        return scalar_max(scalar_min(self, hi), lo);
    }
}

extend f64 as ApproxMinMax {
    @always_inline
    pub fn approx_min(self: f64, rhs: f64) f64 {
        return scalar_min(self, rhs);
    }
    @always_inline
    pub fn approx_max(self: f64, rhs: f64) f64 {
        return scalar_max(self, rhs);
    }
    @always_inline
    pub fn approx_clamp(self: f64, lo: f64, hi: f64) f64 {
        return scalar_max(scalar_min(self, hi), lo);
    }
}

extend<T: SimdFloat + Float, const N: usize> Vec<T, N> as ApproxMinMax {
    @always_inline
    pub fn approx_min(self: Vec<T, N>, rhs: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            return unpack2::<T, N>(sa::min(pack2(self), pack2(rhs)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::min(pack3(self, T::zero()), pack3(rhs, T::zero())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::min(pack4(self), pack4(rhs)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_min(self.e[i], rhs.e[i]);
        }
        return r;
    }

    @always_inline
    pub fn approx_max(self: Vec<T, N>, rhs: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            return unpack2::<T, N>(sa::max(pack2(self), pack2(rhs)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::max(pack3(self, T::zero()), pack3(rhs, T::zero())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::max(pack4(self), pack4(rhs)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_max(self.e[i], rhs.e[i]);
        }
        return r;
    }

    @always_inline
    pub fn approx_clamp(self: Vec<T, N>, lo: Vec<T, N>, hi: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            return unpack2::<T, N>(sa::clamp(pack2(self), pack2(lo), pack2(hi)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::clamp(pack3(self, T::zero()), pack3(lo, T::zero()), pack3(hi, T::zero())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::clamp(pack4(self), pack4(lo), pack4(hi)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_max(scalar_min(self.e[i], hi.e[i]), lo.e[i]);
        }
        return r;
    }
}

/// Dispatch interface for FMA-contracted [`mul_add`], [`mul_sub`], and [`mix`].
pub interface ApproxFma<S: Float>: Copy {
    /// Computes `self * b + c` per component with target-dependent FMA contraction.
    fn approx_mul_add(self: Self, b: Self, c: Self) Self;
    /// Computes `self * b - c` per component with target-dependent FMS contraction.
    fn approx_mul_sub(self: Self, b: Self, c: Self) Self;
    /// Linearly blends `self` toward `y` by scalar factor `a` via `mul_add(a, y - self, self)`.
    fn approx_mix(self: Self, y: Self, a: S) Self;
}

/// Computes `a * b + c` per component using hardware FMA when available or separate multiply-add.
///
/// Note: contraction and rounding depend on the target ISA and CPU features.
@always_inline
pub fn mul_add<S: Float, G: ApproxFma<S>>(a: G, b: G, c: G) G {
    return a.approx_mul_add(b, c);
}

/// Computes `a * b - c` per component using hardware FMS when available or separate multiply-subtract.
///
/// Note: contraction and rounding depend on the target ISA and CPU features.
@always_inline
pub fn mul_sub<S: Float, G: ApproxFma<S>>(a: G, b: G, c: G) G {
    return a.approx_mul_sub(b, c);
}

/// Linearly interpolates `x` toward `y` by `a` using FMA-contracted `mul_add(a, y - x, x)`.
///
/// Note: contraction and endpoint rounding at `a == 1` depend on the target ISA.
@always_inline
pub fn mix<S: Float, G: ApproxFma<S>>(x: G, y: G, a: S) G {
    return x.approx_mix(y, a);
}

extend f32 as ApproxFma<f32> {
    @always_inline
    pub fn approx_mul_add(self: f32, b: f32, c: f32) f32 {
        return scalar_mul_add(self, b, c);
    }
    @always_inline
    pub fn approx_mul_sub(self: f32, b: f32, c: f32) f32 {
        return scalar_mul_sub(self, b, c);
    }
    @always_inline
    pub fn approx_mix(self: f32, y: f32, a: f32) f32 {
        return scalar_mul_add(a, y - self, self);
    }
}

extend f64 as ApproxFma<f64> {
    @always_inline
    pub fn approx_mul_add(self: f64, b: f64, c: f64) f64 {
        return scalar_mul_add(self, b, c);
    }
    @always_inline
    pub fn approx_mul_sub(self: f64, b: f64, c: f64) f64 {
        return scalar_mul_sub(self, b, c);
    }
    @always_inline
    pub fn approx_mix(self: f64, y: f64, a: f64) f64 {
        return scalar_mul_add(a, y - self, self);
    }
}

extend<T: SimdFloat + Float, const N: usize> Vec<T, N> as ApproxFma<T> {
    @always_inline
    pub fn approx_mul_add(self: Vec<T, N>, b: Vec<T, N>, c: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            return unpack2::<T, N>(sa::mul_add(pack2(self), pack2(b), pack2(c)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::mul_add(pack3(self, T::zero()), pack3(b, T::zero()), pack3(c, T::zero())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::mul_add(pack4(self), pack4(b), pack4(c)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_mul_add(self.e[i], b.e[i], c.e[i]);
        }
        return r;
    }

    @always_inline
    pub fn approx_mul_sub(self: Vec<T, N>, b: Vec<T, N>, c: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            return unpack2::<T, N>(sa::mul_sub(pack2(self), pack2(b), pack2(c)));
        }
        if N == 3 {
            return unpack3::<T, N>(sa::mul_sub(pack3(self, T::zero()), pack3(b, T::zero()), pack3(c, T::zero())));
        }
        if N == 4 {
            return unpack4::<T, N>(sa::mul_sub(pack4(self), pack4(b), pack4(c)));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_mul_sub(self.e[i], b.e[i], c.e[i]);
        }
        return r;
    }

    @always_inline
    pub fn approx_mix(self: Vec<T, N>, y: Vec<T, N>, a: T) Vec<T, N> {
        if N == 2 {
            let sx = pack2(self);
            return unpack2::<T, N>(sa::mul_add(Simd::<T, 2>::splat(a), pack2(y) - sx, sx));
        }
        if N == 3 {
            let sx = pack3(self, T::zero());
            return unpack3::<T, N>(sa::mul_add(Simd::<T, 4>::splat(a), pack3(y, T::zero()) - sx, sx));
        }
        if N == 4 {
            let sx = pack4(self);
            return unpack4::<T, N>(sa::mul_add(Simd::<T, 4>::splat(a), pack4(y) - sx, sx));
        }
        let mut r = self;
        for i in 0..N {
            r.e[i] = scalar_mul_add(a, y.e[i] - self.e[i], self.e[i]);
        }
        return r;
    }
}

/// Dispatch interface for FMA-contracted [`dot`] products on vectors and quaternions.
pub interface ApproxDot<T: Float>: Copy {
    /// Computes the inner product of `self` and `rhs` using FMA contraction.
    fn approx_dot(self: Self, rhs: Self) T;
}

/// Computes the dot product of `a` and `b` using FMA-contracted multiply-add chains.
///
/// Note: contraction and reduction order depend on the target ISA and CPU features.
@always_inline
pub fn dot<T: Float, G: ApproxDot<T>>(a: G, b: G) T {
    return a.approx_dot(b);
}

extend<T: SimdFloat + Float, const N: usize> Vec<T, N> as ApproxDot<T> {
    @always_inline
    pub fn approx_dot(self: Vec<T, N>, rhs: Vec<T, N>) T {
        if N == 1 {
            return self.e[0] * rhs.e[0];
        }
        if N == 2 {
            return scalar_mul_add(self.e[0], rhs.e[0], self.e[1] * rhs.e[1]);
        }
        if N == 3 {
            let s = scalar_mul_add(self.e[0], rhs.e[0], self.e[1] * rhs.e[1]);
            return scalar_mul_add(self.e[2], rhs.e[2], s);
        }
        if N == 4 {
            let p = pack4(self) * pack4(rhs);
            return sa::reduce_add(p);
        }
        let mut s = self.e[0] * rhs.e[0];
        for i in 1..N {
            s = scalar_mul_add(self.e[i], rhs.e[i], s);
        }
        return s;
    }
}

extend<T: SimdFloat + Float> Quat<T> as ApproxDot<T> {
    @always_inline
    pub fn approx_dot(self: Quat<T>, rhs: Quat<T>) T {
        return sa::reduce_add(pack_quat(self) * pack_quat(rhs));
    }
}

/// Reflects incident vector `i` across unit normal `n` via FMA-contracted `mul_add(n, -2 * dot(n, i), i)`.
///
/// Note: contraction and rounding depend on the target ISA and CPU features.
@always_inline
pub fn reflect<T: SimdFloat + Float, const N: usize>(i: Vec<T, N>, n: Vec<T, N>) Vec<T, N> {
    let k = -(dot(n, i) * T::from_i64(2));
    if N == 2 {
        return unpack2::<T, N>(sa::mul_add(pack2(n), Simd::<T, 2>::splat(k), pack2(i)));
    }
    if N == 3 {
        return unpack3::<T, N>(sa::mul_add(pack3(n, T::zero()), Simd::<T, 4>::splat(k), pack3(i, T::zero())));
    }
    if N == 4 {
        return unpack4::<T, N>(sa::mul_add(pack4(n), Simd::<T, 4>::splat(k), pack4(i)));
    }
    let mut r = i;
    for j in 0..N {
        r.e[j] = scalar_mul_add(n.e[j], k, i.e[j]);
    }
    return r;
}

/// Dispatch interface for approximate unit-length normalization via [`inversesqrt`].
pub interface ApproxNormalize: Copy {
    /// Scales `self` to approximate unit length using `rsqrt_nr`.
    fn approx_normalize(self: Self) Self;
}

/// Scales `x` to approximate unit length using `rsqrt_nr` (~16–23 bits on `f32`, ~16 bits on `f64`).
///
/// Note: zero or non-finite inputs produce target-defined results without trapping (quaternions do not
/// clamp zero to identity).
@always_inline
pub fn normalize<G: ApproxNormalize>(x: G) G {
    return x.approx_normalize();
}

extend<T: SimdFloat + Float, const N: usize> Vec<T, N> as ApproxNormalize {
    @always_inline
    pub fn approx_normalize(self: Vec<T, N>) Vec<T, N> {
        if N == 2 {
            let s = pack2_4(self, T::zero());
            let len2 = sa::reduce_add(s * s);
            return unpack2_4::<T, N>(s * rsqrt_nr_splat4(len2));
        }
        if N == 3 {
            let s = pack3(self, T::zero());
            let len2 = sa::reduce_add(s * s);
            return unpack3::<T, N>(s * rsqrt_nr_splat4(len2));
        }
        if N == 4 {
            let s = pack4(self);
            let len2 = sa::reduce_add(s * s);
            return unpack4::<T, N>(s * rsqrt_nr_splat4(len2));
        }
        let inv = scalar_rsqrt_nr(dot(self, self));
        let mut r = self;
        for i in 0..N {
            r.e[i] = self.e[i] * inv;
        }
        return r;
    }
}

extend<T: SimdFloat + Float> Quat<T> as ApproxNormalize {
    @always_inline
    pub fn approx_normalize(self: Quat<T>) Quat<T> {
        let s = pack_quat(self);
        let len2 = sa::reduce_add(s * s);
        return unpack_quat(s * rsqrt_nr_splat4(len2));
    }
}

extend<T: SimdFloat + Float> DualQuat<T> as ApproxNormalize {
    @always_inline
    pub fn approx_normalize(self: DualQuat<T>) DualQuat<T> {
        let sr = pack_quat(self.real);
        let sd = pack_quat(self.dual);
        let inv = rsqrt_nr_splat4(sa::reduce_add(sr * sr));
        return DualQuat::<T> { real: unpack_quat(sr * inv), dual: unpack_quat(sd * inv) };
    }
}

/// Returns an approximate unit-length copy of `v` scaled by `rsqrt_nr(v.length2())`.
///
/// Note: inherits `rsqrt_nr` precision (~16–23 bits on `f32`, ~16 bits on `f64`); zero vectors produce
/// target-defined non-finite values without trapping.
pub fn normalized<T: LargeElem + SimdFloat + Float>(v: &LargeVec<T>) LargeVec<T> {
    let inv = scalar_rsqrt_nr(v.length2());
    return v * inv;
}

/// Dispatch interface for FMA-contracted [`mul`] on matrices, vectors, quaternions, and dual quaternions.
pub interface ApproxMul<Rhs>: Copy {
    /// Result type of the product.
    type Output;
    /// Multiplies `self` by `rhs` using FMA-contracted multiply-add chains.
    fn approx_mul(self: Self, rhs: Rhs) Self::Output;
}

/// Multiplies `a` and `b` (`Mat4 * Mat4`, `Mat4 * Vec4`, `Quat * Quat`, `Quat * Vec3`, `DualQuat * DualQuat`)
/// using FMA-contracted chains.
///
/// Note: contraction and rounding depend on the target ISA and CPU features.
@always_inline
pub fn mul<L: ApproxMul<R>, R>(a: L, b: R) L::Output {
    return a.approx_mul(b);
}

extend<T: SimdFloat + Float> Mat<T, 4, 4> as ApproxMul<Vec<T, 4>> {
    type Output = Vec<T, 4>;

    @always_inline
    pub fn approx_mul(self: Mat<T, 4, 4>, rhs: Vec<T, 4>) Vec<T, 4> {
        let c0 = pack4(self.c[0]);
        let c1 = pack4(self.c[1]);
        let c2 = pack4(self.c[2]);
        let c3 = pack4(self.c[3]);
        let mut acc = c0 * Simd::<T, 4>::splat(rhs.e[0]);
        acc = sa::mul_add(c1, Simd::<T, 4>::splat(rhs.e[1]), acc);
        acc = sa::mul_add(c2, Simd::<T, 4>::splat(rhs.e[2]), acc);
        acc = sa::mul_add(c3, Simd::<T, 4>::splat(rhs.e[3]), acc);
        return unpack4::<T, 4>(acc);
    }
}

extend<T: SimdFloat + Float> Mat<T, 4, 4> as ApproxMul<Mat<T, 4, 4>> {
    type Output = Mat<T, 4, 4>;

    @always_inline
    pub fn approx_mul(self: Mat<T, 4, 4>, rhs: Mat<T, 4, 4>) Mat<T, 4, 4> {
        let a0 = pack4(self.c[0]);
        let a1 = pack4(self.c[1]);
        let a2 = pack4(self.c[2]);
        let a3 = pack4(self.c[3]);
        let mut out = Mat::<T, 4, 4>::zero();
        for j in 0..4 {
            let b = rhs.c[j];
            let mut acc = a0 * Simd::<T, 4>::splat(b.e[0]);
            acc = sa::mul_add(a1, Simd::<T, 4>::splat(b.e[1]), acc);
            acc = sa::mul_add(a2, Simd::<T, 4>::splat(b.e[2]), acc);
            acc = sa::mul_add(a3, Simd::<T, 4>::splat(b.e[3]), acc);
            out.c[j] = unpack4::<T, 4>(acc);
        }
        return out;
    }
}

extend<T: SimdFloat + Float> Quat<T> as ApproxMul<Quat<T>> {
    type Output = Quat<T>;

    @always_inline
    pub fn approx_mul(self: Quat<T>, rhs: Quat<T>) Quat<T> {
        let (ax, ay, az, aw) = (self.x, self.y, self.z, self.w);
        let (bx, by, bz, bw) = (rhs.x, rhs.y, rhs.z, rhs.w);
        let p0 = Simd::<T, 4>::splat(aw) * pack_quat(rhs);
        let p1 = sa::mul_add(
            Simd::<T, 4>::from_array([ax, ay, az, -ax]),
            Simd::<T, 4>::from_array([bw, bw, bw, bx]),
            p0,
        );
        let p2 = sa::mul_add(
            Simd::<T, 4>::from_array([ay, az, ax, -ay]),
            Simd::<T, 4>::from_array([bz, bx, by, by]),
            p1,
        );
        let p3 = sa::mul_add(
            Simd::<T, 4>::from_array([-az, -ax, -ay, -az]),
            Simd::<T, 4>::from_array([by, bz, bx, bz]),
            p2,
        );
        return unpack_quat(p3);
    }
}

extend<T: SimdFloat + Float> Quat<T> as ApproxMul<Vec<T, 3>> {
    type Output = Vec<T, 3>;

    @always_inline
    pub fn approx_mul(self: Quat<T>, v: Vec<T, 3>) Vec<T, 3> {
        let (qx, qy, qz, qw) = (self.x, self.y, self.z, self.w);
        let (vx, vy, vz) = (v.e[0], v.e[1], v.e[2]);
        let q_yzx = Simd::<T, 4>::from_array([qy, qz, qx, T::zero()]);
        let q_zxy = Simd::<T, 4>::from_array([qz, qx, qy, T::zero()]);
        let v_zxy = Simd::<T, 4>::from_array([vz, vx, vy, T::zero()]);
        let v_yzx = Simd::<T, 4>::from_array([vy, vz, vx, T::zero()]);
        let t = sa::mul_sub(q_yzx, v_zxy, q_zxy * v_yzx);
        let tx = t.extract::<0>();
        let ty = t.extract::<1>();
        let tz = t.extract::<2>();
        let t_zxy = Simd::<T, 4>::from_array([tz, tx, ty, T::zero()]);
        let t_yzx = Simd::<T, 4>::from_array([ty, tz, tx, T::zero()]);
        let uuv = sa::mul_sub(q_yzx, t_zxy, q_zxy * t_yzx);
        let vv = Simd::<T, 4>::from_array([vx, vy, vz, T::zero()]);
        let res = sa::mul_add(Simd::<T, 4>::splat(T::from_i64(2)), sa::mul_add(Simd::<T, 4>::splat(qw), t, uuv), vv);
        return Vec::<T, 3>::new(res.extract::<0>(), res.extract::<1>(), res.extract::<2>());
    }
}

extend<T: SimdFloat + Float> DualQuat<T> as ApproxMul<DualQuat<T>> {
    type Output = DualQuat<T>;

    @always_inline
    pub fn approx_mul(self: DualQuat<T>, rhs: DualQuat<T>) DualQuat<T> {
        let r = mul(self.real, rhs.real);
        let d0 = mul(self.real, rhs.dual);
        let d1 = mul(self.dual, rhs.real);
        return DualQuat::<T> { real: r, dual: unpack_quat(pack_quat(d0) + pack_quat(d1)) };
    }
}

/// Shortest-arc normalized linear interpolation between unit quaternions `x` and `y` at `a`.
///
/// Follows the exact great-circle path with exact endpoints and `rsqrt_nr` normalization, trading
/// constant angular speed for minimal cost (no `acos` or `sin`).
@always_inline
pub fn nlerp<T: SimdFloat + Float>(x: Quat<T>, y: Quat<T>, a: T) Quat<T> {
    let sx = pack_quat(x);
    let sy = pack_quat(y);
    let d = sa::reduce_add(sx * sy);
    let z = if d.less(T::zero()) {
        -sy
    } else {
        sy
    };
    let blended = sa::mul_add(Simd::<T, 4>::splat(a), z - sx, sx);
    let inv = rsqrt_nr_splat4(sa::reduce_add(blended * blended));
    return unpack_quat(blended * inv);
}

/// Fast shortest-arc approximate spherical linear interpolation between unit quaternions `x` and `y` at `a`.
///
/// Applies a quintic counter-warp to `a` before shortest-arc normalized linear interpolation with `rsqrt_nr`,
/// avoiding `acos` and `sin` while keeping angular error below `4e-4` radians over `[0, pi]` for unit inputs.
@always_inline
pub fn slerp<T: SimdFloat + Float>(x: Quat<T>, y: Quat<T>, a: T) Quat<T> {
    let sx = pack_quat(x);
    let sy = pack_quat(y);
    let d = sa::reduce_add(sx * sy);
    let neg = d.less(T::zero());
    let z = if neg {
        -sy
    } else {
        sy
    };
    let ca = if neg {
        -d
    } else {
        d
    };
    // Blow/Kavan-Zara quintic counter-warp: keeps angular error below 4e-4 rad over [0, pi].
    let s = a - T::from_f64(0.5);
    let s2 = s * s;
    let ka = ca * (ca * (ca * T::from_f64(-1.43519) + T::from_f64(3.55645)) + T::from_f64(-3.2452)) + T::from_f64(
        1.0904,
    );
    let kb = ca * (ca * T::from_f64(0.215638) + T::from_f64(-1.06021)) + T::from_f64(0.848013);
    let a_warp = s * (s2 - T::from_f64(0.25)) * (ka * s2 + kb) + a;
    let blended = sa::mul_add(Simd::<T, 4>::splat(a_warp), z - sx, sx);
    let inv = rsqrt_nr_splat4(sa::reduce_add(blended * blended));
    return unpack_quat(blended * inv);
}

/// Computes fast `sin(x)` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`) for `|x| <= 2^13` (`f32`) / `|x| <= 2^24` (`f64`).
@always_inline
pub fn sin<T: sml::Lane + Float, const N: usize>(x: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::sin(pack2(x)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::sin(pack3(x, T::zero())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::sin(pack4(x)));
    }
    let mut r = x;
    let mut i: usize = 0;
    while i + 4 <= N {
        let v = smf::sin(Simd::<T, 4>::from_array([x.e[i], x.e[i + 1], x.e[i + 2], x.e[i + 3]]));
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::sin(Simd::<T, 2>::splat(x.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}

/// Computes fast `cos(x)` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`) for `|x| <= 2^13` (`f32`) / `|x| <= 2^24` (`f64`).
@always_inline
pub fn cos<T: sml::Lane + Float, const N: usize>(x: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::cos(pack2(x)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::cos(pack3(x, T::zero())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::cos(pack4(x)));
    }
    let mut r = x;
    let mut i: usize = 0;
    while i + 4 <= N {
        let v = smf::cos(Simd::<T, 4>::from_array([x.e[i], x.e[i + 1], x.e[i + 2], x.e[i + 3]]));
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::cos(Simd::<T, 2>::splat(x.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}

/// Computes fast `tan(x)` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`) for `|x| <= 2^13` (`f32`) / `|x| <= 2^24` (`f64`).
@always_inline
pub fn tan<T: sml::Lane + Float, const N: usize>(x: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::tan(pack2(x)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::tan(pack3(x, T::zero())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::tan(pack4(x)));
    }
    let mut r = x;
    let mut i: usize = 0;
    while i + 4 <= N {
        let v = smf::tan(Simd::<T, 4>::from_array([x.e[i], x.e[i + 1], x.e[i + 2], x.e[i + 3]]));
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::tan(Simd::<T, 2>::splat(x.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}

/// Computes fast `e^x` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`); subnormal results flush to `0.0`.
@always_inline
pub fn exp<T: sml::Lane + Float, const N: usize>(x: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::exp(pack2(x)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::exp(pack3(x, T::zero())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::exp(pack4(x)));
    }
    let mut r = x;
    let mut i: usize = 0;
    while i + 4 <= N {
        let v = smf::exp(Simd::<T, 4>::from_array([x.e[i], x.e[i + 1], x.e[i + 2], x.e[i + 3]]));
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::exp(Simd::<T, 2>::splat(x.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}

/// Computes fast `2^x` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`); subnormal results flush to `0.0`.
@always_inline
pub fn exp2<T: sml::Lane + Float, const N: usize>(x: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::exp2(pack2(x)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::exp2(pack3(x, T::zero())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::exp2(pack4(x)));
    }
    let mut r = x;
    let mut i: usize = 0;
    while i + 4 <= N {
        let v = smf::exp2(Simd::<T, 4>::from_array([x.e[i], x.e[i + 1], x.e[i + 2], x.e[i + 3]]));
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::exp2(Simd::<T, 2>::splat(x.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}

/// Computes fast natural logarithm `ln(x)` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`); subnormal inputs flush to `0.0`.
@always_inline
pub fn log<T: sml::Lane + Float, const N: usize>(x: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::log(pack2(x)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::log(pack3(x, T::one())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::log(pack4(x)));
    }
    let mut r = x;
    let mut i: usize = 0;
    while i + 4 <= N {
        let v = smf::log(Simd::<T, 4>::from_array([x.e[i], x.e[i + 1], x.e[i + 2], x.e[i + 3]]));
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::log(Simd::<T, 2>::splat(x.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}

/// Computes fast base-2 logarithm `log2(x)` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`); subnormal inputs flush to `0.0`.
@always_inline
pub fn log2<T: sml::Lane + Float, const N: usize>(x: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::log2(pack2(x)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::log2(pack3(x, T::one())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::log2(pack4(x)));
    }
    let mut r = x;
    let mut i: usize = 0;
    while i + 4 <= N {
        let v = smf::log2(Simd::<T, 4>::from_array([x.e[i], x.e[i + 1], x.e[i + 2], x.e[i + 3]]));
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::log2(Simd::<T, 2>::splat(x.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}

/// Computes fast `base^exponent` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`) with C Annex F special values.
@always_inline
pub fn pow<T: sml::Lane + Float, const N: usize>(base: Vec<T, N>, exponent: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::pow(pack2(base), pack2(exponent)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::pow(pack3(base, T::one()), pack3(exponent, T::one())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::pow(pack4(base), pack4(exponent)));
    }
    let mut r = base;
    let mut i: usize = 0;
    while i + 4 <= N {
        let b = Simd::<T, 4>::from_array([base.e[i], base.e[i + 1], base.e[i + 2], base.e[i + 3]]);
        let e = Simd::<T, 4>::from_array([exponent.e[i], exponent.e[i + 1], exponent.e[i + 2], exponent.e[i + 3]]);
        let v = smf::pow(b, e);
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::pow(Simd::<T, 2>::splat(base.e[i]), Simd::<T, 2>::splat(exponent.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}

/// Computes fast four-quadrant `atan2(y, x)` in `[-pi, pi]` per component on `Vec<T, N>` via `std::simd::math::fast`.
///
/// Note: relative error `<= 2^-11` (`f32`) or `<= 2^-22` (`f64`).
@always_inline
pub fn atan2<T: sml::Lane + Float, const N: usize>(y: Vec<T, N>, x: Vec<T, N>) Vec<T, N> {
    if N == 2 {
        return unpack2::<T, N>(smf::atan2(pack2(y), pack2(x)));
    }
    if N == 3 {
        return unpack3::<T, N>(smf::atan2(pack3(y, T::zero()), pack3(x, T::one())));
    }
    if N == 4 {
        return unpack4::<T, N>(smf::atan2(pack4(y), pack4(x)));
    }
    let mut r = y;
    let mut i: usize = 0;
    while i + 4 <= N {
        let yv = Simd::<T, 4>::from_array([y.e[i], y.e[i + 1], y.e[i + 2], y.e[i + 3]]);
        let xv = Simd::<T, 4>::from_array([x.e[i], x.e[i + 1], x.e[i + 2], x.e[i + 3]]);
        let v = smf::atan2(yv, xv);
        r.e[i] = v.extract::<0>();
        r.e[i + 1] = v.extract::<1>();
        r.e[i + 2] = v.extract::<2>();
        r.e[i + 3] = v.extract::<3>();
        i += 4;
    }
    while i < N {
        r.e[i] = smf::atan2(Simd::<T, 2>::splat(y.e[i]), Simd::<T, 2>::splat(x.e[i])).extract::<0>();
        i += 1;
    }
    return r;
}
