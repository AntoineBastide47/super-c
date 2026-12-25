// Parametric spline evaluation (`catmull_rom`, `hermite`, `cubic`) at parameter `s`.
// Operates generically over vectors, matrices, quaternions, or dual quaternions supporting `+` and `*`.
import std::math::scalar as *;

/// Evaluates a Catmull-Rom spline passing through `v2` (`s = 0`) and `v3` (`s = 1`), shaped by `v1` and `v4`.
pub fn catmull_rom<T: Scalar, G: Copy + Add<Output = G> + Mul<T, Output = G> + Div<T, Output = G>>(
    v1: G,
    v2: G,
    v3: G,
    v4: G,
    s: T,
) G {
    let s2 = s * s;
    let s3 = s * s * s;
    let f1 = -s3 + T::from_i64(2) * s2 - s;
    let f2 = T::from_i64(3) * s3 - T::from_i64(5) * s2 + T::from_i64(2);
    let f3 = T::from_i64(-3) * s3 + T::from_i64(4) * s2 + s;
    let f4 = s3 - s2;
    return (v1 * f1 + v2 * f2 + v3 * f3 + v4 * f4) / T::from_i64(2);
}

/// Evaluates a cubic Hermite spline from `v1` (tangent `t1`) at `s = 0` to `v2` (tangent `t2`) at `s = 1`.
pub fn hermite<T: Scalar, G: Copy + Add<Output = G> + Mul<T, Output = G>>(v1: G, t1: G, v2: G, t2: G, s: T) G {
    let s2 = s * s;
    let s3 = s * s * s;
    let f1 = T::from_i64(2) * s3 - T::from_i64(3) * s2 + T::one();
    let f2 = T::from_i64(-2) * s3 + T::from_i64(3) * s2;
    let f3 = s3 - T::from_i64(2) * s2 + s;
    let f4 = s3 - s2;
    return v1 * f1 + v2 * f2 + t1 * f3 + t2 * f4;
}

/// Evaluates the cubic polynomial `((v1 * s + v2) * s + v3) * s + v4` by Horner's method.
pub const fn cubic<T: Scalar, G: Copy + Add<Output = G> + Mul<T, Output = G>>(v1: G, v2: G, v3: G, v4: G, s: T) G {
    return ((v1 * s + v2) * s + v3) * s + v4;
}
