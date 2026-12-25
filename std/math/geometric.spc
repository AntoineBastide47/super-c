// Geometric operations on float scalars and vectors: dot, length, distance, cross, normalize,
// faceforward, reflect, refract, norms, vector angles, triangle normal, projection, orthonormalization,
// and spherical/polar coordinates.
// Polymorphic operations (`dot`, `length`, `normalize`, `cross`, `refract`, `length2`, `proj`)
// dispatch through interfaces shared with quaternions where applicable.
import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
import std::math::common as *;

/// Dispatch interface for [`dot`] and [`length`] (implemented by float scalars, vectors, and quaternions).
pub interface Dot<T: Float>: Copy {
    /// Computes the inner product of `self` and `y`.
    fn dot(self: Self, y: Self) T;
    /// Computes the Euclidean norm `sqrt(self.dot(self))`.
    fn length(self: Self) T {
        return self.dot(self).sqrt();
    }
}

/// Computes the dot product of `x` and `y` (`vec4` sums in pairs `(x0*y0 + x1*y1) + (x2*y2 + x3*y3)`).
pub fn dot<T: Float, G: Dot<T>>(x: G, y: G) T {
    return x.dot(y);
}

/// Computes the Euclidean length (`sqrt(dot(x, x))` for vectors; `x >= 0 ? x : -x` for scalars).
pub fn length<T: Float, G: Dot<T>>(x: G) T {
    return x.length();
}

/// Computes the Euclidean distance `length(p1 - p0)`.
pub fn distance<T: Float, G: Gen<T> + Dot<T>>(p0: G, p1: G) T {
    let mut d = p1;
    for i in 0..G::len() {
        d.put(i, p1.at(i) - p0.at(i));
    }
    return d.length();
}

/// Dispatch interface for [`normalize`] (implemented by float vectors, quaternions, and dual quaternions).
pub interface Normalize: Copy {
    /// Scales `self` to unit length.
    fn normalize(self: Self) Self;
}

/// Returns the unit-length direction `x * (1 / sqrt(dot(x, x)))` (zero vectors produce NaNs).
pub fn normalize<G: Normalize>(x: G) G {
    return x.normalize();
}

/// Dispatch interface for [`cross`] (implemented by 3D float vectors and quaternions).
pub interface Cross: Copy {
    /// Computes the 3D cross product (or Hamilton product for quaternions).
    fn cross(self: Self, y: Self) Self;
}

/// Computes the 3D vector cross product (or Hamilton product for quaternions).
pub fn cross<G: Cross>(x: G, y: G) G {
    return x.cross(y);
}

/// Returns `n` when `dot(nref, i) < 0`, otherwise `-n` (computed as `0 - n` for `N >= 3`).
pub fn faceforward<T: Float, G: Gen<T> + Dot<T>>(n: G, i: G, nref: G) G {
    if nref.dot(i).less(T::zero()) {
        return n;
    }
    let mut r = n;
    for k in 0..G::len() {
        r.put(
            k,
            if G::len() >= 3 {
                T::zero() - n.at(k)
            } else {
                -n.at(k)
            },
        );
    }
    return r;
}

/// Reflects incident direction `i` across unit normal `n` (`i - n * dot(n, i) * 2`).
pub fn reflect<T: Float, G: Gen<T> + Dot<T>>(i: G, n: G) G {
    let d = n.dot(i);
    let mut r = i;
    for k in 0..G::len() {
        r.put(k, i.at(k) - n.at(k) * d * T::from_i64(2));
    }
    return r;
}

/// Dispatch interface for [`refract`] (implemented by float scalars and vectors).
pub interface Refract<T: Float>: Copy {
    /// Refracts `self` across normal `n` with index-of-refraction ratio `eta`.
    fn refract(self: Self, n: Self, eta: T) Self;
}

/// Refracts incident direction `i` across normal `n` with index ratio `eta`.
///
/// Note: on total internal reflection (`k < 0` or NaN), vectors return zero and scalars return NaN.
pub fn refract<T: Float, G: Refract<T>>(i: G, n: G, eta: T) G {
    return i.refract(n, eta);
}

/// Dispatch interface for [`length2`] and [`distance2`] (implemented by float scalars, vectors, and quaternions).
pub interface Length2<T: Float>: Copy {
    /// Returns the squared norm of `self`.
    fn length2(self: Self) T;
    /// Returns the squared distance from `self` to `p1`.
    fn distance2(self: Self, p1: Self) T;
}

/// Returns the squared length `dot(x, x)` (`x * x` for scalars).
pub fn length2<T: Float, G: Length2<T>>(x: G) T {
    return x.length2();
}

/// Returns the squared distance `length2(p1 - p0)`.
pub fn distance2<T: Float, G: Length2<T>>(p0: G, p1: G) T {
    return p0.distance2(p1);
}

/// Computes the L1 (Manhattan) norm `|v.x| + |v.y| + |v.z|`.
pub fn l1_norm<T: Float>(v: Vec<T, 3>) T {
    return abs(v.e[0]) + abs(v.e[1]) + abs(v.e[2]);
}

/// Computes the L1 distance `l1_norm(b - a)`.
pub fn l1_norm_between<T: Float>(a: Vec<T, 3>, b: Vec<T, 3>) T {
    return l1_norm(b - a);
}

/// Computes the L2 (Euclidean) norm `length(v)`.
pub fn l2_norm<T: Float>(v: Vec<T, 3>) T {
    return v.length();
}

/// Computes the L2 distance `length(b - a)`.
pub fn l2_norm_between<T: Float>(a: Vec<T, 3>, b: Vec<T, 3>) T {
    return (b - a).length();
}

/// Computes the L-`depth` norm `(|v.x|^d + |v.y|^d + |v.z|^d)^(1/d)` (`depth == 0` yields infinity).
pub fn lx_norm<T: Float>(v: Vec<T, 3>, depth: u32) T {
    let d = T::from_u64(depth);
    return (abs(v.e[0]).pow(d) + abs(v.e[1]).pow(d) + abs(v.e[2]).pow(d)).pow(T::one() / d);
}

/// Computes the L-`depth` distance `lx_norm(b - a, depth)`.
pub fn lx_norm_between<T: Float>(a: Vec<T, 3>, b: Vec<T, 3>, depth: u32) T {
    return lx_norm(b - a, depth);
}

/// Computes the Chebyshev (max) norm `max(|v.x|, |v.y|, |v.z|)`.
pub fn lmax_norm<T: Float>(v: Vec<T, 3>) T {
    return max(max(abs(v.e[0]), abs(v.e[1])), abs(v.e[2]));
}

/// Computes the Chebyshev distance `lmax_norm(b - a)`.
pub fn lmax_norm_between<T: Float>(a: Vec<T, 3>, b: Vec<T, 3>) T {
    return lmax_norm(b - a);
}

/// Returns the unsigned angle in `[0, pi]` radians between unit vectors `x` and `y`.
pub fn vector_angle<T: Float, G: Gen<T> + Dot<T>>(x: G, y: G) T {
    return clamp(x.dot(y), T::from_i64(-1), T::one()).acos();
}

/// Returns the signed angle in `[-pi, pi]` radians between unit 2D vectors `x` and `y`.
pub fn oriented_angle<T: Float>(x: Vec<T, 2>, y: Vec<T, 2>) T {
    let a = vector_angle(x, y);
    if (x.e[0] * y.e[1] - y.e[0] * x.e[1]).greater(T::zero()) {
        return a;
    }
    return -a;
}

/// Returns the signed angle between unit 3D vectors `x` and `y` oriented by `reference`.
pub fn oriented_angle_3d<T: Float>(x: Vec<T, 3>, y: Vec<T, 3>, reference: Vec<T, 3>) T {
    let a = vector_angle(x, y);
    if reference.dot(x.cross(y)).less(T::zero()) {
        return -a;
    }
    return a;
}

/// Computes the unit normal `normalize(cross(p1 - p2, p1 - p3))` of triangle `(p1, p2, p3)`.
pub fn triangle_normal<T: Float>(p1: Vec<T, 3>, p2: Vec<T, 3>, p3: Vec<T, 3>) Vec<T, 3> {
    return (p1 - p2).cross(p1 - p3).normalize();
}

/// Dispatch interface for [`proj`] and [`perp`] (implemented by float scalars and vectors).
pub interface Proj: Copy {
    /// Projects `self` onto `normal`.
    fn proj(self: Self, normal: Self) Self;
    /// Returns the component of `self` orthogonal to `normal`.
    fn perp(self: Self, normal: Self) Self;
}

/// Projects `x` onto `normal` (`dot(x, normal) / dot(normal, normal) * normal`; zero `normal` gives NaNs).
pub fn proj<G: Proj>(x: G, normal: G) G {
    return x.proj(normal);
}

/// Returns the component of `x` perpendicular to `normal` (`x - proj(x, normal)`).
pub fn perp<G: Proj>(x: G, normal: G) G {
    return x.perp(normal);
}

/// Orthonormalizes the columns of 3x3 matrix `m` via Gram-Schmidt starting at column 0.
pub fn orthonormalize<T: Float>(m: Mat<T, 3, 3>) Mat<T, 3, 3> {
    let mut r = m;
    r.c[0] = r.c[0].normalize();
    r.c[1] = (r.c[1] - r.c[0] * r.c[0].dot(r.c[1])).normalize();
    let d1 = r.c[1].dot(r.c[2]);
    let d0 = r.c[0].dot(r.c[2]);
    r.c[2] = (r.c[2] - (r.c[0] * d0 + r.c[1] * d1)).normalize();
    return r;
}

/// Returns `x` made orthogonal to unit vector `y` and normalized (`normalize(x - y * dot(y, x))`).
pub fn orthonormalize_vec<T: Float>(x: Vec<T, 3>, y: Vec<T, 3>) Vec<T, 3> {
    return (x - y * y.dot(x)).normalize();
}

/// Converts 3D direction `v` into `(latitude, longitude, xz_distance)` (zero `v` gives NaNs).
pub fn polar<T: Float>(v: Vec<T, 3>) Vec<T, 3> {
    let t = v / v.length();
    let xz = (t.e[0] * t.e[0] + t.e[2] * t.e[2]).sqrt();
    return Vec::<T, 3>::new(t.e[1].asin(), t.e[0].atan2(t.e[2]), xz);
}

/// Converts `(latitude, longitude)` in radians into a unit 3D direction vector.
pub fn euclidean<T: Float>(p: Vec<T, 2>) Vec<T, 3> {
    let cos_lat = p.e[0].cos();
    return Vec::<T, 3>::new(cos_lat * p.e[1].sin(), p.e[0].sin(), cos_lat * p.e[1].cos());
}

extend<T: Float, const N: usize> Vec<T, N> as Dot<T> {
    pub fn dot(self: Vec<T, N>, y: Vec<T, N>) T {
        let p = self * y;
        if N == 4 {
            return p.at(0) + p.at(1) + (p.at(2) + p.at(3));
        }
        let mut s = p.e[0];
        for i in 1..N {
            s = s + p.e[i];
        }
        return s;
    }
}

extend<T: Float> T as Dot<T> {
    pub fn dot(self: T, y: T) T {
        return self * y;
    }
    pub fn length(self: T) T {
        if self.greater_equal(T::zero()) {
            return self;
        }
        return -self;
    }
}

extend<T: Float, const N: usize> Vec<T, N> as Normalize {
    pub fn normalize(self: Vec<T, N>) Vec<T, N> {
        return self * (T::one() / self.dot(self).sqrt());
    }
}

extend<T: Float> Vec<T, 3> as Cross {
    pub fn cross(self: Vec<T, 3>, y: Vec<T, 3>) Vec<T, 3> {
        let x = self.e;
        return Vec::<T, 3>::new(
            x[1] * y.e[2] - y.e[1] * x[2],
            x[2] * y.e[0] - y.e[2] * x[0],
            x[0] * y.e[1] - y.e[0] * x[1],
        );
    }
}

extend<T: Float, const N: usize> Vec<T, N> as Length2<T> {
    pub fn length2(self: Vec<T, N>) T {
        return self.dot(self);
    }
    pub fn distance2(self: Vec<T, N>, p1: Vec<T, N>) T {
        let d = p1 - self;
        return d.dot(d);
    }
}

extend<T: Float> T as Length2<T> {
    pub fn length2(self: T) T {
        return self * self;
    }
    pub fn distance2(self: T, p1: T) T {
        let d = p1 - self;
        return d * d;
    }
}

extend<T: Float, const N: usize> Vec<T, N> as Proj {
    pub fn proj(self: Vec<T, N>, normal: Vec<T, N>) Vec<T, N> {
        return self.dot(normal) / normal.dot(normal) * normal;
    }
    pub fn perp(self: Vec<T, N>, normal: Vec<T, N>) Vec<T, N> {
        return self - self.proj(normal);
    }
}

extend<T: Float> T as Proj {
    pub fn proj(self: T, normal: T) T {
        return self * normal / (normal * normal) * normal;
    }
    pub fn perp(self: T, normal: T) T {
        return self - self.proj(normal);
    }
}

extend<T: Float, const N: usize> Vec<T, N> as Refract<T> {
    pub fn refract(self: Vec<T, N>, n: Vec<T, N>, eta: T) Vec<T, N> {
        let d = n.dot(self);
        let k = T::one() - eta * eta * (T::one() - d * d);
        if !k.greater_equal(T::zero()) {
            return Vec::<T, N>::zero();
        }
        let s = eta * d + k.sqrt();
        let mut r = self;
        for i in 0..N {
            r.e[i] = eta * self.e[i] - s * n.e[i];
        }
        return r;
    }
}

extend<T: Float> T as Refract<T> {
    pub fn refract(self: T, n: T, eta: T) T {
        let d = n * self;
        let k = T::one() - eta * eta * (T::one() - d * d);
        let keep = if k.greater_equal(T::zero()) {
            T::one()
        } else {
            T::zero()
        };
        return (eta * self - (eta * d + k.sqrt()) * n) * keep;
    }
}

/// Proves self-dot of a finite `vec3` is non-negative and strictly positive when any square is positive.
pub lemma dot_vec3_f32_nonneg(v: Vec<f32, 3>)
    requires v.e[0].is_finite() && v.e[1].is_finite() && v.e[2].is_finite()
    ensures v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2] >= 0.0f32
    ensures v.e[0] * v.e[0] > 0.0f32 || v.e[1] * v.e[1] > 0.0f32 || v.e[2] * v.e[2] > 0.0f32 ==> v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2] > 0.0f32
{}

/// Proves self-dot of a finite `dvec3` is non-negative and strictly positive when any square is positive.
pub lemma dot_vec3_f64_nonneg(v: Vec<f64, 3>)
    requires v.e[0].is_finite() && v.e[1].is_finite() && v.e[2].is_finite()
    ensures v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2] >= 0.0f64
    ensures v.e[0] * v.e[0] > 0.0f64 || v.e[1] * v.e[1] > 0.0f64 || v.e[2] * v.e[2] > 0.0f64 ==> v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2] > 0.0f64
{}

/// Proves normalizing a non-zero finite `vec3` with finite positive squared length yields no NaNs.
pub lemma normalize_vec3_f32_nonzero(v: Vec<f32, 3>)
    requires v.e[0].is_finite() && v.e[1].is_finite() && v.e[2].is_finite()
    requires v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2] > 0.0f32
    requires (v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2]).is_finite()
    ensures !(v.e[0] * (1.0f32 / (v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2]).sqrt())).is_nan()
    ensures !(v.e[1] * (1.0f32 / (v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2]).sqrt())).is_nan()
    ensures !(v.e[2] * (1.0f32 / (v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2]).sqrt())).is_nan()
{}

/// Proves normalizing a non-zero finite `dvec3` with finite positive squared length yields no NaNs.
pub lemma normalize_vec3_f64_nonzero(v: Vec<f64, 3>)
    requires v.e[0].is_finite() && v.e[1].is_finite() && v.e[2].is_finite()
    requires v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2] > 0.0f64
    requires (v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2]).is_finite()
    ensures !(v.e[0] * (1.0f64 / (v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2]).sqrt())).is_nan()
    ensures !(v.e[1] * (1.0f64 / (v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2]).sqrt())).is_nan()
    ensures !(v.e[2] * (1.0f64 / (v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2]).sqrt())).is_nan()
{
    let sq = v.e[0] * v.e[0] + v.e[1] * v.e[1] + v.e[2] * v.e[2];
    let len = sq.sqrt();
    assert(len >= 1.0e-163f64 && len.is_finite());
    let inv = 1.0f64 / len;
    assert(!inv.is_nan() && inv.is_finite());
}
