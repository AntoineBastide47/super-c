// Extended math utilities not re-exported by `std::math::all`: associated min/max, 32-bit integer helpers,
// small powers, Gaussian density, gradients, handedness, covariance/PCA, QR/RQ factorization, skew-symmetric
// cross matrices, row/column-major builders, mipmap levels, bounds checks, and normalized-axis rotation.
// Multi-value results return tuples: `(left, right)` for decompositions and `(count, values, vectors)` for eigensolvers.

import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
import std::math::quat as *;
import std::math::geometric as *;
import std::math::integer as *;

const FACTORIAL_FACTORS_MAX: i32 = 256;

const SQRT_INT_STEPS_MAX: i32 = 64;

const EIGEN_ITERATIONS_MAX: i32 = 30;

/// Key-value dispatch for [`associated_min`] and [`associated_max`] over scalar and vector combinations.
///
/// Keys compare with `<` and `>`; NaN keys lose each comparison.
pub interface AssociatedMinMax<A>: Copy {
    /// Result type for minimum selection (and [`associated_max4`]).
    type Out;
    /// Result type for 2- and 3-way maximum selection.
    type MaxOut;
    /// Selects the value associated with the smaller of two keys.
    fn associated_min(self: Self, a: A, y: Self, b: A) Self::Out;
    /// Selects the value associated with the smallest of three keys.
    fn associated_min3(self: Self, a: A, y: Self, b: A, z: Self, c: A) Self::Out;
    /// Selects the value associated with the smallest of four keys.
    fn associated_min4(self: Self, a: A, y: Self, b: A, z: Self, c: A, w: Self, d: A) Self::Out;
    /// Selects the value associated with the larger of two keys.
    fn associated_max(self: Self, a: A, y: Self, b: A) Self::MaxOut;
    /// Selects the value associated with the largest of three keys.
    fn associated_max3(self: Self, a: A, y: Self, b: A, z: Self, c: A) Self::MaxOut;
    /// Selects the value associated with the largest of four keys.
    fn associated_max4(self: Self, a: A, y: Self, b: A, z: Self, c: A, w: Self, d: A) Self::Out;
}

/// Returns the value associated with the smaller key (`x < y ? a : b`) per component.
pub fn associated_min<X: AssociatedMinMax<A>, A>(x: X, a: A, y: X, b: A) X::Out {
    return x.associated_min(a, y, b);
}

/// Returns the value associated with the smallest of three keys (`x < y ? (x < z ? a : c) : (y < z ? b : c)`).
pub fn associated_min3<X: AssociatedMinMax<A>, A>(x: X, a: A, y: X, b: A, z: X, c: A) X::Out {
    return x.associated_min3(a, y, b, z, c);
}

/// Returns the value associated with the smallest of four keys by comparing pair minimums per component.
pub fn associated_min4<X: AssociatedMinMax<A>, A>(x: X, a: A, y: X, b: A, z: X, c: A, w: X, d: A) X::Out {
    return x.associated_min4(a, y, b, z, c, w, d);
}

/// Returns the value associated with the larger key (`x > y ? a : b`) per component.
///
/// With vector keys and scalar values, values convert through the key scalar type.
pub fn associated_max<X: AssociatedMinMax<A>, A>(x: X, a: A, y: X, b: A) X::MaxOut {
    return x.associated_max(a, y, b);
}

/// Returns the value associated with the largest of three keys, matching [`associated_max`] conversions.
pub fn associated_max3<X: AssociatedMinMax<A>, A>(x: X, a: A, y: X, b: A, z: X, c: A) X::MaxOut {
    return x.associated_max3(a, y, b, z, c);
}

/// Returns the value associated with the largest of four keys by comparing pair maximums per component.
pub fn associated_max4<X: AssociatedMinMax<A>, A>(x: X, a: A, y: X, b: A, z: X, c: A, w: X, d: A) X::Out {
    return x.associated_max4(a, y, b, z, c, w, d);
}

fn assoc_min2<T: Scalar, V: Copy>(x: T, a: V, y: T, b: V) V {
    if x.less(y) {
        return a;
    }
    return b;
}

fn assoc_min3<T: Scalar, V: Copy>(x: T, a: V, y: T, b: V, z: T, c: V) V {
    if x.less(y) {
        return assoc_min2(x, a, z, c);
    }
    return assoc_min2(y, b, z, c);
}

fn assoc_min4<T: Scalar, V: Copy>(x: T, a: V, y: T, b: V, z: T, c: V, w: T, d: V) V {
    return assoc_min2(min_of(x, y), assoc_min2(x, a, y, b), min_of(z, w), assoc_min2(z, c, w, d));
}

fn assoc_max2<T: Scalar, V: Copy>(x: T, a: V, y: T, b: V) V {
    if x.greater(y) {
        return a;
    }
    return b;
}

fn assoc_max3<T: Scalar, V: Copy>(x: T, a: V, y: T, b: V, z: T, c: V) V {
    if x.greater(y) {
        return assoc_max2(x, a, z, c);
    }
    return assoc_max2(y, b, z, c);
}

fn assoc_max4<T: Scalar, V: Copy>(x: T, a: V, y: T, b: V, z: T, c: V, w: T, d: V) V {
    return assoc_max2(max_of(x, y), assoc_max2(x, a, y, b), max_of(z, w), assoc_max2(z, c, w, d));
}

fn min_of<T: Scalar>(x: T, y: T) T {
    if y.less(x) {
        return y;
    }
    return x;
}

fn max_of<T: Scalar>(x: T, y: T) T {
    if x.less(y) {
        return y;
    }
    return x;
}

/// 32-bit integer types (`i32` and `u32`) accepted by [`pow_int`], [`sqrt_int`], and [`mod_int`].
pub interface PowSqrtMod: Copy {
    /// Raises `self` to non-negative integer power `y`.
    fn pow_int(self: Self, y: u32) Self
        panics if true;
    /// Returns the floor integer square root of `self`.
    fn sqrt_int(self: Self) Self
        panics if false;
    /// Returns the floored/unsigned modulo of `self` by `y`.
    fn mod_int(self: Self, y: Self) Self;
}

/// Raises 32-bit integer `x` to power `y` (`1` at `y == 0`, or `-1` for negative `i32`).
///
/// `u32` products wrap; `i32` overflow traps in checked-overflow profiles.
pub const fn pow_int<X: PowSqrtMod>(x: X, y: u32) X {
    return x.pow_int(y);
}

/// Returns the floor integer square root of `x` (`x <= 1`, including negative `i32`, returns `x`).
pub const fn sqrt_int<X: PowSqrtMod>(x: X) X {
    return x.sqrt_int();
}

/// Returns `((x % y) + y) % y` for `i32` (floored modulo for `y > 0`) or `x - y * (x / y)` for `u32`.
///
/// Division by zero traps; `i32` addition overflow traps in checked-overflow profiles.
pub const fn mod_int<X: PowSqrtMod>(x: X, y: X) X {
    return x.mod_int(y);
}

/// Returns the number of leading zero bits in `x` (`32` for `0`).
pub const fn nlz(x: u32) u32 {
    return x.leading_zeros() as u32;
}

/// Computes `x * (x - 1) * ...` down to the last factor above `1` (`1` for `x <= 1`) per component.
///
/// Caps at 256 factors (huge or infinite floats yield infinity). `i32`/`i64` overflow traps in checked profiles.
pub fn factorial<T: Scalar, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, factorial_of(x.at(i)));
    }
    return r;
}

fn factorial_of<T: Scalar>(x: T) T {
    let one = T::one();
    let mut temp = x;
    let mut result = one;
    let mut factors_left = FACTORIAL_FACTORS_MAX;
    while temp.greater(one) && factors_left > 0 {
        result = result * temp;
        temp = temp - one;
        factors_left -= 1;
    }
    return result;
}

/// Returns `ln(x) / ln(base)` component-wise.
pub fn log_base<T: Float, G: Gen<T>>(x: G, base: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).ln() / base.at(i).ln());
    }
    return r;
}

/// Returns `x * x` component-wise.
pub fn pow2<T: Scalar, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        let v = x.at(i);
        r.put(i, v * v);
    }
    return r;
}

/// Returns `x * x * x` component-wise.
pub fn pow3<T: Scalar, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        let v = x.at(i);
        r.put(i, v * v * v);
    }
    return r;
}

/// Returns `(x * x) * (x * x)` component-wise.
pub fn pow4<T: Scalar, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        let v = x.at(i);
        r.put(i, v * v * (v * v));
    }
    return r;
}

/// Types accepted by [`gauss`]: float scalars and `Vec<T, 2>`.
pub interface Gauss<T: Float>: Copy {
    /// Evaluates the 1D normalized or 2D unnormalized Gaussian at `self`.
    fn gauss(self: Self, expected_value: Self, standard_deviation: Self) T;
}

/// Evaluates the normal density `exp(-(x - mu)^2 / (2 * sd^2)) / (sd * sqrt(2 * pi))` for scalars,
/// or unnormalized `exp(-((x - mu)^2 / (2 * sd^2)).x - ((x - mu)^2 / (2 * sd^2)).y)` for `Vec<T, 2>`.
pub fn gauss<T: Float, G: Gauss<T>>(x: G, expected_value: G, standard_deviation: G) T {
    return x.gauss(expected_value, standard_deviation);
}

extend<T: Float> T as Gauss<T> {
    pub fn gauss(self: T, expected_value: T, standard_deviation: T) T {
        let d = self - expected_value;
        let exponent = -(d * d) / (T::from_i64(2) * standard_deviation * standard_deviation);
        let two_pi = T::from_decimal(
            6.28318530717958647692528676655900576,
            "6.2831853071795864769252867665590057683943387987502116419498891846156328125724180",
        );
        return exponent.exp() / (standard_deviation * two_pi.sqrt());
    }
}

extend<T: Float> Vec<T, 2> as Gauss<T> {
    pub fn gauss(self: Vec<T, 2>, expected_value: Vec<T, 2>, standard_deviation: Vec<T, 2>) T {
        let d = self - expected_value;
        let squared = d * d / (T::from_i64(2) * standard_deviation * standard_deviation);
        return (-(squared.e[0] + squared.e[1])).exp();
    }
}

/// Returns the interpolation factor of `position` within the radial gradient defined by `center`, `radius`, and `focal`.
pub fn radial_gradient<T: Float>(center: Vec<T, 2>, radius: T, focal: Vec<T, 2>, position: Vec<T, 2>) T {
    let f = focal - center;
    let d = position - focal;
    let (fx, fy) = (f.e[0], f.e[1]);
    let (dx, dy) = (d.e[0], d.e[1]);
    let radius2 = radius * radius;
    let fx2 = fx * fx;
    let fy2 = fy * fy;
    let cross = dx * fy - dy * fx;
    let numerator = dx * fx + dy * fy + (radius2 * (dx * dx + dy * dy) - cross * cross).sqrt();
    let denominator = radius2 - (fx2 + fy2);
    return numerator / denominator;
}

/// Returns the projection ratio of `position` onto the line segment from `point0` to `point1`.
pub fn linear_gradient<T: Float>(point0: Vec<T, 2>, point1: Vec<T, 2>, position: Vec<T, 2>) T {
    let dist = point1 - point0;
    return (dist.e[0] * (position.e[0] - point0.e[0]) + dist.e[1] * (position.e[1] - point0.e[1])) / dot(dist, dist);
}

/// Returns `true` when `dot(cross(normal, tangent), binormal) > 0`.
pub fn right_handed<T: Float>(tangent: Vec<T, 3>, binormal: Vec<T, 3>, normal: Vec<T, 3>) bool {
    return dot(cross(normal, tangent), binormal).greater(T::zero());
}

/// Returns `true` when `dot(cross(normal, tangent), binormal) < 0`.
pub fn left_handed<T: Float>(tangent: Vec<T, 3>, binormal: Vec<T, 3>, normal: Vec<T, 3>) bool {
    return dot(cross(normal, tangent), binormal).less(T::zero());
}

/// Computes the covariance matrix of centered points `v` (`sum(v[k][i] * v[k][j]) / len`), or zero if empty.
pub fn compute_covariance_matrix<T: Scalar, const N: usize>(v: []Vec<T, N>) Mat<T, N, N> {
    let mut m = Mat::<T, N, N>::zero();
    for p in v {
        add_outer(&mut m, p);
    }
    if v.len() > 0 {
        m = m / T::from_u64(v.len() as u64);
    }
    return m;
}

/// Computes the covariance matrix of points `v` about center `c`, or zero if empty.
pub fn compute_covariance_matrix_with_center<T: Scalar, const N: usize>(v: []Vec<T, N>, c: Vec<T, N>) Mat<T, N, N> {
    let mut m = Mat::<T, N, N>::zero();
    for p in v {
        add_outer(&mut m, p - c);
    }
    if v.len() > 0 {
        m = m / T::from_u64(v.len() as u64);
    }
    return m;
}

const fn add_outer<T: Scalar, const N: usize>(m: &mut Mat<T, N, N>, v: Vec<T, N>) {
    for x in 0..N {
        for y in 0..N {
            m.c[x].e[y] = m.c[x].e[y] + v.e[x] * v.e[y];
        }
    }
}

/// Computes `(count, eigenvalues, eigenvectors)` of symmetric real matrix `covar` via Householder tridiagonalization and QL iteration.
///
/// Column `i` of `eigenvectors` corresponds to `eigenvalues[i]`. Returns `(0, zero, zero)` if QL fails to converge in 30 iterations.
pub fn find_eigenvalues_sym_real<T: Float, const N: usize>(covar: Mat<T, N, N>) (u32, Vec<T, N>, Mat<T, N, N>) {
    let mut a = covar;
    let mut d = [T::zero(); N];
    let mut e = [T::zero(); N];
    let eps = T::from_f64(0.0000001);
    let two = T::from_i64(2);
    let (zero, one) = (T::zero(), T::one());
    // Phase 1: Householder reduction of symmetric `a` to tridiagonal form (`d` diagonal, `e` subdiagonal).
    for t in 0..N - 1 {
        let i = N - t;
        let l = i - 1;
        let mut h = zero;
        if l > 1 {
            let mut scale = zero;
            for k in 1..=l {
                scale = scale + abs_of(a.c[k - 1].e[i - 1]);
            }
            if equal_of(scale, zero, eps) {
                e[i - 1] = a.c[l - 1].e[i - 1];
            } else {
                for k in 1..=l {
                    a.c[k - 1].e[i - 1] = a.c[k - 1].e[i - 1] / scale;
                    h = h + a.c[k - 1].e[i - 1] * a.c[k - 1].e[i - 1];
                }
                let mut f = a.c[l - 1].e[i - 1];
                let mut g = if f.greater_equal(zero) {
                    -h.sqrt()
                } else {
                    h.sqrt()
                };
                e[i - 1] = scale * g;
                h = h - f * g;
                a.c[l - 1].e[i - 1] = f - g;
                f = zero;
                for j in 1..=l {
                    a.c[i - 1].e[j - 1] = a.c[j - 1].e[i - 1] / h;
                    g = zero;
                    for k in 1..=j {
                        g = g + a.c[k - 1].e[j - 1] * a.c[k - 1].e[i - 1];
                    }
                    for k in j + 1..=l {
                        g = g + a.c[j - 1].e[k - 1] * a.c[k - 1].e[i - 1];
                    }
                    e[j - 1] = g / h;
                    f = f + e[j - 1] * a.c[j - 1].e[i - 1];
                }
                let hh = f / (h + h);
                for j in 1..=l {
                    f = a.c[j - 1].e[i - 1];
                    g = e[j - 1] - hh * f;
                    e[j - 1] = g;
                    for k in 1..=j {
                        a.c[k - 1].e[j - 1] = a.c[k - 1].e[j - 1] - (f * e[k - 1] + g * a.c[k - 1].e[i - 1]);
                    }
                }
            }
        } else {
            e[i - 1] = a.c[l - 1].e[i - 1];
        }
        d[i - 1] = h;
    }
    d[0] = zero;
    e[0] = zero;
    // Phase 2: Accumulate orthogonal Householder reflectors into `a` so columns become eigenvectors.
    for i in 1..=N {
        let l = i - 1;
        if !equal_of(d[i - 1], zero, eps) {
            for j in 1..=l {
                let mut g = zero;
                for k in 1..=l {
                    g = g + a.c[k - 1].e[i - 1] * a.c[j - 1].e[k - 1];
                }
                for k in 1..=l {
                    a.c[j - 1].e[k - 1] = a.c[j - 1].e[k - 1] - g * a.c[i - 1].e[k - 1];
                }
            }
        }
        d[i - 1] = a.c[i - 1].e[i - 1];
        a.c[i - 1].e[i - 1] = one;
        for j in 1..=l {
            a.c[j - 1].e[i - 1] = zero;
            a.c[i - 1].e[j - 1] = zero;
        }
    }
    for i in 2..=N {
        e[i - 2] = e[i - 1];
    }
    e[N - 1] = zero;
    // Phase 3: Implicit-shift QL iteration diagonalizing tridiagonal `(d, e)` and rotating `a`.
    for l in 1..=N {
        for iter in 0..=EIGEN_ITERATIONS_MAX {
            let mut m = l;
            while m <= N - 1 {
                let dd = abs_of(d[m - 1]) + abs_of(d[m]);
                if equal_of(abs_of(e[m - 1]) + dd, dd, eps) {
                    break;
                }
                m += 1;
            }
            if m == l {
                break;
            }
            if iter == EIGEN_ITERATIONS_MAX {
                return (0, Vec::<T, N>::zero(), Mat::<T, N, N>::zero());
            }
            let mut g = (d[l] - d[l - 1]) / (two * e[l - 1]);
            let mut r = pythag(g, one);
            g = d[m - 1] - d[l - 1] + e[l - 1] / (g + transfer_sign(r, g));
            let mut s = one;
            let mut c = one;
            let mut p = zero;
            let mut i = m - 1;
            while i >= l {
                let mut f = s * e[i - 1];
                let b = c * e[i - 1];
                r = pythag(f, g);
                e[i] = r;
                if equal_of(r, zero, eps) {
                    d[i] = d[i] - p;
                    e[m - 1] = zero;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i] - p;
                r = (d[i - 1] - g) * s + two * c * b;
                p = s * r;
                d[i] = g + p;
                g = c * r - b;
                for k in 1..=N {
                    f = a.c[i].e[k - 1];
                    a.c[i].e[k - 1] = s * a.c[i - 1].e[k - 1] + c * f;
                    a.c[i - 1].e[k - 1] = c * a.c[i - 1].e[k - 1] - s * f;
                }
                i -= 1;
            }
            if equal_of(r, zero, eps) && i >= l {
                continue;
            }
            d[l - 1] = d[l - 1] - p;
            e[l - 1] = g;
            e[m - 1] = zero;
        }
    }

    return (N as u32, Vec::<T, N> { e: d }, a);
}

fn abs_of<T: Scalar>(x: T) T {
    if x.greater_equal(T::zero()) {
        return x;
    }
    return -x;
}

fn equal_of<T: Scalar>(x: T, y: T, eps: T) bool {
    return abs_of(x - y).less_equal(eps);
}

fn transfer_sign<T: Float>(v: T, s: T) T {
    if s.greater_equal(T::zero()) {
        return abs_of(v);
    }
    return -abs_of(v);
}

fn pythag<T: Float>(a: T, b: T) T {
    let mut absa = abs_of(a);
    let mut absb = abs_of(b);
    if absa.greater(absb) {
        absb = absb / absa;
        absb = absb * absb;
        return absa * (T::one() + absb).sqrt();
    }
    if equal_of(absb, T::zero(), T::from_f64(0.0000001)) {
        return T::zero();
    }
    absa = absa / absb;
    absa = absa * absa;
    return absb * (T::one() + absa).sqrt();
}

/// Sorts eigenvalues in descending order and permutes corresponding eigenvector columns for `N` in `2..=4`.
///
/// Pairs containing NaN do not swap. Other `N` values fail at compile time.
pub fn sort_eigenvalues<T: Scalar, const N: usize>(eigenvalues: Vec<T, N>, eigenvectors: Mat<T, N, N>) (
    Vec<T, N>,
    Mat<T, N, N>
) {
    static_assert(N >= 2 && N <= 4, "sort_eigenvalues of 2, 3 or 4 eigenvalues");
    let mut values = eigenvalues;
    let mut vectors = eigenvectors;
    if N == 2 {
        sort_eigen_pair(&mut values, &mut vectors, 0, 1);
    } else if N == 3 {
        sort_eigen_pair(&mut values, &mut vectors, 0, 1);
        sort_eigen_pair(&mut values, &mut vectors, 0, 2);
        sort_eigen_pair(&mut values, &mut vectors, 1, 2);
    } else {
        sort_eigen_pair(&mut values, &mut vectors, 0, 2);
        sort_eigen_pair(&mut values, &mut vectors, 1, 3);
        sort_eigen_pair(&mut values, &mut vectors, 0, 1);
        sort_eigen_pair(&mut values, &mut vectors, 2, 3);
        sort_eigen_pair(&mut values, &mut vectors, 1, 2);
    }
    return (values, vectors);
}

fn sort_eigen_pair<T: Scalar, const N: usize>(values: &mut Vec<T, N>, vectors: &mut Mat<T, N, N>, i: usize, j: usize) {
    if values.e[i].less(values.e[j]) {
        let v = values.e[i];
        values.e[i] = values.e[j];
        values.e[j] = v;
        let c = vectors.c[i];
        vectors.c[i] = vectors.c[j];
        vectors.c[j] = c;
    }
}

/// Reverses the column order of `m`.
pub const fn fliplr<T: Scalar, const C: usize, const R: usize>(m: Mat<T, C, R>) Mat<T, C, R> {
    let mut out = m;
    for i in 0..C {
        out.c[i] = m.c[C - 1 - i];
    }
    return out;
}

/// Reverses the row order of `m`.
pub const fn flipud<T: Scalar, const C: usize, const R: usize>(m: Mat<T, C, R>) Mat<T, C, R> {
    let mut out = m;
    for i in 0..C {
        for j in 0..R {
            out.c[i].e[j] = m.c[i].e[R - 1 - j];
        }
    }
    return out;
}

/// Float matrices of 2..=4 rows and columns supporting [`qr_decompose`] and [`rq_decompose`].
pub interface QrDecompose: Copy {
    /// Left factor matrix `Mat<T, min(C, R), R>`.
    type Left;
    /// Right factor matrix `Mat<T, C, min(C, R)>`.
    type Right;
    /// Computes QR factorization `(q, r)` with `self == q * r`.
    fn qr_decompose(self: Self) (Self::Left, Self::Right);
    /// Computes RQ factorization `(r, q)` with `self == r * q`.
    fn rq_decompose(self: Self) (Self::Left, Self::Right);
}

/// Computes `(q, r)` via modified Gram-Schmidt with orthonormal columns in `q`, upper-triangular `r`, and `m == q * r`.
///
/// Rank-deficient matrices produce NaN entries.
pub fn qr_decompose<M: QrDecompose>(m: M) (M::Left, M::Right) {
    return m.qr_decompose();
}

/// Computes `(r, q)` with upper-triangular `r`, orthonormal rows in `q`, and `m == r * q`.
pub fn rq_decompose<M: QrDecompose>(m: M) (M::Left, M::Right) {
    return m.rq_decompose();
}

fn qr_of<T: Float, const C: usize, const R: usize, const K: usize>(m: Mat<T, C, R>) (Mat<T, K, R>, Mat<T, C, K>) {
    static_assert(C < R && K == C || C >= R && K == R, "qr_decompose: K must be min(C, R)");
    let mut q = Mat::<T, K, R>::zero();
    let mut r = Mat::<T, C, K>::zero();
    for i in 0..K {
        let mut qi = m.c[i];
        for j in 0..i {
            qi = qi - dot(qi, q.c[j]) * q.c[j];
        }
        qi = normalize(qi);
        q.c[i] = qi;
        for j in i..C {
            r.c[j].e[i] = dot(m.c[j], qi);
        }
    }
    return (q, r);
}

fn rq_of<T: Float, const C: usize, const R: usize, const K: usize>(m: Mat<T, C, R>) (Mat<T, K, R>, Mat<T, C, K>) {
    let (tq, tr) = qr_of::<T, R, C, K>(fliplr(transpose(m)));
    return (fliplr(transpose(fliplr(tr))), transpose(fliplr(tq)));
}

extend<T: Float> Mat<T, 2, 2> as QrDecompose {
    type Left = Mat<T, 2, 2>;
    type Right = Mat<T, 2, 2>;
    pub fn qr_decompose(self: Mat<T, 2, 2>) (Mat<T, 2, 2>, Mat<T, 2, 2>) {
        return qr_of::<T, 2, 2, 2>(self);
    }
    pub fn rq_decompose(self: Mat<T, 2, 2>) (Mat<T, 2, 2>, Mat<T, 2, 2>) {
        return rq_of::<T, 2, 2, 2>(self);
    }
}

extend<T: Float> Mat<T, 2, 3> as QrDecompose {
    type Left = Mat<T, 2, 3>;
    type Right = Mat<T, 2, 2>;
    pub fn qr_decompose(self: Mat<T, 2, 3>) (Mat<T, 2, 3>, Mat<T, 2, 2>) {
        return qr_of::<T, 2, 3, 2>(self);
    }
    pub fn rq_decompose(self: Mat<T, 2, 3>) (Mat<T, 2, 3>, Mat<T, 2, 2>) {
        return rq_of::<T, 2, 3, 2>(self);
    }
}

extend<T: Float> Mat<T, 2, 4> as QrDecompose {
    type Left = Mat<T, 2, 4>;
    type Right = Mat<T, 2, 2>;
    pub fn qr_decompose(self: Mat<T, 2, 4>) (Mat<T, 2, 4>, Mat<T, 2, 2>) {
        return qr_of::<T, 2, 4, 2>(self);
    }
    pub fn rq_decompose(self: Mat<T, 2, 4>) (Mat<T, 2, 4>, Mat<T, 2, 2>) {
        return rq_of::<T, 2, 4, 2>(self);
    }
}

extend<T: Float> Mat<T, 3, 2> as QrDecompose {
    type Left = Mat<T, 2, 2>;
    type Right = Mat<T, 3, 2>;
    pub fn qr_decompose(self: Mat<T, 3, 2>) (Mat<T, 2, 2>, Mat<T, 3, 2>) {
        return qr_of::<T, 3, 2, 2>(self);
    }
    pub fn rq_decompose(self: Mat<T, 3, 2>) (Mat<T, 2, 2>, Mat<T, 3, 2>) {
        return rq_of::<T, 3, 2, 2>(self);
    }
}

extend<T: Float> Mat<T, 3, 3> as QrDecompose {
    type Left = Mat<T, 3, 3>;
    type Right = Mat<T, 3, 3>;
    pub fn qr_decompose(self: Mat<T, 3, 3>) (Mat<T, 3, 3>, Mat<T, 3, 3>) {
        return qr_of::<T, 3, 3, 3>(self);
    }
    pub fn rq_decompose(self: Mat<T, 3, 3>) (Mat<T, 3, 3>, Mat<T, 3, 3>) {
        return rq_of::<T, 3, 3, 3>(self);
    }
}

extend<T: Float> Mat<T, 3, 4> as QrDecompose {
    type Left = Mat<T, 3, 4>;
    type Right = Mat<T, 3, 3>;
    pub fn qr_decompose(self: Mat<T, 3, 4>) (Mat<T, 3, 4>, Mat<T, 3, 3>) {
        return qr_of::<T, 3, 4, 3>(self);
    }
    pub fn rq_decompose(self: Mat<T, 3, 4>) (Mat<T, 3, 4>, Mat<T, 3, 3>) {
        return rq_of::<T, 3, 4, 3>(self);
    }
}

extend<T: Float> Mat<T, 4, 2> as QrDecompose {
    type Left = Mat<T, 2, 2>;
    type Right = Mat<T, 4, 2>;
    pub fn qr_decompose(self: Mat<T, 4, 2>) (Mat<T, 2, 2>, Mat<T, 4, 2>) {
        return qr_of::<T, 4, 2, 2>(self);
    }
    pub fn rq_decompose(self: Mat<T, 4, 2>) (Mat<T, 2, 2>, Mat<T, 4, 2>) {
        return rq_of::<T, 4, 2, 2>(self);
    }
}

extend<T: Float> Mat<T, 4, 3> as QrDecompose {
    type Left = Mat<T, 3, 3>;
    type Right = Mat<T, 4, 3>;
    pub fn qr_decompose(self: Mat<T, 4, 3>) (Mat<T, 3, 3>, Mat<T, 4, 3>) {
        return qr_of::<T, 4, 3, 3>(self);
    }
    pub fn rq_decompose(self: Mat<T, 4, 3>) (Mat<T, 3, 3>, Mat<T, 4, 3>) {
        return rq_of::<T, 4, 3, 3>(self);
    }
}

extend<T: Float> Mat<T, 4, 4> as QrDecompose {
    type Left = Mat<T, 4, 4>;
    type Right = Mat<T, 4, 4>;
    pub fn qr_decompose(self: Mat<T, 4, 4>) (Mat<T, 4, 4>, Mat<T, 4, 4>) {
        return qr_of::<T, 4, 4, 4>(self);
    }
    pub fn rq_decompose(self: Mat<T, 4, 4>) (Mat<T, 4, 4>, Mat<T, 4, 4>) {
        return rq_of::<T, 4, 4, 4>(self);
    }
}

/// Builds the 3x3 skew-symmetric matrix `M` satisfying `M * y == cross(x, y)`.
pub fn matrix_cross3<T: Scalar>(x: Vec<T, 3>) Mat<T, 3, 3> {
    let mut r = Mat::<T, 3, 3>::zero();
    r.c[0].e[1] = x.e[2];
    r.c[1].e[0] = -x.e[2];
    r.c[0].e[2] = -x.e[1];
    r.c[2].e[0] = x.e[1];
    r.c[1].e[2] = x.e[0];
    r.c[2].e[1] = -x.e[0];
    return r;
}

/// Embeds [`matrix_cross3`] in a 4x4 matrix with zero fourth row and column.
pub fn matrix_cross4<T: Scalar>(x: Vec<T, 3>) Mat<T, 4, 4> {
    let mut r = Mat::<T, 4, 4>::zero();
    r.c[0].e[1] = x.e[2];
    r.c[1].e[0] = -x.e[2];
    r.c[0].e[2] = -x.e[1];
    r.c[2].e[0] = x.e[1];
    r.c[1].e[2] = x.e[0];
    r.c[2].e[1] = -x.e[0];
    return r;
}

/// Returns the scalar triple product `dot(cross(v1, v2), v3)`.
pub fn mixed_product<T: Float>(v1: Vec<T, 3>, v2: Vec<T, 3>, v3: Vec<T, 3>) T {
    return dot(cross(v1, v2), v3);
}

/// Returns the 2D perpendicular dot product `v.x * u.y - u.x * v.y`.
pub const fn cross_2d<T: Float>(v: Vec<T, 2>, u: Vec<T, 2>) T {
    return v.e[0] * u.e[1] - u.e[0] * v.e[1];
}

/// Constructs a 2x2 matrix with rows `v1` and `v2`.
pub fn row_major2<T: Scalar>(v1: Vec<T, 2>, v2: Vec<T, 2>) Mat<T, 2, 2> {
    return transpose(Mat::<T, 2, 2>::cols(v1, v2));
}

/// Returns the transpose of 2x2 matrix `m`.
pub fn row_major2_from_mat<T: Scalar>(m: Mat<T, 2, 2>) Mat<T, 2, 2> {
    return transpose(m);
}

/// Constructs a 3x3 matrix with rows `v1`, `v2`, and `v3`.
pub fn row_major3<T: Scalar>(v1: Vec<T, 3>, v2: Vec<T, 3>, v3: Vec<T, 3>) Mat<T, 3, 3> {
    return transpose(Mat::<T, 3, 3>::cols(v1, v2, v3));
}

/// Returns the transpose of 3x3 matrix `m`.
pub fn row_major3_from_mat<T: Scalar>(m: Mat<T, 3, 3>) Mat<T, 3, 3> {
    return transpose(m);
}

/// Constructs a 4x4 matrix with rows `v1`..`v4`.
pub fn row_major4<T: Scalar>(v1: Vec<T, 4>, v2: Vec<T, 4>, v3: Vec<T, 4>, v4: Vec<T, 4>) Mat<T, 4, 4> {
    return transpose(Mat::<T, 4, 4>::cols(v1, v2, v3, v4));
}

/// Returns the transpose of 4x4 matrix `m`.
pub fn row_major4_from_mat<T: Scalar>(m: Mat<T, 4, 4>) Mat<T, 4, 4> {
    return transpose(m);
}

/// Constructs a 2x2 matrix with columns `v1` and `v2`.
pub const fn col_major2<T: Scalar>(v1: Vec<T, 2>, v2: Vec<T, 2>) Mat<T, 2, 2> {
    return Mat::<T, 2, 2>::cols(v1, v2);
}

/// Returns 2x2 matrix `m` unchanged.
pub const fn col_major2_from_mat<T: Scalar>(m: Mat<T, 2, 2>) Mat<T, 2, 2> {
    return m;
}

/// Constructs a 3x3 matrix with columns `v1`, `v2`, and `v3`.
pub const fn col_major3<T: Scalar>(v1: Vec<T, 3>, v2: Vec<T, 3>, v3: Vec<T, 3>) Mat<T, 3, 3> {
    return Mat::<T, 3, 3>::cols(v1, v2, v3);
}

/// Returns 3x3 matrix `m` unchanged.
pub const fn col_major3_from_mat<T: Scalar>(m: Mat<T, 3, 3>) Mat<T, 3, 3> {
    return m;
}

/// Constructs a 4x4 matrix with columns `v1`..`v4`.
pub const fn col_major4<T: Scalar>(v1: Vec<T, 4>, v2: Vec<T, 4>, v3: Vec<T, 4>, v4: Vec<T, 4>) Mat<T, 4, 4> {
    return Mat::<T, 4, 4>::cols(v1, v2, v3, v4);
}

/// Returns 4x4 matrix `m` unchanged.
pub const fn col_major4_from_mat<T: Scalar>(m: Mat<T, 4, 4>) Mat<T, 4, 4> {
    return m;
}

/// Scalar types supporting [`fmod`] and [`levels`].
pub interface FmodLog2: Scalar {
    /// Returns floating-point remainder `fmod` or integer `%`.
    fn fmod_of(self: Self, y: Self) Self;
    /// Returns `log2` for floats or floor `log2` (`-1` for `0`) for integers.
    fn log2_of(self: Self) Self;
}

extend<T: Int> T as FmodLog2 {
    pub fn fmod_of(self: T, y: T) T {
        return self % y;
    }
    pub fn log2_of(self: T) T {
        return log2_int(self);
    }
}

extend f32 as FmodLog2 {
    pub fn fmod_of(self: f32, y: f32) f32 {
        return self.fmod(y);
    }
    pub fn log2_of(self: f32) f32 {
        return self.log2();
    }
}

extend f64 as FmodLog2 {
    pub fn fmod_of(self: f64, y: f64) f64 {
        return self.fmod(y);
    }
    pub fn log2_of(self: f64) f64 {
        return self.log2();
    }
}

/// Returns the mipmap level count `log2(max_component(extent)) + 1` (floor `log2` for integers).
pub fn levels<T: FmodLog2, G: Gen<T>>(extent: G) T {
    if G::len() == 0 {
        return T::zero();
    }
    let mut m = extent.at(0);
    for i in 1..G::len() {
        m = max_of(m, extent.at(i));
    }
    return m.log2_of() + T::one();
}

/// Returns `true` for each subnormal component (non-zero with magnitude below `T::min_positive()`).
pub fn isdenormal<T: Float, G: Gen<T> + GenAs<bool, O>, O>(x: G) O {
    let mut r = G::out_of(false);
    for i in 0..G::len() {
        let v = x.at(i);
        G::out_put(&mut r, i, v.abs().less(T::min_positive()) && v.not_equal(T::zero()));
    }
    return r;
}

/// Returns `fmod(x, y)` for floats or `x % y` for integers per component, broadcasting scalar `y`.
///
/// Division by zero traps for integer types.
pub fn fmod<T: FmodLog2, G: Gen<T>, B: Arg<G>>(x: G, y: B) G {
    let d = y.to_gen();
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).fmod_of(d.at(i)));
    }
    return r;
}

/// Returns `min < value && value < max` per component.
pub fn open_bounded<T: Scalar, const N: usize>(value: Vec<T, N>, min: Vec<T, N>, max: Vec<T, N>) Vec<bool, N> {
    let mut r = Vec::<bool, N>::splat(false);
    for i in 0..N {
        r.e[i] = value.e[i].greater(min.e[i]) && value.e[i].less(max.e[i]);
    }
    return r;
}

/// Returns `min <= value && value <= max` per component.
pub fn close_bounded<T: Scalar, const N: usize>(value: Vec<T, N>, min: Vec<T, N>, max: Vec<T, N>) Vec<bool, N> {
    let mut r = Vec::<bool, N>::splat(false);
    for i in 0..N {
        r.e[i] = value.e[i].greater_equal(min.e[i]) && value.e[i].less_equal(max.e[i]);
    }
    return r;
}

/// Extends `origin` along `source - origin` by `distance`, broadcasting scalar `distance`.
pub fn extend_by<T: Scalar, G: Gen<T>, B: Arg<G>>(origin: G, source: G, distance: B) G {
    let d = distance.to_gen();
    let mut r = origin;
    for i in 0..G::len() {
        r.put(i, origin.at(i) + (source.at(i) - origin.at(i)) * d.at(i));
    }
    return r;
}

/// Returns the cosine of the angle between `x` and `y`: `dot(x, y) / sqrt(dot(x, x) * dot(y, y))`.
pub fn normalize_dot<T: Float, const N: usize>(x: Vec<T, N>, y: Vec<T, N>) T {
    return dot(x, y) * (T::one() / (dot(x, x) * dot(y, y)).sqrt());
}

/// Approximates [`normalize_dot`] using a single Newton step over the fast inverse-square-root bit estimate for `f32` (exact `1 / sqrt` for `f64`).
pub fn fast_normalize_dot<T: Float, const N: usize>(x: Vec<T, N>, y: Vec<T, N>) T {
    return dot(x, y) * fast_inverse_sqrt_of(dot(x, x) * dot(y, y));
}

fn fast_inverse_sqrt_of<T: Float>(x: T) T {
    if sizeof(T) != 4 {
        return T::one() / x.sqrt();
    }
    let xhalf = x * T::from_f32(0.5);
    let i = 0x5f375a86u32.wrapping_sub(x.to_bits() as u32 >> 1);
    let t = T::from_bits(i);
    return t * (T::from_f32(1.5) - xhalf * t * t);
}

/// Types accepted by [`rotate_normalized_axis`]: 4x4 matrices and quaternions.
pub interface RotateNormalizedAxis<T: Float>: Copy {
    /// Rotates `self` by `angle` radians around unit `axis`.
    fn rotate_normalized_axis(self: Self, angle: T, axis: Vec<T, 3>) Self;
}

/// Rotates `x` by `angle` radians around `axis`, which caller must normalize before calling.
pub fn rotate_normalized_axis<T: Float, G: RotateNormalizedAxis<T>>(x: G, angle: T, axis: Vec<T, 3>) G {
    return x.rotate_normalized_axis(angle, axis);
}

extend<T: Float> Mat<T, 4, 4> as RotateNormalizedAxis<T> {
    pub fn rotate_normalized_axis(self: Mat<T, 4, 4>, angle: T, axis: Vec<T, 3>) Mat<T, 4, 4> {
        let c = angle.cos();
        let s = angle.sin();
        let z = T::zero();
        let a = axis.e;
        let t = ((T::one() - c) * axis).e;
        let r00 = c + t[0] * a[0];
        let r01 = z + t[0] * a[1] + s * a[2];
        let r02 = z + t[0] * a[2] - s * a[1];
        let r10 = z + t[1] * a[0] - s * a[2];
        let r11 = c + t[1] * a[1];
        let r12 = z + t[1] * a[2] + s * a[0];
        let r20 = z + t[2] * a[0] + s * a[1];
        let r21 = z + t[2] * a[1] - s * a[0];
        let r22 = c + t[2] * a[2];
        let m = self.c;
        return Mat::<T, 4, 4>::cols(
            m[0] * r00 + m[1] * r01 + m[2] * r02,
            m[0] * r10 + m[1] * r11 + m[2] * r12,
            m[0] * r20 + m[1] * r21 + m[2] * r22,
            m[3],
        );
    }
}

extend<T: Float> Quat<T> as RotateNormalizedAxis<T> {
    pub fn rotate_normalized_axis(self: Quat<T>, angle: T, axis: Vec<T, 3>) Quat<T> {
        let half = angle * T::from_f64(0.5);
        let s = half.sin();
        return self * Quat::<T>::new(half.cos(), axis.e[0] * s, axis.e[1] * s, axis.e[2] * s);
    }
}

extend<T: Scalar, U: Elem> T as AssociatedMinMax<U> {
    type Out = U;
    type MaxOut = U;
    pub fn associated_min(self: T, a: U, y: T, b: U) U {
        return assoc_min2(self, a, y, b);
    }
    pub fn associated_min3(self: T, a: U, y: T, b: U, z: T, c: U) U {
        return assoc_min3(self, a, y, b, z, c);
    }
    pub fn associated_min4(self: T, a: U, y: T, b: U, z: T, c: U, w: T, d: U) U {
        return assoc_min4(self, a, y, b, z, c, w, d);
    }
    pub fn associated_max(self: T, a: U, y: T, b: U) U {
        return assoc_max2(self, a, y, b);
    }
    pub fn associated_max3(self: T, a: U, y: T, b: U, z: T, c: U) U {
        return assoc_max3(self, a, y, b, z, c);
    }
    pub fn associated_max4(self: T, a: U, y: T, b: U, z: T, c: U, w: T, d: U) U {
        return assoc_max4(self, a, y, b, z, c, w, d);
    }
}

extend<T: Scalar, U: Elem, const N: usize> Vec<T, N> as AssociatedMinMax<Vec<U, N>> {
    type Out = Vec<U, N>;
    type MaxOut = Vec<U, N>;
    pub fn associated_min(self: Vec<T, N>, a: Vec<U, N>, y: Vec<T, N>, b: Vec<U, N>) Vec<U, N> {
        let mut r = a;
        for i in 0..N {
            r.e[i] = assoc_min2(self.e[i], a.e[i], y.e[i], b.e[i]);
        }
        return r;
    }
    pub fn associated_min3(self: Vec<T, N>, a: Vec<U, N>, y: Vec<T, N>, b: Vec<U, N>, z: Vec<T, N>, c: Vec<U, N>) Vec<
        U,
        N
    > {
        let mut r = a;
        for i in 0..N {
            r.e[i] = assoc_min3(self.e[i], a.e[i], y.e[i], b.e[i], z.e[i], c.e[i]);
        }
        return r;
    }
    pub fn associated_min4(
        self: Vec<T, N>,
        a: Vec<U, N>,
        y: Vec<T, N>,
        b: Vec<U, N>,
        z: Vec<T, N>,
        c: Vec<U, N>,
        w: Vec<T, N>,
        d: Vec<U, N>,
    ) Vec<U, N> {
        let mut r = a;
        for i in 0..N {
            r.e[i] = assoc_min4(self.e[i], a.e[i], y.e[i], b.e[i], z.e[i], c.e[i], w.e[i], d.e[i]);
        }
        return r;
    }
    pub fn associated_max(self: Vec<T, N>, a: Vec<U, N>, y: Vec<T, N>, b: Vec<U, N>) Vec<U, N> {
        let mut r = a;
        for i in 0..N {
            r.e[i] = assoc_max2(self.e[i], a.e[i], y.e[i], b.e[i]);
        }
        return r;
    }
    pub fn associated_max3(self: Vec<T, N>, a: Vec<U, N>, y: Vec<T, N>, b: Vec<U, N>, z: Vec<T, N>, c: Vec<U, N>) Vec<
        U,
        N
    > {
        let mut r = a;
        for i in 0..N {
            r.e[i] = assoc_max3(self.e[i], a.e[i], y.e[i], b.e[i], z.e[i], c.e[i]);
        }
        return r;
    }
    pub fn associated_max4(
        self: Vec<T, N>,
        a: Vec<U, N>,
        y: Vec<T, N>,
        b: Vec<U, N>,
        z: Vec<T, N>,
        c: Vec<U, N>,
        w: Vec<T, N>,
        d: Vec<U, N>,
    ) Vec<U, N> {
        let mut r = a;
        for i in 0..N {
            r.e[i] = assoc_max4(self.e[i], a.e[i], y.e[i], b.e[i], z.e[i], c.e[i], w.e[i], d.e[i]);
        }
        return r;
    }
}

extend<T: Scalar, U: Scalar, const N: usize> T as AssociatedMinMax<Vec<U, N>> {
    type Out = Vec<U, N>;
    type MaxOut = Vec<T, N>;
    pub fn associated_min(self: T, a: Vec<U, N>, y: T, b: Vec<U, N>) Vec<U, N> {
        return assoc_min2(self, a, y, b);
    }
    pub fn associated_min3(self: T, a: Vec<U, N>, y: T, b: Vec<U, N>, z: T, c: Vec<U, N>) Vec<U, N> {
        return assoc_min3(self, a, y, b, z, c);
    }
    pub fn associated_min4(self: T, a: Vec<U, N>, y: T, b: Vec<U, N>, z: T, c: Vec<U, N>, w: T, d: Vec<U, N>) Vec<U, N> {
        return assoc_min4(self, a, y, b, z, c, w, d);
    }
    pub fn associated_max(self: T, a: Vec<U, N>, y: T, b: Vec<U, N>) Vec<T, N> {
        return assoc_max2(self, a, y, b).cast::<T>();
    }
    pub fn associated_max3(self: T, a: Vec<U, N>, y: T, b: Vec<U, N>, z: T, c: Vec<U, N>) Vec<T, N> {
        return assoc_max3(self, a, y, b, z, c).cast::<T>();
    }
    pub fn associated_max4(self: T, a: Vec<U, N>, y: T, b: Vec<U, N>, z: T, c: Vec<U, N>, w: T, d: Vec<U, N>) Vec<U, N> {
        return assoc_max4(self, a, y, b, z, c, w, d);
    }
}

extend<T: Scalar, U: Scalar, const N: usize> Vec<T, N> as AssociatedMinMax<U> {
    type Out = Vec<U, N>;
    type MaxOut = Vec<U, N>;
    pub fn associated_min(self: Vec<T, N>, a: U, y: Vec<T, N>, b: U) Vec<U, N> {
        let mut r = Vec::<U, N>::splat(a);
        for i in 0..N {
            r.e[i] = assoc_min2(self.e[i], a, y.e[i], b);
        }
        return r;
    }
    pub fn associated_min3(self: Vec<T, N>, a: U, y: Vec<T, N>, b: U, z: Vec<T, N>, c: U) Vec<U, N> {
        let mut r = Vec::<U, N>::splat(a);
        for i in 0..N {
            r.e[i] = assoc_min3(self.e[i], a, y.e[i], b, z.e[i], c);
        }
        return r;
    }
    pub fn associated_min4(self: Vec<T, N>, a: U, y: Vec<T, N>, b: U, z: Vec<T, N>, c: U, w: Vec<T, N>, d: U) Vec<U, N> {
        let mut r = Vec::<U, N>::splat(a);
        for i in 0..N {
            r.e[i] = assoc_min4(self.e[i], a, y.e[i], b, z.e[i], c, w.e[i], d);
        }
        return r;
    }
    pub fn associated_max(self: Vec<T, N>, a: U, y: Vec<T, N>, b: U) Vec<U, N> {
        let mut r = Vec::<U, N>::splat(a);
        for i in 0..N {
            r.e[i] = assoc_max2(self.e[i], a.cast::<T>(), y.e[i], b.cast::<T>()).cast::<U>();
        }
        return r;
    }
    pub fn associated_max3(self: Vec<T, N>, a: U, y: Vec<T, N>, b: U, z: Vec<T, N>, c: U) Vec<U, N> {
        let mut r = Vec::<U, N>::splat(a);
        for i in 0..N {
            r.e[i] = assoc_max3(self.e[i], a.cast::<T>(), y.e[i], b.cast::<T>(), z.e[i], c.cast::<T>()).cast::<U>();
        }
        return r;
    }
    pub fn associated_max4(self: Vec<T, N>, a: U, y: Vec<T, N>, b: U, z: Vec<T, N>, c: U, w: Vec<T, N>, d: U) Vec<U, N> {
        let mut r = Vec::<U, N>::splat(a);
        for i in 0..N {
            r.e[i] = assoc_max4(self.e[i], a, y.e[i], b, z.e[i], c, w.e[i], d);
        }
        return r;
    }
}

/// Exact mathematical specification of [`pow_int`] on `i32` (`1` or `-1` for `x < 0` at `n == 0`).
pub spec fn pow_i32(x: i32, n: u32) int
    decreases n
{
    if n == 0 {
        return if x >= 0 {
            1
        } else {
            -1
        };
    }
    if n == 1 {
        return x as int;
    }
    return pow_i32(x, n - 1) * x as int;
}

/// Specification predicate holding when every intermediate product of [`pow_int`] stays within `i32`.
pub spec fn pow_i32_ok(x: i32, n: u32) bool
    decreases n
{
    if n <= 1 {
        return true;
    }
    let p = pow_i32(x, n - 1) * x as int;
    return pow_i32_ok(x, n - 1) && i32::MIN as int <= p && p <= i32::MAX as int;
}

lemma pow_i32_ok_prefix(x: i32, k: u32, n: u32)
    requires k <= n && pow_i32_ok(x, n)
    ensures pow_i32_ok(x, k)
    decreases n - k
{
    if k < n {
        pow_i32_ok_prefix(x, k, n - 1);
    }
}

lemma mul_i32_exact(a: i32, b: i32)
    requires i32::MIN as i64 <= a as i64 * b as i64 && a as i64 * b as i64 <= i32::MAX as i64
    ensures (a as i64 * b as i64) as int == a as int * b as int
{}

spec fn isqrt_search(x: int, lo: int, hi: int) int
    requires 0 <= lo && lo < hi
    requires lo * lo <= x && x < hi * hi
    ensures |r| lo <= r && r < hi && r * r <= x && x < (r + 1) * (r + 1)
    decreases hi - lo
{
    if hi - lo == 1 {
        assert lo + 1 == hi by {};
        assert (lo + 1) * (lo + 1) == hi * hi by {};
        return lo;
    }
    let mid = lo + (hi - lo) / 2;
    if mid * mid <= x {
        return isqrt_search(x, mid, hi);
    }
    return isqrt_search(x, lo, mid);
}

spec fn pow2_int(k: int) int
    requires k >= 0
    ensures |r| r >= 1
    decreases k
{
    if k == 0 {
        return 1;
    }
    return 2 * pow2_int(k - 1);
}

lemma pow2_31()
    ensures pow2_int(31) == 2147483648
{
    assert pow2_int(0) == 1 by {};
    assert pow2_int(5) == 32 by {};
    assert pow2_int(10) == 1024 by {};
    assert pow2_int(15) == 32768 by {};
    assert pow2_int(20) == 1048576 by {};
    assert pow2_int(25) == 33554432 by {};
    assert pow2_int(30) == 1073741824 by {};
}

lemma sq_nonneg(a: int)
    ensures a * a >= 0
{
    if a < 0 {
        let b = -a;
        assert a * a == b * b by {};
    }
}

lemma sq_mono_le(a: int, b: int)
    requires 0 <= a && a <= b
    ensures a * a <= b * b
{
    assert b * b - a * a == (b - a) * (b + a) by {};
}

lemma mul_mono_le(a: int, b: int, c: int)
    requires a <= b && c >= 0
    ensures a * c <= b * c
{
    assert b * c - a * c == (b - a) * c by {};
}

lemma div_bounds_i32(x: i32, c: i32)
    requires x >= 0 && c >= 1
    ensures (x / c) as int >= 0
    ensures (x / c) as int * c as int <= x as int
    ensures x as int < ((x / c) as int + 1) * c as int
{
    let q = x / c;
    let r = x % c;
    assert q as int * c as int + r as int == x as int by {};
    assert 0 <= r as int && r as int < c as int by {};
}

lemma div_bounds_u32(x: u32, c: u32)
    requires c >= 1
    ensures (x / c) as int * c as int <= x as int
    ensures x as int < ((x / c) as int + 1) * c as int
{
    let q = x / c;
    let r = x % c;
    assert q as int * c as int + r as int == x as int by {};
    assert 0 <= r as int && r as int < c as int by {};
}

lemma newton_step(x: int, s: int, c: int, q: int, n: int)
    requires x >= 2 && s >= 1 && s * s <= x && x < (s + 1) * (s + 1)
    requires c >= s && q >= 0 && q * c <= x && x < (q + 1) * c
    requires 2 * n <= c + q && c + q <= 2 * n + 1
    ensures n >= s
    ensures c == s ==> q >= s && n >= c
    ensures c > s ==> q <= s && n < c && n - s <= (c - s) / 2
{
    sq_nonneg(c - q - 1);
    assert (c + q + 1) * (c + q + 1) == (c - q - 1) * (c - q - 1) + 4 * c * (q + 1) by {};
    assert 2 * (n + 1) >= c + q + 1 by {};
    sq_mono_le(c + q + 1, 2 * (n + 1));
    assert 4 * (n + 1) * (n + 1) == 2 * (n + 1) * (2 * (n + 1)) by {};
    assert 4 * (n + 1) * (n + 1) > 4 * x by {};
    assert (n + 1) * (n + 1) > s * s by {};
    if n < s {
        assert n + 1 <= s by {};
        sq_mono_le(n + 1, s);
    }
    if c == s {
        if q < s {
            mul_mono_le(q + 1, s, c);
        }
    } else {
        mul_mono_le(s + 1, c, s + 1);
        assert (s + 1) * c == c * (s + 1) by {};
        if q >= s + 1 {
            mul_mono_le(s + 1, q, c);
        }
    }
}

lemma newton_init(x: int, s: int)
    requires x >= 2 && s >= 0 && s * s <= x && x < (s + 1) * (s + 1)
    ensures s >= 1 && x / 2 >= s
    ensures x >= 4 ==> s >= 2
{
    if s == 0 {
        assert (s + 1) * (s + 1) == 1 by {};
    }
    if x >= 4 {
        if s <= 1 {
            sq_mono_le(s + 1, 2);
        }
        let h = x / 2;
        if h < s {
            assert h + 1 <= s by {};
            sq_mono_le(h + 1, s);
            assert (h + 1) * (h + 1) <= x by {};
            assert 2 * h + 1 >= x by {};
            assert (h + 1) * (h + 1) - (2 * h + 1) == h * h by {};
            sq_nonneg(h);
        }
    }
}

lemma newton_sum_bound(x: int, c: int, q: int)
    requires x >= 2 && c >= 1 && c <= x / 2 && q >= 0 && q * c <= x && (x >= 4 ==> c >= 2)
    ensures c + q <= if x >= 4 {
        x
    } else {
        4
    }
{
    if x >= 4 {
        mul_mono_le(2, c, q);
        assert 2 * q == q * 2 by {};
        assert q * c == c * q by {};
        assert q <= x / 2 by {};
    }
}

extend i32 as PowSqrtMod {
    pub const fn pow_int(self: i32, y: u32) i32
        panics if !pow_i32_ok(self, y)
        ensures |r| r as int == pow_i32(self, y)
        decreases y
    {
        if y == 0 {
            return if self >= 0 {
                1
            } else {
                -1
            };
        }
        let mut result = self;
        let mut i: u32 = 1;
        while i < y
            invariant 1 <= i && i <= y && result as int == pow_i32(self, i)
            decreases y - i
        {
            assert pow_i32_ok(self, y) ==> pow_i32_ok(self, i + 1) by {
                if pow_i32_ok(self, y) {
                    pow_i32_ok_prefix(self, i + 1, y);
                }
            };
            let p = result as i64 * self as i64;
            if p < i32::MIN as i64 || p > i32::MAX as i64 {
                panic("pow_int: i32 overflow");
            }
            mul_i32_exact(result, self);
            result = p as i32;
            assert pow_i32(self, i + 1) == pow_i32(self, i) * self as int by {};
            i += 1;
        }
        return result;
    }
    pub const fn sqrt_int(self: i32) i32
        panics if false
        ensures |r| if self <= 1 {
            r == self
        } else {
            r >= 1 && r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
        }
        decreases 0
    {
        if self <= 1 {
            return self;
        }
        ghost let s = isqrt_search(self as int, 0, 65536);
        newton_init(self as int, s);
        pow2_31();
        let mut next = self >> 1;
        for step in 0..SQRT_INT_STEPS_MAX
            invariant 0 <= step && step <= 31
            invariant next >= 1 && next <= self >> 1
            invariant self >= 4 ==> next >= 2
            invariant next as int >= s && next as int - s < pow2_int(31 - step as int)
        {
            let current = next;
            let q = self / current;
            div_bounds_i32(self, current);
            newton_sum_bound(self as int, current as int, q as int);
            next = current + q >> 1;
            newton_step(self as int, s, current as int, q as int, next as int);
            if next >= current {
                return current;
            }
            assert step < 31 by {
                if step == 31 {
                    assert pow2_int(0) == 1 by {};
                }
            };
            assert pow2_int(31 - step as int) == 2 * pow2_int(30 - step as int) by {};
        }
        panic("sqrt_int: Newton's method did not converge within SQRT_INT_STEPS_MAX steps");
    }
    pub const fn mod_int(self: i32, y: i32) i32 {
        return (self % y + y) % y;
    }
}

/// Specification of [`pow_int`] on `u32` modulo `2^32`.
pub spec fn pow_u32(x: u32, n: u32) u32
    decreases n
{
    if n == 0 {
        return 1;
    }
    return pow_u32(x, n - 1).wrapping_mul(x);
}

extend u32 as PowSqrtMod {
    pub const fn pow_int(self: u32, y: u32) u32
        panics if false
        ensures |r| r == pow_u32(self, y)
        decreases y
    {
        if y == 0 {
            return 1;
        }
        let mut result = self;
        assert pow_u32(self, 0) == 1 by {};
        let mut i: u32 = 1;
        while i < y
            invariant 1 <= i && i <= y && result == pow_u32(self, i)
            decreases y - i
        {
            result = result.wrapping_mul(self);
            i += 1;
        }
        return result;
    }
    pub const fn sqrt_int(self: u32) u32
        panics if false
        ensures |r| r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
        decreases 0
    {
        if self <= 1 {
            return self;
        }
        ghost let s = isqrt_search(self as int, 0, 65536);
        newton_init(self as int, s);
        pow2_31();
        let mut next = self >> 1;
        for step in 0..SQRT_INT_STEPS_MAX
            invariant 0 <= step && step <= 31
            invariant next >= 1 && next <= self >> 1
            invariant self >= 4 ==> next >= 2
            invariant next as int >= s && next as int - s < pow2_int(31 - step as int)
        {
            let current = next;
            let q = self / current;
            div_bounds_u32(self, current);
            newton_sum_bound(self as int, current as int, q as int);
            next = current + q >> 1;
            newton_step(self as int, s, current as int, q as int, next as int);
            if next >= current {
                return current;
            }
            assert step < 31 by {
                if step == 31 {
                    assert pow2_int(0) == 1 by {};
                }
            };
            assert pow2_int(31 - step as int) == 2 * pow2_int(30 - step as int) by {};
        }
        panic("sqrt_int: Newton's method did not converge within SQRT_INT_STEPS_MAX steps");
    }
    pub const fn mod_int(self: u32, y: u32) u32 {
        return self - y * (self / y);
    }
}
