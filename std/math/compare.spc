// Comparisons and ULP steps: exact and ordered component tests, epsilon and ULP tests on scalars, vectors
// and matrices, and float steps by ULPs. Floats compare IEEE. The epsilon tests come in two kinds:
// `equal_eps` is `|x - y| <= eps`, `epsilon_equal` is `|x - y| < eps`.
import std::float as sf;
import std::int as si;
import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;

/// A value the exact `equal` and `not_equal` take: a vector of any element type, a matrix, or a
/// quaternion.
pub interface Relational: Copy {
    /// `Vec<bool, N>` for a vector, `Vec<bool, C>` (one per column) for a matrix.
    type Bools;
    const fn equal(self: Self, y: Self) Self::Bools
        panics if false;
    const fn not_equal(self: Self, y: Self) Self::Bools
        panics if false;
}

/// `x[i] == y[i]` per component; per column of a matrix, all of its components.
pub const fn equal<G: Relational>(x: G, y: G) G::Bools
    panics if false
{
    return x.equal(y);
}

/// `x[i] != y[i]` per component; per column of a matrix, any of its components.
pub const fn not_equal<G: Relational>(x: G, y: G) G::Bools
    panics if false
{
    return x.not_equal(y);
}

/// A value `less_than`, `less_than_equal`, `greater_than` and `greater_than_equal` take: a vector of
/// numbers, or a quaternion. Its results are `Relational`'s `Bools`.
pub interface Ordered: Relational {
    const fn less_than(self: Self, y: Self) Self::Bools
        panics if false;
    const fn less_than_equal(self: Self, y: Self) Self::Bools
        panics if false;
    const fn greater_than(self: Self, y: Self) Self::Bools
        panics if false;
    const fn greater_than_equal(self: Self, y: Self) Self::Bools
        panics if false;
}

/// `x[i] < y[i]` per component (false where either is NaN).
pub const fn less_than<G: Ordered>(x: G, y: G) G::Bools
    panics if false
{
    return x.less_than(y);
}

/// `x[i] <= y[i]` per component.
pub const fn less_than_equal<G: Ordered>(x: G, y: G) G::Bools
    panics if false
{
    return x.less_than_equal(y);
}

/// `x[i] > y[i]` per component.
pub const fn greater_than<G: Ordered>(x: G, y: G) G::Bools
    panics if false
{
    return x.greater_than(y);
}

/// `x[i] >= y[i]` per component.
pub const fn greater_than_equal<G: Ordered>(x: G, y: G) G::Bools
    panics if false
{
    return x.greater_than_equal(y);
}

/// True when a component is true.
pub const fn any<const N: usize>(v: Vec<bool, N>) bool
    ensures |r| r == exists i in 0..N { v.e[i] }
    panics if false
{
    let mut r = false;
    for i in 0..N
        invariant r == exists k in 0..i { v.e[k] }
    {
        r = r || unsafe v.e[i];
    }
    return r;
}

/// True when every component is true.
pub const fn all<const N: usize>(v: Vec<bool, N>) bool
    ensures |r| r == forall i in 0..N { v.e[i] }
    panics if false
{
    let mut r = true;
    for i in 0..N
        invariant r == forall k in 0..i { v.e[k] }
    {
        r = r && unsafe v.e[i];
    }
    return r;
}

/// Each component negated.
pub const fn not_<const N: usize>(v: Vec<bool, N>) Vec<bool, N>
    ensures |r| forall i in 0..N { r.e[i] == !v.e[i] }
    panics if false
{
    let mut r = v;
    for i in 0..N
        invariant forall k in 0..i { r.e[k] == !v.e[k] }
    {
        unsafe {
            r.e[i] = !v.e[i];
        }
    }
    return r;
}

/// A value `equal_eps` and `not_equal_eps` take with an epsilon of type `E`: a scalar with a `T`, a
/// vector with a `T` or a vector, a matrix with a `T` or a `Vec<T, C>` (one per column), or a quaternion
/// with a `T`.
pub interface EqualEps<E>: Copy {
    /// `bool` for a scalar, `Vec<bool, N>` for a vector, `Vec<bool, C>` for a matrix.
    type Bools;
    fn equal_eps(self: Self, y: Self, eps: E) Self::Bools;
    fn not_equal_eps(self: Self, y: Self, eps: E) Self::Bools;
}

/// `abs(x - y) <= epsilon` per component; per column of a matrix, all of its components against that
/// column's epsilon. A NaN compares unequal. An 8- or 16-bit integer scalar subtracts in `i64`, without
/// wrapping; a vector's components and a wider unsigned scalar wrap, and `abs` of an unsigned value is
/// the value (`equal_eps(0u32, 1u32, 1u32)` is false). A quaternion compares strictly
/// (`abs(x - y) < epsilon`).
pub fn equal_eps<E, G: EqualEps<E>>(x: G, y: G, eps: E) G::Bools {
    return x.equal_eps(y, eps);
}

/// `abs(x - y) > epsilon` per component; per column of a matrix, any of its components. A NaN compares
/// equal (the test is false).
pub fn not_equal_eps<E, G: EqualEps<E>>(x: G, y: G, eps: E) G::Bools {
    return x.not_equal_eps(y, eps);
}

/// A value `epsilon_equal` and `epsilon_not_equal` take with an epsilon of type `E`: an f32 or f64
/// scalar with a `T`, a vector of numbers with a `T` or a vector, or a quaternion with a `T`.
pub interface EpsilonEqual<E>: Copy {
    /// `bool` for a scalar, `Vec<bool, N>` for a vector.
    type Bools;
    fn epsilon_equal(self: Self, y: Self, eps: E) Self::Bools;
    fn epsilon_not_equal(self: Self, y: Self, eps: E) Self::Bools;
}

/// `abs(x - y) < epsilon` per component (strict, unlike `equal_eps`).
pub fn epsilon_equal<E, G: EpsilonEqual<E>>(x: G, y: G, eps: E) G::Bools {
    return x.epsilon_equal(y, eps);
}

/// `abs(x - y) >= epsilon` per component.
pub fn epsilon_not_equal<E, G: EpsilonEqual<E>>(x: G, y: G, eps: E) G::Bools {
    return x.epsilon_not_equal(y, eps);
}

/// A value `equal_ulps` and `not_equal_ulps` take with a ULP count of type `U`: an f32 or f64 scalar
/// with an `i32`, a vector with an `i32` or a `Vec<i32, N>`, a matrix with an `i32` or a `Vec<i32, C>`
/// (one per column).
pub interface EqualUlps<U>: Copy {
    /// `bool` for a scalar, `Vec<bool, N>` for a vector, `Vec<bool, C>` for a matrix.
    type Bools;
    fn equal_ulps(self: Self, y: Self, max_ulps: U) Self::Bools;
    fn not_equal_ulps(self: Self, y: Self, max_ulps: U) Self::Bools;
}

/// True when x and y have the same sign and their bit patterns differ by at most `max_ulps`. Signs
/// differ: a scalar gives false (-0 and +0 differ), a vector component gives true when only the sign bit
/// differs (-0 equals +0, and -1 equals 1). Per column of a matrix, all of its components.
pub fn equal_ulps<U, G: EqualUlps<U>>(x: G, y: G, max_ulps: U) G::Bools {
    return x.equal_ulps(y, max_ulps);
}

/// The negation of `equal_ulps` per component; per column of a matrix, any of its components.
pub fn not_equal_ulps<U, G: EqualUlps<U>>(x: G, y: G, max_ulps: U) G::Bools {
    return x.not_equal_ulps(y, max_ulps);
}

/// Each component's next value toward the largest finite value (`T::max_finite()`), so the largest
/// finite value and +inf give the largest finite value.
pub fn next_float<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).next_after(T::max_finite()));
    }
    return r;
}

/// Each component's next value toward the smallest positive normal value (`T::min_positive()`): values
/// above it step down, values below it (zero, subnormals, negative values) step up.
pub fn prev_float<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).next_after(T::min_positive()));
    }
    return r;
}

/// A value `next_float_ulps` and `prev_float_ulps` take with a ULP count of type `U`: an f32 or f64
/// scalar with an `i32`, a vector with an `i32` or a `Vec<i32, N>`.
pub interface FloatUlps<U>: Copy {
    fn next_float_ulps(self: Self, ulps: U) Self;
    fn prev_float_ulps(self: Self, ulps: U) Self;
}

/// `next_float` applied `ulps` times per component. Panics: a negative count.
pub fn next_float_ulps<U, G: FloatUlps<U>>(x: G, ulps: U) G {
    return x.next_float_ulps(ulps);
}

/// `prev_float` applied `ulps` times per component. Panics: a negative count.
pub fn prev_float_ulps<U, G: FloatUlps<U>>(x: G, ulps: U) G {
    return x.prev_float_ulps(ulps);
}

/// A value `float_distance` takes: an f32, f64 or `Float<E, F>` scalar or vector.
pub interface FloatDistance: Copy {
    /// `i32` for f32, `i64` for f64, `Int<1 + E + F>` for `Float<E, F>`; a vector of those for a vector.
    type Distance;
    fn float_distance(self: Self, y: Self) Self::Distance;
}

/// `abs(xi - yi)` per component, with xi and yi the bit patterns as signed integers. Opposite signs far
/// apart overflow: a trap in a profile with overflow checks.
pub fn float_distance<G: FloatDistance>(x: G, y: G) G::Distance {
    return x.float_distance(y);
}

// `x >= 0 ? x : -x` for a signed type or a float (-0 stays -0), `x` for an unsigned one.
fn scalar_abs<T: Scalar>(x: T) T {
    if !T::is_signed() || x.greater_equal(T::zero()) {
        return x;
    }
    return -x;
}

// The scalar ULP test: false on different signs (`ulp_distance` is then past every count).
fn scalar_equal_ulps<T: Float>(x: T, y: T, max_ulps: i32) bool {
    return max_ulps >= 0 && x.ulp_distance(y) <= max_ulps as u64;
}

// The ULP test of one vector component: on different signs, equal mantissas and exponents.
fn component_equal_ulps<T: Float>(x: T, y: T, max_ulps: i32) bool {
    let d = x.ulp_distance(y);
    if d == u64::MAX {
        return x.abs().ulp_distance(y.abs()) == 0;
    }
    return max_ulps >= 0 && d <= max_ulps as u64;
}

// `x` moved `n` times to its next value toward `toward`.
fn step_ulps<T: Float>(x: T, n: i32, toward: T) T {
    assert(n >= 0, "next_float_ulps / prev_float_ulps: negative ULP count");
    let mut t = x;
    for _ in 0..n {
        t = t.next_after(toward);
    }
    return t;
}

extend<T: Elem, const N: usize> Vec<T, N> as Relational {
    type Bools = Vec<bool, N>;
    pub const fn equal(self: Vec<T, N>, y: Vec<T, N>) Vec<bool, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].equal(y.e[i]) }
    {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].equal(y.e[k]) }
        {
            unsafe {
                r.e[i] = self.e[i].equal(y.e[i]);
            }
        }
        return r;
    }
    pub const fn not_equal(self: Vec<T, N>, y: Vec<T, N>) Vec<bool, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].not_equal(y.e[i]) }
    {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].not_equal(y.e[k]) }
        {
            unsafe {
                r.e[i] = self.e[i].not_equal(y.e[i]);
            }
        }
        return r;
    }
}

/// Recursive element-wise equality over the first `n` rows of two columns.
pub spec fn col_all_eq<T: Scalar, const R: usize>(a: Vec<T, R>, b: Vec<T, R>, n: usize) bool
    requires n <= R
    decreases n
{
    if n == 0 {
        return true;
    }
    return col_all_eq(a, b, n - 1) && a.e[n - 1].equal(b.e[n - 1]);
}

/// Recursive element-wise inequality over the first `n` rows of two columns.
pub spec fn col_any_neq<T: Scalar, const R: usize>(a: Vec<T, R>, b: Vec<T, R>, n: usize) bool
    requires n <= R
    decreases n
{
    if n == 0 {
        return false;
    }
    return col_any_neq(a, b, n - 1) || a.e[n - 1].not_equal(b.e[n - 1]);
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Relational {
    type Bools = Vec<bool, C>;
    pub const fn equal(self: Mat<T, C, R>, y: Mat<T, C, R>) Vec<bool, C>
        ensures |r| forall i in 0..C { r.e[i] == col_all_eq(self.c[i], y.c[i], R) }
        ensures |r| forall i in 0..C { r.e[i] ==> forall j in 0..R { self.c[i].e[j].equal(y.c[i].e[j]) } }
    {
        let mut r = Vec::<bool, C>::splat(true);
        for i in 0..C
            invariant forall k in 0..i { r.e[k] == col_all_eq(self.c[k], y.c[k], R) }
            invariant forall k in 0..i { r.e[k] ==> forall j in 0..R { self.c[k].e[j].equal(y.c[k].e[j]) } }
        {
            let mut b = true;
            for j in 0..R
                invariant b == col_all_eq(self.c[i], y.c[i], j)
                invariant b ==> forall m in 0..j { self.c[i].e[m].equal(y.c[i].e[m]) }
            {
                b = b && unsafe self.c[i].e[j].equal(y.c[i].e[j]);
            }
            unsafe {
                r.e[i] = b;
            }
        }
        return r;
    }
    pub const fn not_equal(self: Mat<T, C, R>, y: Mat<T, C, R>) Vec<bool, C>
        ensures |r| forall i in 0..C { r.e[i] == col_any_neq(self.c[i], y.c[i], R) }
        ensures |r| forall i in 0..C { !r.e[i] ==> forall j in 0..R { !self.c[i].e[j].not_equal(y.c[i].e[j]) } }
    {
        let mut r = Vec::<bool, C>::splat(true);
        for i in 0..C
            invariant forall k in 0..i { r.e[k] == col_any_neq(self.c[k], y.c[k], R) }
            invariant forall k in 0..i { !r.e[k] ==> forall j in 0..R { !self.c[k].e[j].not_equal(y.c[k].e[j]) } }
        {
            let mut b = false;
            for j in 0..R
                invariant b == col_any_neq(self.c[i], y.c[i], j)
                invariant !b ==> forall m in 0..j { !self.c[i].e[m].not_equal(y.c[i].e[m]) }
            {
                b = b || unsafe self.c[i].e[j].not_equal(y.c[i].e[j]);
            }
            unsafe {
                r.e[i] = b;
            }
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Ordered {
    pub const fn less_than(self: Vec<T, N>, y: Vec<T, N>) Vec<bool, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].less(y.e[i]) }
    {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].less(y.e[k]) }
        {
            unsafe {
                r.e[i] = self.e[i].less(y.e[i]);
            }
        }
        return r;
    }
    pub const fn less_than_equal(self: Vec<T, N>, y: Vec<T, N>) Vec<bool, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].less_equal(y.e[i]) }
    {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].less_equal(y.e[k]) }
        {
            unsafe {
                r.e[i] = self.e[i].less_equal(y.e[i]);
            }
        }
        return r;
    }
    pub const fn greater_than(self: Vec<T, N>, y: Vec<T, N>) Vec<bool, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].greater(y.e[i]) }
    {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].greater(y.e[k]) }
        {
            unsafe {
                r.e[i] = self.e[i].greater(y.e[i]);
            }
        }
        return r;
    }
    pub const fn greater_than_equal(self: Vec<T, N>, y: Vec<T, N>) Vec<bool, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i].greater_equal(y.e[i]) }
    {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k].greater_equal(y.e[k]) }
        {
            unsafe {
                r.e[i] = self.e[i].greater_equal(y.e[i]);
            }
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as EqualEps<Vec<T, N>> {
    type Bools = Vec<bool, N>;
    pub fn equal_eps(self: Vec<T, N>, y: Vec<T, N>, eps: Vec<T, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N {
            unsafe {
                r.e[i] = scalar_abs(self.e[i] - y.e[i]).less_equal(eps.e[i]);
            }
        }
        return r;
    }
    pub fn not_equal_eps(self: Vec<T, N>, y: Vec<T, N>, eps: Vec<T, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N {
            unsafe {
                r.e[i] = scalar_abs(self.e[i] - y.e[i]).greater(eps.e[i]);
            }
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as EqualEps<T> {
    type Bools = Vec<bool, N>;
    pub fn equal_eps(self: Vec<T, N>, y: Vec<T, N>, eps: T) Vec<bool, N> {
        return self.equal_eps(y, Vec::<T, N>::splat(eps));
    }
    pub fn not_equal_eps(self: Vec<T, N>, y: Vec<T, N>, eps: T) Vec<bool, N> {
        return self.not_equal_eps(y, Vec::<T, N>::splat(eps));
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as EqualEps<Vec<T, C>> {
    type Bools = Vec<bool, C>;
    pub fn equal_eps(self: Mat<T, C, R>, y: Mat<T, C, R>, eps: Vec<T, C>) Vec<bool, C> {
        let mut r = Vec::<bool, C>::splat(true);
        for i in 0..C {
            unsafe {
                r.e[i] = all(self.c[i].equal_eps(y.c[i], eps.e[i]));
            }
        }
        return r;
    }
    pub fn not_equal_eps(self: Mat<T, C, R>, y: Mat<T, C, R>, eps: Vec<T, C>) Vec<bool, C> {
        let mut r = Vec::<bool, C>::splat(true);
        for i in 0..C {
            unsafe {
                r.e[i] = any(self.c[i].not_equal_eps(y.c[i], eps.e[i]));
            }
        }
        return r;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as EqualEps<T> {
    type Bools = Vec<bool, C>;
    pub fn equal_eps(self: Mat<T, C, R>, y: Mat<T, C, R>, eps: T) Vec<bool, C> {
        return self.equal_eps(y, Vec::<T, C>::splat(eps));
    }
    pub fn not_equal_eps(self: Mat<T, C, R>, y: Mat<T, C, R>, eps: T) Vec<bool, C> {
        return self.not_equal_eps(y, Vec::<T, C>::splat(eps));
    }
}

extend<T: Scalar> T as EqualEps<T> {
    type Bools = bool;
    pub fn equal_eps(self: T, y: T, eps: T) bool {
        if promotes::<T>() {
            return scalar_abs(self.cast::<i64>() - y.cast::<i64>()) <= eps.cast::<i64>();
        }
        return scalar_abs(self - y).less_equal(eps);
    }
    pub fn not_equal_eps(self: T, y: T, eps: T) bool {
        if promotes::<T>() {
            return scalar_abs(self.cast::<i64>() - y.cast::<i64>()) > eps.cast::<i64>();
        }
        return scalar_abs(self - y).greater(eps);
    }
}

// An 8- or 16-bit integer scalar subtracts in `i64`, so `x - y` does not wrap.
fn promotes<T: Scalar>() bool {
    return !T::is_float() && sizeof(T) < 4;
}

extend<T: Scalar, const N: usize> Vec<T, N> as EpsilonEqual<Vec<T, N>> {
    type Bools = Vec<bool, N>;
    pub fn epsilon_equal(self: Vec<T, N>, y: Vec<T, N>, eps: Vec<T, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N {
            unsafe {
                r.e[i] = scalar_abs(self.e[i] - y.e[i]).less(eps.e[i]);
            }
        }
        return r;
    }
    pub fn epsilon_not_equal(self: Vec<T, N>, y: Vec<T, N>, eps: Vec<T, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N {
            unsafe {
                r.e[i] = scalar_abs(self.e[i] - y.e[i]).greater_equal(eps.e[i]);
            }
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as EpsilonEqual<T> {
    type Bools = Vec<bool, N>;
    pub fn epsilon_equal(self: Vec<T, N>, y: Vec<T, N>, eps: T) Vec<bool, N> {
        return self.epsilon_equal(y, Vec::<T, N>::splat(eps));
    }
    pub fn epsilon_not_equal(self: Vec<T, N>, y: Vec<T, N>, eps: T) Vec<bool, N> {
        return self.epsilon_not_equal(y, Vec::<T, N>::splat(eps));
    }
}

extend<T: Float> T as EpsilonEqual<T> {
    type Bools = bool;
    pub fn epsilon_equal(self: T, y: T, eps: T) bool {
        return scalar_abs(self - y).less(eps);
    }
    pub fn epsilon_not_equal(self: T, y: T, eps: T) bool {
        return scalar_abs(self - y).greater_equal(eps);
    }
}

extend<T: Float, const N: usize> Vec<T, N> as EqualUlps<Vec<i32, N>> {
    type Bools = Vec<bool, N>;
    pub fn equal_ulps(self: Vec<T, N>, y: Vec<T, N>, max_ulps: Vec<i32, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(false);
        for i in 0..N {
            unsafe {
                r.e[i] = component_equal_ulps(self.e[i], y.e[i], max_ulps.e[i]);
            }
        }
        return r;
    }
    pub fn not_equal_ulps(self: Vec<T, N>, y: Vec<T, N>, max_ulps: Vec<i32, N>) Vec<bool, N> {
        return not_(self.equal_ulps(y, max_ulps));
    }
}

extend<T: Float, const N: usize> Vec<T, N> as EqualUlps<i32> {
    type Bools = Vec<bool, N>;
    pub fn equal_ulps(self: Vec<T, N>, y: Vec<T, N>, max_ulps: i32) Vec<bool, N> {
        return self.equal_ulps(y, Vec::<i32, N>::splat(max_ulps));
    }
    pub fn not_equal_ulps(self: Vec<T, N>, y: Vec<T, N>, max_ulps: i32) Vec<bool, N> {
        return self.not_equal_ulps(y, Vec::<i32, N>::splat(max_ulps));
    }
}

extend<T: Float, const C: usize, const R: usize> Mat<T, C, R> as EqualUlps<Vec<i32, C>> {
    type Bools = Vec<bool, C>;
    pub fn equal_ulps(self: Mat<T, C, R>, y: Mat<T, C, R>, max_ulps: Vec<i32, C>) Vec<bool, C> {
        let mut r = Vec::<bool, C>::splat(true);
        for i in 0..C {
            unsafe {
                r.e[i] = all(self.c[i].equal_ulps(y.c[i], max_ulps.e[i]));
            }
        }
        return r;
    }
    pub fn not_equal_ulps(self: Mat<T, C, R>, y: Mat<T, C, R>, max_ulps: Vec<i32, C>) Vec<bool, C> {
        let mut r = Vec::<bool, C>::splat(true);
        for i in 0..C {
            unsafe {
                r.e[i] = any(self.c[i].not_equal_ulps(y.c[i], max_ulps.e[i]));
            }
        }
        return r;
    }
}

extend<T: Float, const C: usize, const R: usize> Mat<T, C, R> as EqualUlps<i32> {
    type Bools = Vec<bool, C>;
    pub fn equal_ulps(self: Mat<T, C, R>, y: Mat<T, C, R>, max_ulps: i32) Vec<bool, C> {
        return self.equal_ulps(y, Vec::<i32, C>::splat(max_ulps));
    }
    pub fn not_equal_ulps(self: Mat<T, C, R>, y: Mat<T, C, R>, max_ulps: i32) Vec<bool, C> {
        return self.not_equal_ulps(y, Vec::<i32, C>::splat(max_ulps));
    }
}

extend<T: Float> T as EqualUlps<i32> {
    type Bools = bool;
    pub fn equal_ulps(self: T, y: T, max_ulps: i32) bool {
        return scalar_equal_ulps(self, y, max_ulps);
    }
    pub fn not_equal_ulps(self: T, y: T, max_ulps: i32) bool {
        return !scalar_equal_ulps(self, y, max_ulps);
    }
}

extend<T: Float, const N: usize> Vec<T, N> as FloatUlps<Vec<i32, N>> {
    pub fn next_float_ulps(self: Vec<T, N>, ulps: Vec<i32, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            unsafe {
                r.e[i] = step_ulps(self.e[i], ulps.e[i], T::max_finite());
            }
        }
        return r;
    }
    pub fn prev_float_ulps(self: Vec<T, N>, ulps: Vec<i32, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            unsafe {
                r.e[i] = step_ulps(self.e[i], ulps.e[i], T::min_positive());
            }
        }
        return r;
    }
}

extend<T: Float, const N: usize> Vec<T, N> as FloatUlps<i32> {
    pub fn next_float_ulps(self: Vec<T, N>, ulps: i32) Vec<T, N> {
        return self.next_float_ulps(Vec::<i32, N>::splat(ulps));
    }
    pub fn prev_float_ulps(self: Vec<T, N>, ulps: i32) Vec<T, N> {
        return self.prev_float_ulps(Vec::<i32, N>::splat(ulps));
    }
}

extend<T: Float> T as FloatUlps<i32> {
    pub fn next_float_ulps(self: T, ulps: i32) T {
        return step_ulps(self, ulps, T::max_finite());
    }
    pub fn prev_float_ulps(self: T, ulps: i32) T {
        return step_ulps(self, ulps, T::min_positive());
    }
}

extend f32 as FloatDistance {
    type Distance = i32;
    pub fn float_distance(self: f32, y: f32) i32 {
        return scalar_abs(f32_bits(self) as i32 - f32_bits(y) as i32);
    }
}

extend f64 as FloatDistance {
    type Distance = i64;
    pub fn float_distance(self: f64, y: f64) i64 {
        return scalar_abs(f64_bits(self) as i64 - f64_bits(y) as i64);
    }
}

// A `Float<E, F>`'s distance is its bits as an `Int<1 + E + F>`.
extend<const E: usize, const F: usize, const FAM: sf::FloatFamily> sf::Float<E, F, FAM> as FloatDistance {
    type Distance = si::Int<{1 + E + F}>;
    pub fn float_distance(self: sf::Float<E, F, FAM>, y: sf::Float<E, F, FAM>) si::Int<{1 + E + F}> {
        return scalar_abs(self.bits_int() - y.bits_int());
    }
}

extend<const N: usize> Vec<f32, N> as FloatDistance {
    type Distance = Vec<i32, N>;
    pub fn float_distance(self: Vec<f32, N>, y: Vec<f32, N>) Vec<i32, N> {
        let mut r = Vec::<i32, N>::zero();
        for i in 0..N {
            unsafe {
                r.e[i] = self.e[i].float_distance(y.e[i]);
            }
        }
        return r;
    }
}

extend<const N: usize> Vec<f64, N> as FloatDistance {
    type Distance = Vec<i64, N>;
    pub fn float_distance(self: Vec<f64, N>, y: Vec<f64, N>) Vec<i64, N> {
        let mut r = Vec::<i64, N>::zero();
        for i in 0..N {
            unsafe {
                r.e[i] = self.e[i].float_distance(y.e[i]);
            }
        }
        return r;
    }
}

// The vectors of the std float aliases (a conformance cannot target `Vec<Float<E, F>, N>` for every format).
extend<const N: usize> Vec<sf::f16, N> as FloatDistance {
    type Distance = Vec<si::Int<16>, N>;
    pub fn float_distance(self: Vec<sf::f16, N>, y: Vec<sf::f16, N>) Vec<si::Int<16>, N> {
        let mut r = Vec::<si::Int<16>, N>::zero();
        for i in 0..N {
            unsafe {
                r.e[i] = self.e[i].float_distance(y.e[i]);
            }
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::bf16, N> as FloatDistance {
    type Distance = Vec<si::Int<16>, N>;
    pub fn float_distance(self: Vec<sf::bf16, N>, y: Vec<sf::bf16, N>) Vec<si::Int<16>, N> {
        let mut r = Vec::<si::Int<16>, N>::zero();
        for i in 0..N {
            unsafe {
                r.e[i] = self.e[i].float_distance(y.e[i]);
            }
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f128, N> as FloatDistance {
    type Distance = Vec<si::Int<128>, N>;
    pub fn float_distance(self: Vec<sf::f128, N>, y: Vec<sf::f128, N>) Vec<si::Int<128>, N> {
        let mut r = Vec::<si::Int<128>, N>::zero();
        for i in 0..N {
            unsafe {
                r.e[i] = self.e[i].float_distance(y.e[i]);
            }
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f256, N> as FloatDistance {
    type Distance = Vec<si::Int<256>, N>;
    pub fn float_distance(self: Vec<sf::f256, N>, y: Vec<sf::f256, N>) Vec<si::Int<256>, N> {
        let mut r = Vec::<si::Int<256>, N>::zero();
        for i in 0..N {
            unsafe {
                r.e[i] = self.e[i].float_distance(y.e[i]);
            }
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f8e5m2, N> as FloatDistance {
    type Distance = Vec<si::Int<8>, N>;
    pub fn float_distance(self: Vec<sf::f8e5m2, N>, y: Vec<sf::f8e5m2, N>) Vec<si::Int<8>, N> {
        let mut r = Vec::<si::Int<8>, N>::zero();
        for i in 0..N {
            unsafe {
                r.e[i] = self.e[i].float_distance(y.e[i]);
            }
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f8e4m3fn, N> as FloatDistance {
    type Distance = Vec<si::Int<8>, N>;
    pub fn float_distance(self: Vec<sf::f8e4m3fn, N>, y: Vec<sf::f8e4m3fn, N>) Vec<si::Int<8>, N> {
        let mut r = Vec::<si::Int<8>, N>::zero();
        for i in 0..N {
            unsafe {
                r.e[i] = self.e[i].float_distance(y.e[i]);
            }
        }
        return r;
    }
}
