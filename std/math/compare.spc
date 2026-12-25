// Component-wise comparisons, boolean reductions, epsilon/ULP tolerances, and ULP stepping.
// Floating-point comparisons follow IEEE semantics (NaN is unordered).
// Inclusive epsilon checks (`equal_eps`) test `|x - y| <= eps`; strict checks (`epsilon_equal`) test `|x - y| < eps`.

import std::float as sf;
import std::int as si;
import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;

/// Types supporting exact component-wise equality via [`equal`] and [`not_equal`].
pub interface Relational: Copy {
    /// Boolean result mask matching `Self`'s shape (per column for matrices).
    type Bools;
    /// Returns `self == y` per component (or per column for matrices).
    const fn equal(self: Self, y: Self) Self::Bools
        panics if false;
    /// Returns `self != y` per component (or per column for matrices).
    const fn not_equal(self: Self, y: Self) Self::Bools
        panics if false;
}

/// Returns `x[i] == y[i]` per component, or all-components-equal per column for matrices.
pub const fn equal<G: Relational>(x: G, y: G) G::Bools
    panics if false
{
    return x.equal(y);
}

/// Returns `x[i] != y[i]` per component, or any-component-unequal per column for matrices.
pub const fn not_equal<G: Relational>(x: G, y: G) G::Bools
    panics if false
{
    return x.not_equal(y);
}

/// Types supporting ordered component-wise comparisons: numeric vectors and quaternions.
pub interface Ordered: Relational {
    /// Returns `self < y` per component.
    const fn less_than(self: Self, y: Self) Self::Bools
        panics if false;
    /// Returns `self <= y` per component.
    const fn less_than_equal(self: Self, y: Self) Self::Bools
        panics if false;
    /// Returns `self > y` per component.
    const fn greater_than(self: Self, y: Self) Self::Bools
        panics if false;
    /// Returns `self >= y` per component.
    const fn greater_than_equal(self: Self, y: Self) Self::Bools
        panics if false;
}

/// Returns `x[i] < y[i]` per component (`false` when either operand is NaN).
pub const fn less_than<G: Ordered>(x: G, y: G) G::Bools
    panics if false
{
    return x.less_than(y);
}

/// Returns `x[i] <= y[i]` per component.
pub const fn less_than_equal<G: Ordered>(x: G, y: G) G::Bools
    panics if false
{
    return x.less_than_equal(y);
}

/// Returns `x[i] > y[i]` per component.
pub const fn greater_than<G: Ordered>(x: G, y: G) G::Bools
    panics if false
{
    return x.greater_than(y);
}

/// Returns `x[i] >= y[i]` per component.
pub const fn greater_than_equal<G: Ordered>(x: G, y: G) G::Bools
    panics if false
{
    return x.greater_than_equal(y);
}

/// Returns `true` if at least one component of `v` is `true`.
pub const fn any<const N: usize>(v: Vec<bool, N>) bool
    ensures |r| r == exists i in 0..N { v.e[i] }
    panics if false
{
    let mut r = false;
    for i in 0..N
        invariant r == exists k in 0..i { v.e[k] }
    {
        r = r || v.e[i];
    }
    return r;
}

/// Returns `true` if every component of `v` is `true`.
pub const fn all<const N: usize>(v: Vec<bool, N>) bool
    ensures |r| r == forall i in 0..N { v.e[i] }
    panics if false
{
    let mut r = true;
    for i in 0..N
        invariant r == forall k in 0..i { v.e[k] }
    {
        r = r && v.e[i];
    }
    return r;
}

/// Returns the logical negation of each component of `v`.
pub const fn not_<const N: usize>(v: Vec<bool, N>) Vec<bool, N>
    ensures |r| forall i in 0..N { r.e[i] == !v.e[i] }
    panics if false
{
    let mut r = v;
    for i in 0..N
        invariant forall k in 0..i { r.e[k] == !v.e[k] }
    {
        r.e[i] = !v.e[i];
    }
    return r;
}

/// Types supporting inclusive epsilon comparisons via [`equal_eps`] and [`not_equal_eps`].
pub interface EqualEps<E>: Copy {
    /// Boolean result mask matching `Self`'s shape.
    type Bools;
    /// Returns whether `self` and `y` are within `eps` (inclusive).
    fn equal_eps(self: Self, y: Self, eps: E) Self::Bools;
    /// Returns whether `self` and `y` differ by more than `eps`.
    fn not_equal_eps(self: Self, y: Self, eps: E) Self::Bools;
}

/// Returns `abs(x - y) <= eps` per component (all components per column for matrices; strict `<` for quaternions).
///
/// NaN compares unequal. 8- and 16-bit integer scalars widen to `i64`; wider unsigned scalars and integer vectors wrap.
pub fn equal_eps<E, G: EqualEps<E>>(x: G, y: G, eps: E) G::Bools {
    return x.equal_eps(y, eps);
}

/// Returns `abs(x - y) > eps` per component (any component per column for matrices; NaN yields `false`).
pub fn not_equal_eps<E, G: EqualEps<E>>(x: G, y: G, eps: E) G::Bools {
    return x.not_equal_eps(y, eps);
}

/// Types supporting strict epsilon comparisons via [`epsilon_equal`] and [`epsilon_not_equal`].
pub interface EpsilonEqual<E>: Copy {
    /// Boolean result mask matching `Self`'s shape.
    type Bools;
    /// Returns `abs(self - y) < eps` per component.
    fn epsilon_equal(self: Self, y: Self, eps: E) Self::Bools;
    /// Returns `abs(self - y) >= eps` per component.
    fn epsilon_not_equal(self: Self, y: Self, eps: E) Self::Bools;
}

/// Returns `abs(x - y) < eps` per component (strict inequality, unlike [`equal_eps`]).
pub fn epsilon_equal<E, G: EpsilonEqual<E>>(x: G, y: G, eps: E) G::Bools {
    return x.epsilon_equal(y, eps);
}

/// Returns `abs(x - y) >= eps` per component.
pub fn epsilon_not_equal<E, G: EpsilonEqual<E>>(x: G, y: G, eps: E) G::Bools {
    return x.epsilon_not_equal(y, eps);
}

/// Types supporting ULP-tolerance comparisons via [`equal_ulps`] and [`not_equal_ulps`].
pub interface EqualUlps<U>: Copy {
    /// Boolean result mask matching `Self`'s shape.
    type Bools;
    /// Returns whether `self` and `y` agree within `max_ulps`.
    fn equal_ulps(self: Self, y: Self, max_ulps: U) Self::Bools;
    /// Returns the negation of `equal_ulps`.
    fn not_equal_ulps(self: Self, y: Self, max_ulps: U) Self::Bools;
}

/// Returns `true` when `x` and `y` have matching signs and differ by at most `max_ulps` ULPs.
///
/// Opposite signs return `false` for scalars (`-0.0` vs `+0.0` is `false`), and `true` for vector components only when
/// magnitudes match identically. Matrices test all components in each column.
pub fn equal_ulps<U, G: EqualUlps<U>>(x: G, y: G, max_ulps: U) G::Bools {
    return x.equal_ulps(y, max_ulps);
}

/// Returns the negation of [`equal_ulps`] per component (any component per column for matrices).
pub fn not_equal_ulps<U, G: EqualUlps<U>>(x: G, y: G, max_ulps: U) G::Bools {
    return x.not_equal_ulps(y, max_ulps);
}

/// Steps each component one representable value toward `T::max_finite()`.
///
/// `T::max_finite()` and `+inf` return `T::max_finite()`.
pub fn next_float<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).next_after(T::max_finite()));
    }
    return r;
}

/// Steps each component one representable value toward `T::min_positive()`.
///
/// Values above `T::min_positive()` step down; values below it (zero, subnormals, negatives) step up.
pub fn prev_float<T: Float, G: Gen<T>>(x: G) G {
    let mut r = x;
    for i in 0..G::len() {
        r.put(i, x.at(i).next_after(T::min_positive()));
    }
    return r;
}

/// Float scalar or vector types supporting multi-ULP stepping via [`next_float_ulps`] and [`prev_float_ulps`].
pub interface FloatUlps<U>: Copy {
    /// Applies [`next_float`] `ulps` times.
    fn next_float_ulps(self: Self, ulps: U) Self;
    /// Applies [`prev_float`] `ulps` times.
    fn prev_float_ulps(self: Self, ulps: U) Self;
}

/// Applies [`next_float`] `ulps` times per component.
///
/// Panics: if any count in `ulps` is negative.
pub fn next_float_ulps<U, G: FloatUlps<U>>(x: G, ulps: U) G {
    return x.next_float_ulps(ulps);
}

/// Applies [`prev_float`] `ulps` times per component.
///
/// Panics: if any count in `ulps` is negative.
pub fn prev_float_ulps<U, G: FloatUlps<U>>(x: G, ulps: U) G {
    return x.prev_float_ulps(ulps);
}

/// Float scalar or vector types supporting [`float_distance`].
pub interface FloatDistance: Copy {
    /// Same-shape signed integer type holding the bit-pattern distance.
    type Distance;
    /// Returns `abs(bits_int(self) - bits_int(y))` per component.
    fn float_distance(self: Self, y: Self) Self::Distance;
}

/// Returns `abs(xi - yi)` per component where `xi` and `yi` are signed integer bit patterns.
///
/// Widely separated opposite-sign floats overflow and trap in checked-overflow profiles.
pub fn float_distance<G: FloatDistance>(x: G, y: G) G::Distance {
    return x.float_distance(y);
}

fn scalar_abs<T: Scalar>(x: T) T {
    if !T::is_signed() || x.greater_equal(T::zero()) {
        return x;
    }
    return -x;
}

fn scalar_equal_ulps<T: Float>(x: T, y: T, max_ulps: i32) bool {
    return max_ulps >= 0 && x.ulp_distance(y) <= max_ulps as u64;
}

fn component_equal_ulps<T: Float>(x: T, y: T, max_ulps: i32) bool {
    let d = x.ulp_distance(y);
    if d == u64::MAX {
        return x.abs().ulp_distance(y.abs()) == 0;
    }
    return max_ulps >= 0 && d <= max_ulps as u64;
}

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
            r.e[i] = self.e[i].equal(y.e[i]);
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
            r.e[i] = self.e[i].not_equal(y.e[i]);
        }
        return r;
    }
}

/// Specification of element-wise equality over the first `n` rows of two columns.
pub spec fn col_all_eq<T: Scalar, const R: usize>(a: Vec<T, R>, b: Vec<T, R>, n: usize) bool
    requires n <= R
    decreases n
{
    if n == 0 {
        return true;
    }
    return col_all_eq(a, b, n - 1) && a.e[n - 1].equal(b.e[n - 1]);
}

/// Specification of element-wise inequality over the first `n` rows of two columns.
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
                b = b && self.c[i].e[j].equal(y.c[i].e[j]);
            }
            r.e[i] = b;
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
                b = b || self.c[i].e[j].not_equal(y.c[i].e[j]);
            }
            r.e[i] = b;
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
            r.e[i] = self.e[i].less(y.e[i]);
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
            r.e[i] = self.e[i].less_equal(y.e[i]);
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
            r.e[i] = self.e[i].greater(y.e[i]);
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
            r.e[i] = self.e[i].greater_equal(y.e[i]);
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as EqualEps<Vec<T, N>> {
    type Bools = Vec<bool, N>;
    pub fn equal_eps(self: Vec<T, N>, y: Vec<T, N>, eps: Vec<T, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N {
            r.e[i] = scalar_abs(self.e[i] - y.e[i]).less_equal(eps.e[i]);
        }
        return r;
    }
    pub fn not_equal_eps(self: Vec<T, N>, y: Vec<T, N>, eps: Vec<T, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N {
            r.e[i] = scalar_abs(self.e[i] - y.e[i]).greater(eps.e[i]);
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
            r.e[i] = all(self.c[i].equal_eps(y.c[i], eps.e[i]));
        }
        return r;
    }
    pub fn not_equal_eps(self: Mat<T, C, R>, y: Mat<T, C, R>, eps: Vec<T, C>) Vec<bool, C> {
        let mut r = Vec::<bool, C>::splat(true);
        for i in 0..C {
            r.e[i] = any(self.c[i].not_equal_eps(y.c[i], eps.e[i]));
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

fn promotes<T: Scalar>() bool {
    return !T::is_float() && sizeof(T) < 4;
}

extend<T: Scalar, const N: usize> Vec<T, N> as EpsilonEqual<Vec<T, N>> {
    type Bools = Vec<bool, N>;
    pub fn epsilon_equal(self: Vec<T, N>, y: Vec<T, N>, eps: Vec<T, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N {
            r.e[i] = scalar_abs(self.e[i] - y.e[i]).less(eps.e[i]);
        }
        return r;
    }
    pub fn epsilon_not_equal(self: Vec<T, N>, y: Vec<T, N>, eps: Vec<T, N>) Vec<bool, N> {
        let mut r = Vec::<bool, N>::splat(true);
        for i in 0..N {
            r.e[i] = scalar_abs(self.e[i] - y.e[i]).greater_equal(eps.e[i]);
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
            r.e[i] = component_equal_ulps(self.e[i], y.e[i], max_ulps.e[i]);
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
            r.e[i] = all(self.c[i].equal_ulps(y.c[i], max_ulps.e[i]));
        }
        return r;
    }
    pub fn not_equal_ulps(self: Mat<T, C, R>, y: Mat<T, C, R>, max_ulps: Vec<i32, C>) Vec<bool, C> {
        let mut r = Vec::<bool, C>::splat(true);
        for i in 0..C {
            r.e[i] = any(self.c[i].not_equal_ulps(y.c[i], max_ulps.e[i]));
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
            r.e[i] = step_ulps(self.e[i], ulps.e[i], T::max_finite());
        }
        return r;
    }
    pub fn prev_float_ulps(self: Vec<T, N>, ulps: Vec<i32, N>) Vec<T, N> {
        let mut r = self;
        for i in 0..N {
            r.e[i] = step_ulps(self.e[i], ulps.e[i], T::min_positive());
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
            r.e[i] = self.e[i].float_distance(y.e[i]);
        }
        return r;
    }
}

extend<const N: usize> Vec<f64, N> as FloatDistance {
    type Distance = Vec<i64, N>;
    pub fn float_distance(self: Vec<f64, N>, y: Vec<f64, N>) Vec<i64, N> {
        let mut r = Vec::<i64, N>::zero();
        for i in 0..N {
            r.e[i] = self.e[i].float_distance(y.e[i]);
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f16, N> as FloatDistance {
    type Distance = Vec<si::Int<16>, N>;
    pub fn float_distance(self: Vec<sf::f16, N>, y: Vec<sf::f16, N>) Vec<si::Int<16>, N> {
        let mut r = Vec::<si::Int<16>, N>::zero();
        for i in 0..N {
            r.e[i] = self.e[i].float_distance(y.e[i]);
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::bf16, N> as FloatDistance {
    type Distance = Vec<si::Int<16>, N>;
    pub fn float_distance(self: Vec<sf::bf16, N>, y: Vec<sf::bf16, N>) Vec<si::Int<16>, N> {
        let mut r = Vec::<si::Int<16>, N>::zero();
        for i in 0..N {
            r.e[i] = self.e[i].float_distance(y.e[i]);
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f128, N> as FloatDistance {
    type Distance = Vec<si::Int<128>, N>;
    pub fn float_distance(self: Vec<sf::f128, N>, y: Vec<sf::f128, N>) Vec<si::Int<128>, N> {
        let mut r = Vec::<si::Int<128>, N>::zero();
        for i in 0..N {
            r.e[i] = self.e[i].float_distance(y.e[i]);
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f256, N> as FloatDistance {
    type Distance = Vec<si::Int<256>, N>;
    pub fn float_distance(self: Vec<sf::f256, N>, y: Vec<sf::f256, N>) Vec<si::Int<256>, N> {
        let mut r = Vec::<si::Int<256>, N>::zero();
        for i in 0..N {
            r.e[i] = self.e[i].float_distance(y.e[i]);
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f8e5m2, N> as FloatDistance {
    type Distance = Vec<si::Int<8>, N>;
    pub fn float_distance(self: Vec<sf::f8e5m2, N>, y: Vec<sf::f8e5m2, N>) Vec<si::Int<8>, N> {
        let mut r = Vec::<si::Int<8>, N>::zero();
        for i in 0..N {
            r.e[i] = self.e[i].float_distance(y.e[i]);
        }
        return r;
    }
}

extend<const N: usize> Vec<sf::f8e4m3fn, N> as FloatDistance {
    type Distance = Vec<si::Int<8>, N>;
    pub fn float_distance(self: Vec<sf::f8e4m3fn, N>, y: Vec<sf::f8e4m3fn, N>) Vec<si::Int<8>, N> {
        let mut r = Vec::<si::Int<8>, N>::zero();
        for i in 0..N {
            r.e[i] = self.e[i].float_distance(y.e[i]);
        }
        return r;
    }
}
