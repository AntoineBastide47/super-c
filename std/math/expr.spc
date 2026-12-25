// Lazy element-wise expression templates over equal-length slices (`ex`, `assign`, `sum`).
// Combining `Ex` values with `+`, `-`, `*`, and scalar multiplication builds a zero-allocation expression tree
// evaluated in a single loop by `assign` or `sum` without intermediate arrays.
// Lengths are validated at expression construction and assignment (mismatches panic); mutable `dst` cannot alias inputs.

import std::math::scalar as *;

/// Element source backing an [`Ex`] expression tree.
pub interface Elems<T> {
    /// Returns the number of elements in the expression.
    fn len(self: &Self) usize;
    /// Evaluates element `i` (caller guarantees `i < self.len()`).
    fn at(self: &Self, i: usize) T;
}

/// Wrapper for a lazy element-wise expression over element type `T`.
pub struct Ex<T, E> {
    /// Underlying expression tree node.
    pub e: E,
}

/// Leaf expression borrowing a slice of elements.
pub struct Leaf<'a, T> {
    s: Slice<'a, T>,
}

/// Binary element-wise expression combining `A` and `B` using operator `O`.
pub struct Zip<A, B, O> {
    a: A,
    b: B,
}

/// Scalar-scaled expression representing `k * a[i]`.
pub struct Scaled<T, A> {
    a: A,
    k: T,
}

/// Binary element operation applied by [`Zip`].
pub interface ZipOp<T> {
    /// Applies the operation to elements `a` and `b`.
    fn apply(a: T, b: T) T;
}

/// Addition operator (`a + b`) for [`Zip`].
pub struct AddOp {}
/// Subtraction operator (`a - b`) for [`Zip`].
pub struct SubOp {}
/// Multiplication operator (`a * b`) for [`Zip`].
pub struct MulOp {}

extend<T: Scalar> AddOp as ZipOp<T> {
    pub fn apply(a: T, b: T) T {
        return a + b;
    }
}

extend<T: Scalar> SubOp as ZipOp<T> {
    pub fn apply(a: T, b: T) T {
        return a - b;
    }
}

extend<T: Scalar> MulOp as ZipOp<T> {
    pub fn apply(a: T, b: T) T {
        return a * b;
    }
}

extend<'a, T> Leaf<'a, T> as Copy {}
extend<A: Copy, B: Copy, O> Zip<A, B, O> as Copy {}
extend<T: Copy, A: Copy> Scaled<T, A> as Copy {}
extend<T, E: Copy> Ex<T, E> as Copy {}

extend<'a, T: Scalar> Leaf<'a, T> as Elems<T> {
    pub fn len(self: &Leaf<'a, T>) usize {
        return self.s.len();
    }
    pub fn at(self: &Leaf<'a, T>, i: usize) T {
        return unsafe *self.s.get_unsafe(i);
    }
}

extend<T: Scalar, A: Elems<T>, B: Elems<T>, O: ZipOp<T>> Zip<A, B, O> as Elems<T> {
    pub fn len(self: &Zip<A, B, O>) usize {
        return self.a.len();
    }
    pub fn at(self: &Zip<A, B, O>, i: usize) T {
        return O::apply(self.a.at(i), self.b.at(i));
    }
}

extend<T: Scalar, A: Elems<T>> Scaled<T, A> as Elems<T> {
    pub fn len(self: &Scaled<T, A>) usize {
        return self.a.len();
    }
    pub fn at(self: &Scaled<T, A>, i: usize) T {
        return self.k * self.a.at(i);
    }
}

/// Wraps slice `s` as a lazy [`Ex`] leaf expression.
pub const fn ex<'a, T: Scalar>(s: Slice<'a, T>) Ex<T, Leaf<'a, T>> {
    return Ex::<T, Leaf<'a, T>> { e: Leaf::<'a, T> { s: s } };
}

fn zip<T: Scalar, A: Elems<T> + Copy, B: Elems<T> + Copy, O: ZipOp<T>>(a: &Ex<T, A>, b: &Ex<T, B>) Ex<T, Zip<A, B, O>> {
    if a.e.len() != b.e.len() {
        panic("expr: the lengths differ");
    }
    return Ex::<T, Zip<A, B, O>> { e: Zip::<A, B, O> { a: a.e, b: b.e } };
}

extend<T: Scalar, A: Elems<T> + Copy, B: Elems<T> + Copy> Ex<T, A> as Add<Ex<T, B>> {
    type Output = Ex<T, Zip<A, B, AddOp>>;
    pub fn add(self: &Ex<T, A>, b: &Ex<T, B>) Ex<T, Zip<A, B, AddOp>> {
        return zip::<T, A, B, AddOp>(self, b);
    }
}

extend<T: Scalar, A: Elems<T> + Copy, B: Elems<T> + Copy> Ex<T, A> as Sub<Ex<T, B>> {
    type Output = Ex<T, Zip<A, B, SubOp>>;
    pub fn sub(self: &Ex<T, A>, b: &Ex<T, B>) Ex<T, Zip<A, B, SubOp>> {
        return zip::<T, A, B, SubOp>(self, b);
    }
}

extend<T: Scalar, A: Elems<T> + Copy, B: Elems<T> + Copy> Ex<T, A> as Mul<Ex<T, B>> {
    type Output = Ex<T, Zip<A, B, MulOp>>;
    pub fn mul(self: &Ex<T, A>, b: &Ex<T, B>) Ex<T, Zip<A, B, MulOp>> {
        return zip::<T, A, B, MulOp>(self, b);
    }
}

extend<T: Scalar, A: Elems<T> + Copy> T as Mul<Ex<T, A>> {
    type Output = Ex<T, Scaled<T, A>>;
    pub fn mul(self: &T, b: &Ex<T, A>) Ex<T, Scaled<T, A>> {
        return Ex::<T, Scaled<T, A>> { e: Scaled::<T, A> { a: b.e, k: *self } };
    }
}

extend<T: Scalar, A: Elems<T> + Copy> Ex<T, A> as Mul<T> {
    type Output = Ex<T, Scaled<T, A>>;
    pub fn mul(self: &Ex<T, A>, k: &T) Ex<T, Scaled<T, A>> {
        return Ex::<T, Scaled<T, A>> { e: Scaled::<T, A> { a: self.e, k: *k } };
    }
}

/// Evaluates expression `e` into `dst` in a single fused loop.
///
/// Panics: if `dst.len() != e.e.len()`.
pub fn assign<T: Scalar, E: Elems<T>>(dst: []mut T, e: Ex<T, E>) {
    let n = dst.len();
    if e.e.len() != n {
        panic("expr::assign: the lengths differ");
    }
    for i in 0..n {
        dst[i] = e.e.at(i);
    }
}

/// Sums all elements of expression `e` from left to right starting at `0`.
pub fn sum<T: Scalar, E: Elems<T>>(e: Ex<T, E>) T {
    let mut s = T::zero();
    for i in 0..e.e.len() {
        s = s + e.e.at(i);
    }
    return s;
}
