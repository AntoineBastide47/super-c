// Fixed-size math vectors (`Vec<T, N>`) stored as `[T; N]` with array layout.
// Arithmetic, bitwise, and comparison operators evaluate component by component in index order.
// `==` tests component-wise equality via `Eq`; GLSL-style aliases (`vec3`, `dvec2`, `ivec4`, `bvec3`)
// name common instantiations.
import std::math::scalar as *;

/// Fixed-size vector of `N` components of type `T`, stored contiguously as `[T; N]`.
///
/// ```superc
/// # import std::math::all as *;
/// # fn main() i32 {
/// let a = vec3::new(1.0, 2.0, 3.0);
/// let b = vec3::new(4.0, 5.0, 6.0);
/// assert(dot(a, b) == 32.0);
/// assert(a.swizzle2::<2, 0>() == vec2::new(3.0, 1.0));
/// # return 0;
/// # }
/// ```
pub struct Vec<T: Elem, const N: usize> {
    /// Contiguous component storage (`e[0]` = x, `e[1]` = y, `e[2]` = z, `e[3]` = w).
    pub e: [T; N],
}

/// `1`-component vector of `f32` (`Vec<f32, 1>`).
pub type vec1 = Vec<f32, 1>;
/// `2`-component vector of `f32` (`Vec<f32, 2>`).
pub type vec2 = Vec<f32, 2>;
/// `3`-component vector of `f32` (`Vec<f32, 3>`).
pub type vec3 = Vec<f32, 3>;
/// `4`-component vector of `f32` (`Vec<f32, 4>`).
pub type vec4 = Vec<f32, 4>;
/// `1`-component vector of `f32` (`Vec<f32, 1>`).
pub type fvec1 = Vec<f32, 1>;
/// `2`-component vector of `f32` (`Vec<f32, 2>`).
pub type fvec2 = Vec<f32, 2>;
/// `3`-component vector of `f32` (`Vec<f32, 3>`).
pub type fvec3 = Vec<f32, 3>;
/// `4`-component vector of `f32` (`Vec<f32, 4>`).
pub type fvec4 = Vec<f32, 4>;
/// `1`-component vector of `f32` (`Vec<f32, 1>`).
pub type f32vec1 = Vec<f32, 1>;
/// `2`-component vector of `f32` (`Vec<f32, 2>`).
pub type f32vec2 = Vec<f32, 2>;
/// `3`-component vector of `f32` (`Vec<f32, 3>`).
pub type f32vec3 = Vec<f32, 3>;
/// `4`-component vector of `f32` (`Vec<f32, 4>`).
pub type f32vec4 = Vec<f32, 4>;
/// `1`-component vector of `f64` (`Vec<f64, 1>`).
pub type dvec1 = Vec<f64, 1>;
/// `2`-component vector of `f64` (`Vec<f64, 2>`).
pub type dvec2 = Vec<f64, 2>;
/// `3`-component vector of `f64` (`Vec<f64, 3>`).
pub type dvec3 = Vec<f64, 3>;
/// `4`-component vector of `f64` (`Vec<f64, 4>`).
pub type dvec4 = Vec<f64, 4>;
/// `1`-component vector of `f64` (`Vec<f64, 1>`).
pub type f64vec1 = Vec<f64, 1>;
/// `2`-component vector of `f64` (`Vec<f64, 2>`).
pub type f64vec2 = Vec<f64, 2>;
/// `3`-component vector of `f64` (`Vec<f64, 3>`).
pub type f64vec3 = Vec<f64, 3>;
/// `4`-component vector of `f64` (`Vec<f64, 4>`).
pub type f64vec4 = Vec<f64, 4>;
/// `1`-component vector of `bool` (`Vec<bool, 1>`).
pub type bvec1 = Vec<bool, 1>;
/// `2`-component vector of `bool` (`Vec<bool, 2>`).
pub type bvec2 = Vec<bool, 2>;
/// `3`-component vector of `bool` (`Vec<bool, 3>`).
pub type bvec3 = Vec<bool, 3>;
/// `4`-component vector of `bool` (`Vec<bool, 4>`).
pub type bvec4 = Vec<bool, 4>;
/// `1`-component vector of `i32` (`Vec<i32, 1>`).
pub type ivec1 = Vec<i32, 1>;
/// `2`-component vector of `i32` (`Vec<i32, 2>`).
pub type ivec2 = Vec<i32, 2>;
/// `3`-component vector of `i32` (`Vec<i32, 3>`).
pub type ivec3 = Vec<i32, 3>;
/// `4`-component vector of `i32` (`Vec<i32, 4>`).
pub type ivec4 = Vec<i32, 4>;
/// `1`-component vector of `u32` (`Vec<u32, 1>`).
pub type uvec1 = Vec<u32, 1>;
/// `2`-component vector of `u32` (`Vec<u32, 2>`).
pub type uvec2 = Vec<u32, 2>;
/// `3`-component vector of `u32` (`Vec<u32, 3>`).
pub type uvec3 = Vec<u32, 3>;
/// `4`-component vector of `u32` (`Vec<u32, 4>`).
pub type uvec4 = Vec<u32, 4>;
/// `1`-component vector of `i8` (`Vec<i8, 1>`).
pub type i8vec1 = Vec<i8, 1>;
/// `2`-component vector of `i8` (`Vec<i8, 2>`).
pub type i8vec2 = Vec<i8, 2>;
/// `3`-component vector of `i8` (`Vec<i8, 3>`).
pub type i8vec3 = Vec<i8, 3>;
/// `4`-component vector of `i8` (`Vec<i8, 4>`).
pub type i8vec4 = Vec<i8, 4>;
/// `1`-component vector of `i16` (`Vec<i16, 1>`).
pub type i16vec1 = Vec<i16, 1>;
/// `2`-component vector of `i16` (`Vec<i16, 2>`).
pub type i16vec2 = Vec<i16, 2>;
/// `3`-component vector of `i16` (`Vec<i16, 3>`).
pub type i16vec3 = Vec<i16, 3>;
/// `4`-component vector of `i16` (`Vec<i16, 4>`).
pub type i16vec4 = Vec<i16, 4>;
/// `1`-component vector of `i32` (`Vec<i32, 1>`).
pub type i32vec1 = Vec<i32, 1>;
/// `2`-component vector of `i32` (`Vec<i32, 2>`).
pub type i32vec2 = Vec<i32, 2>;
/// `3`-component vector of `i32` (`Vec<i32, 3>`).
pub type i32vec3 = Vec<i32, 3>;
/// `4`-component vector of `i32` (`Vec<i32, 4>`).
pub type i32vec4 = Vec<i32, 4>;
/// `1`-component vector of `i64` (`Vec<i64, 1>`).
pub type i64vec1 = Vec<i64, 1>;
/// `2`-component vector of `i64` (`Vec<i64, 2>`).
pub type i64vec2 = Vec<i64, 2>;
/// `3`-component vector of `i64` (`Vec<i64, 3>`).
pub type i64vec3 = Vec<i64, 3>;
/// `4`-component vector of `i64` (`Vec<i64, 4>`).
pub type i64vec4 = Vec<i64, 4>;
/// `1`-component vector of `u8` (`Vec<u8, 1>`).
pub type u8vec1 = Vec<u8, 1>;
/// `2`-component vector of `u8` (`Vec<u8, 2>`).
pub type u8vec2 = Vec<u8, 2>;
/// `3`-component vector of `u8` (`Vec<u8, 3>`).
pub type u8vec3 = Vec<u8, 3>;
/// `4`-component vector of `u8` (`Vec<u8, 4>`).
pub type u8vec4 = Vec<u8, 4>;
/// `1`-component vector of `u16` (`Vec<u16, 1>`).
pub type u16vec1 = Vec<u16, 1>;
/// `2`-component vector of `u16` (`Vec<u16, 2>`).
pub type u16vec2 = Vec<u16, 2>;
/// `3`-component vector of `u16` (`Vec<u16, 3>`).
pub type u16vec3 = Vec<u16, 3>;
/// `4`-component vector of `u16` (`Vec<u16, 4>`).
pub type u16vec4 = Vec<u16, 4>;
/// `1`-component vector of `u32` (`Vec<u32, 1>`).
pub type u32vec1 = Vec<u32, 1>;
/// `2`-component vector of `u32` (`Vec<u32, 2>`).
pub type u32vec2 = Vec<u32, 2>;
/// `3`-component vector of `u32` (`Vec<u32, 3>`).
pub type u32vec3 = Vec<u32, 3>;
/// `4`-component vector of `u32` (`Vec<u32, 4>`).
pub type u32vec4 = Vec<u32, 4>;
/// `1`-component vector of `u64` (`Vec<u64, 1>`).
pub type u64vec1 = Vec<u64, 1>;
/// `2`-component vector of `u64` (`Vec<u64, 2>`).
pub type u64vec2 = Vec<u64, 2>;
/// `3`-component vector of `u64` (`Vec<u64, 3>`).
pub type u64vec3 = Vec<u64, 3>;
/// `4`-component vector of `u64` (`Vec<u64, 4>`).
pub type u64vec4 = Vec<u64, 4>;

extend<T: Elem, const N: usize> Vec<T, N> {
    /// Number of components (`N`).
    pub const LEN: usize = N;

    /// Returns a vector with every component set to `s`.
    pub const fn splat(s: T) Vec<T, N>
        ensures |r| forall i in 0..N { r.e[i] == s }
        panics if false
    {
        return Vec::<T, N> { e: [s; N] };
    }
    /// Wraps array `a` as a `Vec<T, N>`.
    pub const fn from_array(a: [T; N]) Vec<T, N>
        ensures |r| r.e == a
        panics if false
    {
        return Vec::<T, N> { e: a };
    }
    /// Extracts the underlying `[T; N]` component array.
    pub const fn to_array(self: Vec<T, N>) [T; N]
        ensures |r| r == self.e
        panics if false
    {
        return self.e;
    }
    /// Returns a 2-component vector selected from indices `I` and `J` (compile-time checked `< N`).
    pub const fn swizzle2<const I: usize, const J: usize>(self: Vec<T, N>) Vec<T, 2>
        ensures |r| r.e[0] == self.e[I] && r.e[1] == self.e[J]
        panics if false
    {
        static_assert(I < N && J < N, "swizzle index out of range");
        return Vec::<T, 2> { e: [self.e[I], self.e[J]] };
    }
    /// Returns a 3-component vector selected from indices `I`, `J`, and `K` (compile-time checked `< N`).
    pub const fn swizzle3<const I: usize, const J: usize, const K: usize>(self: Vec<T, N>) Vec<T, 3>
        ensures |r| r.e[0] == self.e[I] && r.e[1] == self.e[J] && r.e[2] == self.e[K]
        panics if false
    {
        static_assert(I < N && J < N && K < N, "swizzle index out of range");
        return Vec::<T, 3> { e: [self.e[I], self.e[J], self.e[K]] };
    }
    /// Returns a 4-component vector selected from indices `I`, `J`, `K`, and `L` (compile-time checked `< N`).
    pub const fn swizzle4<const I: usize, const J: usize, const K: usize, const L: usize>(self: Vec<T, N>) Vec<T, 4>
        ensures |r| r.e[0] == self.e[I] && r.e[1] == self.e[J] && r.e[2] == self.e[K] && r.e[3] == self.e[L]
        panics if false
    {
        static_assert(I < N && J < N && K < N && L < N, "swizzle index out of range");
        return Vec::<T, 4> { e: [self.e[I], self.e[J], self.e[K], self.e[L]] };
    }
    /// Returns the first `M` components (`M <= N`, compile-time checked).
    pub const fn truncate<const M: usize>(self: Vec<T, N>) Vec<T, M>
        ensures |r| forall i in 0..M { r.e[i] == self.e[i] }
        panics if false
    {
        static_assert(M <= N, "truncate to more components than the vector has");
        let mut r = Vec::<T, M> { e: [self.e[0]; M] };
        for i in 0..M
            invariant forall k in 0..i { r.e[k] == self.e[k] }
        {
            r.e[i] = self.e[i];
        }
        return r;
    }
    /// Appends scalar `s` to `self`, returning a vector of length `N + 1`.
    pub const fn append(self: Vec<T, N>, s: T) Vec<T, {N + 1}>
        requires N < usize::MAX
        ensures |r| r.e[N] == s && forall i in 0..N { r.e[i] == self.e[i] }
        panics if false
    {
        let mut r = Vec::<T, {N + 1}> { e: [s; N + 1] };
        for i in 0..N
            invariant r.e[N] == s
            invariant forall k in 0..i { r.e[k] == self.e[k] }
        {
            r.e[i] = self.e[i];
        }
        return r;
    }
    /// Concatenates `self` and `b`, returning a vector of length `N + M`.
    pub const fn concat<const M: usize>(self: Vec<T, N>, b: Vec<T, M>) Vec<T, {N + M}>
        requires N <= usize::MAX - M
        ensures |r| forall i in 0..N { r.e[i] == self.e[i] } && forall j in 0..M { r.e[N + j] == b.e[j] }
        panics if false
    {
        let mut r = Vec::<T, {N + M}> { e: [b.e[0]; N + M] };
        for i in 0..N
            invariant forall k in 0..i { r.e[k] == self.e[k] }
        {
            r.e[i] = self.e[i];
        }
        for i in 0..M
            invariant forall k in 0..N { r.e[k] == self.e[k] }
            invariant forall k in 0..i { r.e[N + k] == b.e[k] }
        {
            r.e[N + i] = b.e[i];
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> {
    /// Returns a vector with every component set to `T::zero()`.
    pub const fn zero() Vec<T, N>
        ensures |r| forall i in 0..N { r.e[i] == T::zero() }
        panics if false
    {
        return Vec::<T, N> { e: [T::zero(); N] };
    }
    /// Casts every component to scalar type `U` via `Scalar::cast`.
    pub fn cast<U: Scalar>(self: Vec<T, N>) Vec<U, N> {
        let mut r = Vec::<U, N> { e: [U::zero(); N] };
        for i in 0..N {
            r.e[i] = self.e[i].cast::<U>();
        }
        return r;
    }
}

/// Scalar-or-vector abstraction (`T` or `Vec<T, N>`) for component-wise generic math functions.
pub interface Gen<T: Scalar>: Copy {
    /// Ghost component count (`1` for scalars, `N` for vectors).
    spec fn gen_len() usize;
    /// Ghost accessor for component `i`.
    spec fn gen_at(self: &Self, i: usize) T
        requires i < Self::gen_len();
    /// Returns the component count (`1` for scalars, `N` for vectors).
    const fn len() usize
        ensures |r| r == Self::gen_len()
        panics if false;
    /// Returns component `i`.
    const fn at(self: &Self, i: usize) T
        requires i < Self::gen_len()
        ensures |r| r == self.gen_at(i)
        panics if false;
    /// Sets component `i` to `v`.
    const fn put(self: &mut Self, i: usize, v: T)
        requires i < Self::gen_len()
        ensures self.gen_at(i) == v
        ensures forall j in 0..Self::gen_len() { j != i ==> self.gen_at(j) == old(*self).gen_at(j) }
        panics if false;
    /// Broadcasts scalar `v` to all components.
    const fn of(v: T) Self
        ensures |r| forall i in 0..Self::gen_len() { r.gen_at(i) == v }
        panics if false;
}

extend<T: Scalar> T as Gen<T> {
    spec fn gen_len() usize {
        return 1;
    }
    spec fn gen_at(self: &T, i: usize) T {
        return *self;
    }
    pub const fn len() usize {
        return 1;
    }
    pub const fn at(self: &T, i: usize) T {
        return *self;
    }
    pub const fn put(self: &mut T, i: usize, v: T) {
        *self = v;
    }
    pub const fn of(v: T) T {
        return v;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Gen<T> {
    spec fn gen_len() usize {
        return N;
    }
    spec fn gen_at(self: &Vec<T, N>, i: usize) T {
        return self.e[i];
    }
    pub const fn len() usize {
        return N;
    }
    pub const fn at(self: &Vec<T, N>, i: usize) T {
        return self.e[i];
    }
    pub const fn put(self: &mut Vec<T, N>, i: usize, v: T) {
        self.e[i] = v;
    }
    pub const fn of(v: T) Vec<T, N> {
        return Vec::<T, N> { e: [v; N] };
    }
}

/// Argument adapter accepting either `G` or a scalar broadcast to `G` (e.g., `clamp(v, 0.0, 1.0)`).
pub interface Arg<G>: Copy {
    /// Converts `self` into a value of shape `G`.
    const fn to_gen(self: Self) G
        panics if false;
}

extend<T: Scalar> T as Arg<T> {
    pub const fn to_gen(self: T) T
        ensures |r| r == self
    {
        return self;
    }
}

extend<T: Scalar, const N: usize> T as Arg<Vec<T, N>> {
    pub const fn to_gen(self: T) Vec<T, N>
        ensures |r| forall i in 0..N { r.e[i] == self }
    {
        return Vec::<T, N> { e: [self; N] };
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Arg<Vec<T, N>> {
    pub const fn to_gen(self: Vec<T, N>) Vec<T, N>
        ensures |r| forall i in 0..N { r.e[i] == self.e[i] }
    {
        return self;
    }
}

extend<T: Elem> Vec<T, 1> {
    /// Constructs a 1-component vector `(x)`.
    pub const fn new(x: T) Vec<T, 1>
        ensures |r| r.e[0] == x
        panics if false
    {
        return Vec::<T, 1> { e: [x] };
    }
    /// Returns component 0 (`x`).
    pub const fn x(self: Vec<T, 1>) T {
        return self.e[0];
    }
    /// Returns component 0 (`r`, color alias for `x`).
    pub const fn r(self: Vec<T, 1>) T {
        return self.e[0];
    }
}

extend<T: Elem> Vec<T, 2> {
    /// Constructs a 2-component vector `(x, y)`.
    pub const fn new(x: T, y: T) Vec<T, 2>
        ensures |r| r.e[0] == x && r.e[1] == y
        panics if false
    {
        return Vec::<T, 2> { e: [x, y] };
    }
    /// Returns component 0 (`x`).
    pub const fn x(self: Vec<T, 2>) T {
        return self.e[0];
    }
    /// Returns component 1 (`y`).
    pub const fn y(self: Vec<T, 2>) T {
        return self.e[1];
    }
    /// Returns component 0 (`r`, color alias for `x`).
    pub const fn r(self: Vec<T, 2>) T {
        return self.e[0];
    }
    /// Returns component 1 (`g`, color alias for `y`).
    pub const fn g(self: Vec<T, 2>) T {
        return self.e[1];
    }
}

extend<T: Elem> Vec<T, 3> {
    /// Constructs a 3-component vector `(x, y, z)`.
    pub const fn new(x: T, y: T, z: T) Vec<T, 3>
        ensures |r| r.e[0] == x && r.e[1] == y && r.e[2] == z
        panics if false
    {
        return Vec::<T, 3> { e: [x, y, z] };
    }
    /// Returns component 0 (`x`).
    pub const fn x(self: Vec<T, 3>) T {
        return self.e[0];
    }
    /// Returns component 1 (`y`).
    pub const fn y(self: Vec<T, 3>) T {
        return self.e[1];
    }
    /// Returns component 2 (`z`).
    pub const fn z(self: Vec<T, 3>) T {
        return self.e[2];
    }
    /// Returns component 0 (`r`, color alias for `x`).
    pub const fn r(self: Vec<T, 3>) T {
        return self.e[0];
    }
    /// Returns component 1 (`g`, color alias for `y`).
    pub const fn g(self: Vec<T, 3>) T {
        return self.e[1];
    }
    /// Returns component 2 (`b`, color alias for `z`).
    pub const fn b(self: Vec<T, 3>) T {
        return self.e[2];
    }
    /// Returns the `(x, y)` sub-vector.
    pub const fn xy(self: Vec<T, 3>) Vec<T, 2> {
        return Vec::<T, 2> { e: [self.e[0], self.e[1]] };
    }
}

extend<T: Elem> Vec<T, 4> {
    /// Constructs a 4-component vector `(x, y, z, w)`.
    pub const fn new(x: T, y: T, z: T, w: T) Vec<T, 4>
        ensures |r| r.e[0] == x && r.e[1] == y && r.e[2] == z && r.e[3] == w
        panics if false
    {
        return Vec::<T, 4> { e: [x, y, z, w] };
    }
    /// Returns component 0 (`x`).
    pub const fn x(self: Vec<T, 4>) T {
        return self.e[0];
    }
    /// Returns component 1 (`y`).
    pub const fn y(self: Vec<T, 4>) T {
        return self.e[1];
    }
    /// Returns component 2 (`z`).
    pub const fn z(self: Vec<T, 4>) T {
        return self.e[2];
    }
    /// Returns component 3 (`w`).
    pub const fn w(self: Vec<T, 4>) T {
        return self.e[3];
    }
    /// Returns component 0 (`r`, color alias for `x`).
    pub const fn r(self: Vec<T, 4>) T {
        return self.e[0];
    }
    /// Returns component 1 (`g`, color alias for `y`).
    pub const fn g(self: Vec<T, 4>) T {
        return self.e[1];
    }
    /// Returns component 2 (`b`, color alias for `z`).
    pub const fn b(self: Vec<T, 4>) T {
        return self.e[2];
    }
    /// Returns component 3 (`a`, color alias for `w`).
    pub const fn a(self: Vec<T, 4>) T {
        return self.e[3];
    }
    /// Returns the `(x, y)` sub-vector.
    pub const fn xy(self: Vec<T, 4>) Vec<T, 2> {
        return Vec::<T, 2> { e: [self.e[0], self.e[1]] };
    }
    /// Returns the `(x, y, z)` sub-vector.
    pub const fn xyz(self: Vec<T, 4>) Vec<T, 3> {
        return Vec::<T, 3> { e: [self.e[0], self.e[1], self.e[2]] };
    }
}

extend<T: Elem, const N: usize> Vec<T, N> as Len {
    pub const fn len(self: &Vec<T, N>) usize
        ensures |r| r == N
        panics if false
    {
        return N;
    }
}

extend<T: Elem, const N: usize> Vec<T, N> as Index<T, []T> {
    pub fn index(self: &Vec<T, N>, i: usize) &T {
        if i >= N {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &self.e[i];
    }
    pub fn index_range(self: &Vec<T, N>, r: Range<usize>) []T {
        let (lo, hi) = range_bounds(r, N, "Vec<T, N>");
        return unsafe Slice::<T> { ptr: (&self.e[0]) as *const T + lo, len: hi - lo };
    }
}

const fn range_bounds(r: Range<usize>, n: usize, name: str) (usize, usize) {
    let hi = if r.inclusive {
        r.end + 1
    } else {
        r.end
    };
    if r.start > hi || hi > n {
        panic_parts(name, "[a..b]: range out of bounds");
    }
    return (r.start, hi);
}

extend<T: Elem, const N: usize> Vec<T, N> as IndexMut<T, []mut T> {
    pub fn index_mut(self: &mut Vec<T, N>, i: usize) &mut T {
        if i >= N {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &mut self.e[i];
    }
    pub fn index_range_mut(self: &mut Vec<T, N>, r: Range<usize>) []mut T {
        let (lo, hi) = range_bounds(r, N, "Vec<T, N>");
        return unsafe SliceMut::<T> { ptr: (&mut self.e[0]) as *mut T + lo, len: hi - lo };
    }
}

extend<const N: usize> Vec<bool, N> as BitAnd {
    type Output = Vec<bool, N>;
    pub fn bit_and(self: &Vec<bool, N>, other: &Vec<bool, N>) Vec<bool, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] && other.e[i];
        }
        return r;
    }
}

extend<const N: usize> Vec<bool, N> as BitOr {
    type Output = Vec<bool, N>;
    pub fn bit_or(self: &Vec<bool, N>, other: &Vec<bool, N>) Vec<bool, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] || other.e[i];
        }
        return r;
    }
}

extend<T: Elem, const N: usize> Vec<T, N> as Eq {
    spec fn equiv(self: &Vec<T, N>, other: &Vec<T, N>) bool {
        return forall k in 0..N { T::equiv(&self.e[k], &other.e[k]) };
    }

    pub fn eq(self: &Vec<T, N>, other: &Vec<T, N>) bool {
        let mut i: usize = 0;
        while i < N
            invariant i <= N && forall k in 0..i { T::equiv(&self.e[k], &other.e[k]) }
        {
            if self.e[i] != other.e[i] {
                return false;
            }
            i += 1;
        }
        return true;
    }

    lemma equiv_refl(a: &Vec<T, N>) {
        fixed_equiv_refl(&a.e, N);
    }

    lemma equiv_sym(a: &Vec<T, N>, b: &Vec<T, N>) {
        fixed_equiv_sym(&a.e, &b.e, N);
    }

    lemma equiv_trans(a: &Vec<T, N>, b: &Vec<T, N>, c: &Vec<T, N>) {
        fixed_equiv_trans(&a.e, &b.e, &c.e, N);
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Neg {
    type Output = Vec<T, N>;
    pub fn neg(self: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = if N >= 3 {
                T::zero() - self.e[i]
            } else {
                -self.e[i]
            };
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Add {
    type Output = Vec<T, N>;
    pub fn add(self: &Vec<T, N>, other: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] + other.e[i];
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Sub {
    type Output = Vec<T, N>;
    pub fn sub(self: &Vec<T, N>, other: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] - other.e[i];
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Mul {
    type Output = Vec<T, N>;
    pub fn mul(self: &Vec<T, N>, other: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] * other.e[i];
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Div {
    type Output = Vec<T, N>;
    pub fn div(self: &Vec<T, N>, other: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] / other.e[i];
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Add<T> {
    type Output = Vec<T, N>;
    pub fn add(self: &Vec<T, N>, s: &T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] + *s;
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Sub<T> {
    type Output = Vec<T, N>;
    pub fn sub(self: &Vec<T, N>, s: &T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] - *s;
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Mul<T> {
    type Output = Vec<T, N>;
    pub fn mul(self: &Vec<T, N>, s: &T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] * *s;
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> Vec<T, N> as Div<T> {
    type Output = Vec<T, N>;
    pub fn div(self: &Vec<T, N>, s: &T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] / *s;
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> T as Add<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn add(self: &T, v: &Vec<T, N>) Vec<T, N> {
        let mut r = *v;
        for i in 0..N {
            r.e[i] = *self + v.e[i];
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> T as Sub<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn sub(self: &T, v: &Vec<T, N>) Vec<T, N> {
        let mut r = *v;
        for i in 0..N {
            r.e[i] = *self - v.e[i];
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> T as Mul<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn mul(self: &T, v: &Vec<T, N>) Vec<T, N> {
        let mut r = *v;
        for i in 0..N {
            r.e[i] = *self * v.e[i];
        }
        return r;
    }
}

extend<T: Scalar, const N: usize> T as Div<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn div(self: &T, v: &Vec<T, N>) Vec<T, N> {
        let mut r = *v;
        for i in 0..N {
            r.e[i] = *self / v.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as Rem {
    type Output = Vec<T, N>;
    pub fn rem(self: &Vec<T, N>, other: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] % other.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as Rem<T> {
    type Output = Vec<T, N>;
    pub fn rem(self: &Vec<T, N>, s: &T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] % *s;
        }
        return r;
    }
}

extend<T: Int, const N: usize> T as Rem<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn rem(self: &T, v: &Vec<T, N>) Vec<T, N> {
        let mut r = *v;
        for i in 0..N {
            r.e[i] = *self % v.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as BitAnd {
    type Output = Vec<T, N>;
    pub fn bit_and(self: &Vec<T, N>, other: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] & other.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as BitAnd<T> {
    type Output = Vec<T, N>;
    pub fn bit_and(self: &Vec<T, N>, s: &T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] & *s;
        }
        return r;
    }
}

extend<T: Int, const N: usize> T as BitAnd<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn bit_and(self: &T, v: &Vec<T, N>) Vec<T, N> {
        let mut r = *v;
        for i in 0..N {
            r.e[i] = *self & v.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as BitOr {
    type Output = Vec<T, N>;
    pub fn bit_or(self: &Vec<T, N>, other: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] | other.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as BitOr<T> {
    type Output = Vec<T, N>;
    pub fn bit_or(self: &Vec<T, N>, s: &T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] | *s;
        }
        return r;
    }
}

extend<T: Int, const N: usize> T as BitOr<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn bit_or(self: &T, v: &Vec<T, N>) Vec<T, N> {
        let mut r = *v;
        for i in 0..N {
            r.e[i] = *self | v.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as BitXor {
    type Output = Vec<T, N>;
    pub fn bit_xor(self: &Vec<T, N>, other: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] ^ other.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as BitXor<T> {
    type Output = Vec<T, N>;
    pub fn bit_xor(self: &Vec<T, N>, s: &T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] ^ *s;
        }
        return r;
    }
}

extend<T: Int, const N: usize> T as BitXor<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn bit_xor(self: &T, v: &Vec<T, N>) Vec<T, N> {
        let mut r = *v;
        for i in 0..N {
            r.e[i] = *self ^ v.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as BitNot {
    type Output = Vec<T, N>;
    pub fn bit_not(self: &Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = ~self.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as Shl<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn shl(self: &Vec<T, N>, n: Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] << n.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as Shl<T> {
    type Output = Vec<T, N>;
    pub fn shl(self: &Vec<T, N>, n: T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] << n;
        }
        return r;
    }
}

extend<T: Int, const N: usize> T as Shl<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn shl(self: &T, n: Vec<T, N>) Vec<T, N> {
        let mut r = n;
        for i in 0..N {
            r.e[i] = *self << n.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as Shr<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn shr(self: &Vec<T, N>, n: Vec<T, N>) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] >> n.e[i];
        }
        return r;
    }
}

extend<T: Int, const N: usize> Vec<T, N> as Shr<T> {
    type Output = Vec<T, N>;
    pub fn shr(self: &Vec<T, N>, n: T) Vec<T, N> {
        let mut r = *self;
        for i in 0..N {
            r.e[i] = self.e[i] >> n;
        }
        return r;
    }
}

extend<T: Int, const N: usize> T as Shr<Vec<T, N>> {
    type Output = Vec<T, N>;
    pub fn shr(self: &T, n: Vec<T, N>) Vec<T, N> {
        let mut r = n;
        for i in 0..N {
            r.e[i] = *self >> n.e[i];
        }
        return r;
    }
}

/// Contiguous-element pointer interface implemented by [`Vec`], `Mat`, and `Quat`.
pub interface ValuePtr<T> {
    /// Returns a const pointer to the first contiguous scalar component.
    fn value_ptr(self: &Self) *const T;
    /// Returns a mutable pointer to the first contiguous scalar component.
    fn value_ptr_mut(self: &mut Self) *mut T;
}

/// Returns a const pointer to the first contiguous scalar component of `x` (valid while `x` stays in place).
pub fn value_ptr<T, G: ValuePtr<T>>(x: &G) *const T {
    return x.value_ptr();
}

/// Returns a mutable pointer to the first contiguous scalar component of `x`.
pub fn value_ptr_mut<T, G: ValuePtr<T>>(x: &mut G) *mut T {
    return x.value_ptr_mut();
}

extend<T: Elem, const N: usize> Vec<T, N> as ValuePtr<T> {
    pub fn value_ptr(self: &Vec<T, N>) *const T {
        return &self.e[0];
    }
    pub fn value_ptr_mut(self: &mut Vec<T, N>) *mut T {
        return &mut self.e[0];
    }
}

/// Extracts the first component of `v` as a `Vec<T, 1>`.
pub const fn make_vec1<T: Elem, const M: usize>(v: Vec<T, M>) Vec<T, 1> {
    return Vec::<T, 1> { e: [v.e[0]] };
}

/// Resizes `v` to 2 components, padding missing components with `0`.
pub fn make_vec2_from_vec<T: Scalar, const M: usize>(v: Vec<T, M>) Vec<T, 2> {
    return resize(v, Vec::<T, 2> { e: [T::zero(); 2] });
}

/// Resizes `v` to 3 components, padding missing components with `0`.
pub fn make_vec3_from_vec<T: Scalar, const M: usize>(v: Vec<T, M>) Vec<T, 3> {
    return resize(v, Vec::<T, 3> { e: [T::zero(); 3] });
}

/// Resizes `v` to 4 components, padding missing `y`/`z` with `0` and `w` with `1`.
pub fn make_vec4_from_vec<T: Scalar, const M: usize>(v: Vec<T, M>) Vec<T, 4> {
    return resize(v, Vec::<T, 4> { e: [T::zero(), T::zero(), T::zero(), T::one()] });
}

const fn resize<T: Elem, const M: usize, const K: usize>(v: Vec<T, M>, fill: Vec<T, K>) Vec<T, K> {
    let mut r = fill;
    for i in 0..K {
        if i < M {
            r.e[i] = v.e[i];
        }
    }
    return r;
}

/// Reads 2 contiguous components from `ptr`.
///
/// Safety: `ptr` must be valid for reading 2 contiguous `T` values.
pub unsafe const fn make_vec2<T: Elem>(ptr: *const T) Vec<T, 2> {
    return Vec::<T, 2> { e: [ptr[0], ptr[1]] };
}

/// Reads 3 contiguous components from `ptr`.
///
/// Safety: `ptr` must be valid for reading 3 contiguous `T` values.
pub unsafe const fn make_vec3<T: Elem>(ptr: *const T) Vec<T, 3> {
    return Vec::<T, 3> { e: [ptr[0], ptr[1], ptr[2]] };
}

/// Reads 4 contiguous components from `ptr`.
///
/// Safety: `ptr` must be valid for reading 4 contiguous `T` values.
pub unsafe const fn make_vec4<T: Elem>(ptr: *const T) Vec<T, 4> {
    return Vec::<T, 4> { e: [ptr[0], ptr[1], ptr[2], ptr[3]] };
}
