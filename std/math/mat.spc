// Column-major fixed-size matrices (`Mat<T, C, R>`) stored as `C` columns of `R` scalars (`[[T; R]; C]`).
// Layout matches standard graphics API column-major buffers directly.
// Operations (`transpose`, `determinant`, `inverse`, `outer_product`, `adjugate`) use deterministic
// evaluation order; GLSL-style aliases (`mat4`, `dmat3x2`, `imat2`) name common instantiations.
import std::math::scalar as *;
import std::math::vec as *;

/// Column-major matrix of `C` columns by `R` rows (`c[i]` is column `i`).
///
/// ```superc
/// # import std::math::all as *;
/// # fn main() i32 {
/// let m = mat2::new(1.0, 2.0, 3.0, 4.0);
/// assert(determinant(m) == -2.0);
/// let inv = inverse(m);
/// let id = m * inv;
/// assert(abs(id[0].x() - 1.0) < 1e-5 && abs(id[1].y() - 1.0) < 1e-5);
/// # return 0;
/// # }
/// ```
pub struct Mat<T: Scalar, const C: usize, const R: usize> {
    /// Column vectors in column-major order (`c[col][row]`).
    pub c: [Vec<T, R>; C],
}

/// Column-major `2x2` matrix of `f32` (`Mat<f32, 2, 2>`).
pub type mat2 = Mat<f32, 2, 2>;
/// Column-major `3x3` matrix of `f32` (`Mat<f32, 3, 3>`).
pub type mat3 = Mat<f32, 3, 3>;
/// Column-major `4x4` matrix of `f32` (`Mat<f32, 4, 4>`).
pub type mat4 = Mat<f32, 4, 4>;
/// Column-major `2x2` matrix of `f32` (`Mat<f32, 2, 2>`).
pub type mat2x2 = Mat<f32, 2, 2>;
/// Column-major `2x3` matrix of `f32` (`Mat<f32, 2, 3>`).
pub type mat2x3 = Mat<f32, 2, 3>;
/// Column-major `2x4` matrix of `f32` (`Mat<f32, 2, 4>`).
pub type mat2x4 = Mat<f32, 2, 4>;
/// Column-major `3x2` matrix of `f32` (`Mat<f32, 3, 2>`).
pub type mat3x2 = Mat<f32, 3, 2>;
/// Column-major `3x3` matrix of `f32` (`Mat<f32, 3, 3>`).
pub type mat3x3 = Mat<f32, 3, 3>;
/// Column-major `3x4` matrix of `f32` (`Mat<f32, 3, 4>`).
pub type mat3x4 = Mat<f32, 3, 4>;
/// Column-major `4x2` matrix of `f32` (`Mat<f32, 4, 2>`).
pub type mat4x2 = Mat<f32, 4, 2>;
/// Column-major `4x3` matrix of `f32` (`Mat<f32, 4, 3>`).
pub type mat4x3 = Mat<f32, 4, 3>;
/// Column-major `4x4` matrix of `f32` (`Mat<f32, 4, 4>`).
pub type mat4x4 = Mat<f32, 4, 4>;
/// Column-major `2x2` matrix of `f32` (`Mat<f32, 2, 2>`).
pub type fmat2 = Mat<f32, 2, 2>;
/// Column-major `3x3` matrix of `f32` (`Mat<f32, 3, 3>`).
pub type fmat3 = Mat<f32, 3, 3>;
/// Column-major `4x4` matrix of `f32` (`Mat<f32, 4, 4>`).
pub type fmat4 = Mat<f32, 4, 4>;
/// Column-major `2x2` matrix of `f32` (`Mat<f32, 2, 2>`).
pub type fmat2x2 = Mat<f32, 2, 2>;
/// Column-major `2x3` matrix of `f32` (`Mat<f32, 2, 3>`).
pub type fmat2x3 = Mat<f32, 2, 3>;
/// Column-major `2x4` matrix of `f32` (`Mat<f32, 2, 4>`).
pub type fmat2x4 = Mat<f32, 2, 4>;
/// Column-major `3x2` matrix of `f32` (`Mat<f32, 3, 2>`).
pub type fmat3x2 = Mat<f32, 3, 2>;
/// Column-major `3x3` matrix of `f32` (`Mat<f32, 3, 3>`).
pub type fmat3x3 = Mat<f32, 3, 3>;
/// Column-major `3x4` matrix of `f32` (`Mat<f32, 3, 4>`).
pub type fmat3x4 = Mat<f32, 3, 4>;
/// Column-major `4x2` matrix of `f32` (`Mat<f32, 4, 2>`).
pub type fmat4x2 = Mat<f32, 4, 2>;
/// Column-major `4x3` matrix of `f32` (`Mat<f32, 4, 3>`).
pub type fmat4x3 = Mat<f32, 4, 3>;
/// Column-major `4x4` matrix of `f32` (`Mat<f32, 4, 4>`).
pub type fmat4x4 = Mat<f32, 4, 4>;
/// Column-major `2x2` matrix of `f32` (`Mat<f32, 2, 2>`).
pub type f32mat2 = Mat<f32, 2, 2>;
/// Column-major `3x3` matrix of `f32` (`Mat<f32, 3, 3>`).
pub type f32mat3 = Mat<f32, 3, 3>;
/// Column-major `4x4` matrix of `f32` (`Mat<f32, 4, 4>`).
pub type f32mat4 = Mat<f32, 4, 4>;
/// Column-major `2x2` matrix of `f32` (`Mat<f32, 2, 2>`).
pub type f32mat2x2 = Mat<f32, 2, 2>;
/// Column-major `2x3` matrix of `f32` (`Mat<f32, 2, 3>`).
pub type f32mat2x3 = Mat<f32, 2, 3>;
/// Column-major `2x4` matrix of `f32` (`Mat<f32, 2, 4>`).
pub type f32mat2x4 = Mat<f32, 2, 4>;
/// Column-major `3x2` matrix of `f32` (`Mat<f32, 3, 2>`).
pub type f32mat3x2 = Mat<f32, 3, 2>;
/// Column-major `3x3` matrix of `f32` (`Mat<f32, 3, 3>`).
pub type f32mat3x3 = Mat<f32, 3, 3>;
/// Column-major `3x4` matrix of `f32` (`Mat<f32, 3, 4>`).
pub type f32mat3x4 = Mat<f32, 3, 4>;
/// Column-major `4x2` matrix of `f32` (`Mat<f32, 4, 2>`).
pub type f32mat4x2 = Mat<f32, 4, 2>;
/// Column-major `4x3` matrix of `f32` (`Mat<f32, 4, 3>`).
pub type f32mat4x3 = Mat<f32, 4, 3>;
/// Column-major `4x4` matrix of `f32` (`Mat<f32, 4, 4>`).
pub type f32mat4x4 = Mat<f32, 4, 4>;
/// Column-major `2x2` matrix of `f64` (`Mat<f64, 2, 2>`).
pub type dmat2 = Mat<f64, 2, 2>;
/// Column-major `3x3` matrix of `f64` (`Mat<f64, 3, 3>`).
pub type dmat3 = Mat<f64, 3, 3>;
/// Column-major `4x4` matrix of `f64` (`Mat<f64, 4, 4>`).
pub type dmat4 = Mat<f64, 4, 4>;
/// Column-major `2x2` matrix of `f64` (`Mat<f64, 2, 2>`).
pub type dmat2x2 = Mat<f64, 2, 2>;
/// Column-major `2x3` matrix of `f64` (`Mat<f64, 2, 3>`).
pub type dmat2x3 = Mat<f64, 2, 3>;
/// Column-major `2x4` matrix of `f64` (`Mat<f64, 2, 4>`).
pub type dmat2x4 = Mat<f64, 2, 4>;
/// Column-major `3x2` matrix of `f64` (`Mat<f64, 3, 2>`).
pub type dmat3x2 = Mat<f64, 3, 2>;
/// Column-major `3x3` matrix of `f64` (`Mat<f64, 3, 3>`).
pub type dmat3x3 = Mat<f64, 3, 3>;
/// Column-major `3x4` matrix of `f64` (`Mat<f64, 3, 4>`).
pub type dmat3x4 = Mat<f64, 3, 4>;
/// Column-major `4x2` matrix of `f64` (`Mat<f64, 4, 2>`).
pub type dmat4x2 = Mat<f64, 4, 2>;
/// Column-major `4x3` matrix of `f64` (`Mat<f64, 4, 3>`).
pub type dmat4x3 = Mat<f64, 4, 3>;
/// Column-major `4x4` matrix of `f64` (`Mat<f64, 4, 4>`).
pub type dmat4x4 = Mat<f64, 4, 4>;
/// Column-major `2x2` matrix of `f64` (`Mat<f64, 2, 2>`).
pub type f64mat2 = Mat<f64, 2, 2>;
/// Column-major `3x3` matrix of `f64` (`Mat<f64, 3, 3>`).
pub type f64mat3 = Mat<f64, 3, 3>;
/// Column-major `4x4` matrix of `f64` (`Mat<f64, 4, 4>`).
pub type f64mat4 = Mat<f64, 4, 4>;
/// Column-major `2x2` matrix of `f64` (`Mat<f64, 2, 2>`).
pub type f64mat2x2 = Mat<f64, 2, 2>;
/// Column-major `2x3` matrix of `f64` (`Mat<f64, 2, 3>`).
pub type f64mat2x3 = Mat<f64, 2, 3>;
/// Column-major `2x4` matrix of `f64` (`Mat<f64, 2, 4>`).
pub type f64mat2x4 = Mat<f64, 2, 4>;
/// Column-major `3x2` matrix of `f64` (`Mat<f64, 3, 2>`).
pub type f64mat3x2 = Mat<f64, 3, 2>;
/// Column-major `3x3` matrix of `f64` (`Mat<f64, 3, 3>`).
pub type f64mat3x3 = Mat<f64, 3, 3>;
/// Column-major `3x4` matrix of `f64` (`Mat<f64, 3, 4>`).
pub type f64mat3x4 = Mat<f64, 3, 4>;
/// Column-major `4x2` matrix of `f64` (`Mat<f64, 4, 2>`).
pub type f64mat4x2 = Mat<f64, 4, 2>;
/// Column-major `4x3` matrix of `f64` (`Mat<f64, 4, 3>`).
pub type f64mat4x3 = Mat<f64, 4, 3>;
/// Column-major `4x4` matrix of `f64` (`Mat<f64, 4, 4>`).
pub type f64mat4x4 = Mat<f64, 4, 4>;
/// Column-major `2x2` matrix of `i32` (`Mat<i32, 2, 2>`).
pub type imat2 = Mat<i32, 2, 2>;
/// Column-major `3x3` matrix of `i32` (`Mat<i32, 3, 3>`).
pub type imat3 = Mat<i32, 3, 3>;
/// Column-major `4x4` matrix of `i32` (`Mat<i32, 4, 4>`).
pub type imat4 = Mat<i32, 4, 4>;
/// Column-major `2x2` matrix of `i32` (`Mat<i32, 2, 2>`).
pub type imat2x2 = Mat<i32, 2, 2>;
/// Column-major `2x3` matrix of `i32` (`Mat<i32, 2, 3>`).
pub type imat2x3 = Mat<i32, 2, 3>;
/// Column-major `2x4` matrix of `i32` (`Mat<i32, 2, 4>`).
pub type imat2x4 = Mat<i32, 2, 4>;
/// Column-major `3x2` matrix of `i32` (`Mat<i32, 3, 2>`).
pub type imat3x2 = Mat<i32, 3, 2>;
/// Column-major `3x3` matrix of `i32` (`Mat<i32, 3, 3>`).
pub type imat3x3 = Mat<i32, 3, 3>;
/// Column-major `3x4` matrix of `i32` (`Mat<i32, 3, 4>`).
pub type imat3x4 = Mat<i32, 3, 4>;
/// Column-major `4x2` matrix of `i32` (`Mat<i32, 4, 2>`).
pub type imat4x2 = Mat<i32, 4, 2>;
/// Column-major `4x3` matrix of `i32` (`Mat<i32, 4, 3>`).
pub type imat4x3 = Mat<i32, 4, 3>;
/// Column-major `4x4` matrix of `i32` (`Mat<i32, 4, 4>`).
pub type imat4x4 = Mat<i32, 4, 4>;
/// Column-major `2x2` matrix of `i8` (`Mat<i8, 2, 2>`).
pub type i8mat2 = Mat<i8, 2, 2>;
/// Column-major `3x3` matrix of `i8` (`Mat<i8, 3, 3>`).
pub type i8mat3 = Mat<i8, 3, 3>;
/// Column-major `4x4` matrix of `i8` (`Mat<i8, 4, 4>`).
pub type i8mat4 = Mat<i8, 4, 4>;
/// Column-major `2x2` matrix of `i8` (`Mat<i8, 2, 2>`).
pub type i8mat2x2 = Mat<i8, 2, 2>;
/// Column-major `2x3` matrix of `i8` (`Mat<i8, 2, 3>`).
pub type i8mat2x3 = Mat<i8, 2, 3>;
/// Column-major `2x4` matrix of `i8` (`Mat<i8, 2, 4>`).
pub type i8mat2x4 = Mat<i8, 2, 4>;
/// Column-major `3x2` matrix of `i8` (`Mat<i8, 3, 2>`).
pub type i8mat3x2 = Mat<i8, 3, 2>;
/// Column-major `3x3` matrix of `i8` (`Mat<i8, 3, 3>`).
pub type i8mat3x3 = Mat<i8, 3, 3>;
/// Column-major `3x4` matrix of `i8` (`Mat<i8, 3, 4>`).
pub type i8mat3x4 = Mat<i8, 3, 4>;
/// Column-major `4x2` matrix of `i8` (`Mat<i8, 4, 2>`).
pub type i8mat4x2 = Mat<i8, 4, 2>;
/// Column-major `4x3` matrix of `i8` (`Mat<i8, 4, 3>`).
pub type i8mat4x3 = Mat<i8, 4, 3>;
/// Column-major `4x4` matrix of `i8` (`Mat<i8, 4, 4>`).
pub type i8mat4x4 = Mat<i8, 4, 4>;
/// Column-major `2x2` matrix of `i16` (`Mat<i16, 2, 2>`).
pub type i16mat2 = Mat<i16, 2, 2>;
/// Column-major `3x3` matrix of `i16` (`Mat<i16, 3, 3>`).
pub type i16mat3 = Mat<i16, 3, 3>;
/// Column-major `4x4` matrix of `i16` (`Mat<i16, 4, 4>`).
pub type i16mat4 = Mat<i16, 4, 4>;
/// Column-major `2x2` matrix of `i16` (`Mat<i16, 2, 2>`).
pub type i16mat2x2 = Mat<i16, 2, 2>;
/// Column-major `2x3` matrix of `i16` (`Mat<i16, 2, 3>`).
pub type i16mat2x3 = Mat<i16, 2, 3>;
/// Column-major `2x4` matrix of `i16` (`Mat<i16, 2, 4>`).
pub type i16mat2x4 = Mat<i16, 2, 4>;
/// Column-major `3x2` matrix of `i16` (`Mat<i16, 3, 2>`).
pub type i16mat3x2 = Mat<i16, 3, 2>;
/// Column-major `3x3` matrix of `i16` (`Mat<i16, 3, 3>`).
pub type i16mat3x3 = Mat<i16, 3, 3>;
/// Column-major `3x4` matrix of `i16` (`Mat<i16, 3, 4>`).
pub type i16mat3x4 = Mat<i16, 3, 4>;
/// Column-major `4x2` matrix of `i16` (`Mat<i16, 4, 2>`).
pub type i16mat4x2 = Mat<i16, 4, 2>;
/// Column-major `4x3` matrix of `i16` (`Mat<i16, 4, 3>`).
pub type i16mat4x3 = Mat<i16, 4, 3>;
/// Column-major `4x4` matrix of `i16` (`Mat<i16, 4, 4>`).
pub type i16mat4x4 = Mat<i16, 4, 4>;
/// Column-major `2x2` matrix of `i32` (`Mat<i32, 2, 2>`).
pub type i32mat2 = Mat<i32, 2, 2>;
/// Column-major `3x3` matrix of `i32` (`Mat<i32, 3, 3>`).
pub type i32mat3 = Mat<i32, 3, 3>;
/// Column-major `4x4` matrix of `i32` (`Mat<i32, 4, 4>`).
pub type i32mat4 = Mat<i32, 4, 4>;
/// Column-major `2x2` matrix of `i32` (`Mat<i32, 2, 2>`).
pub type i32mat2x2 = Mat<i32, 2, 2>;
/// Column-major `2x3` matrix of `i32` (`Mat<i32, 2, 3>`).
pub type i32mat2x3 = Mat<i32, 2, 3>;
/// Column-major `2x4` matrix of `i32` (`Mat<i32, 2, 4>`).
pub type i32mat2x4 = Mat<i32, 2, 4>;
/// Column-major `3x2` matrix of `i32` (`Mat<i32, 3, 2>`).
pub type i32mat3x2 = Mat<i32, 3, 2>;
/// Column-major `3x3` matrix of `i32` (`Mat<i32, 3, 3>`).
pub type i32mat3x3 = Mat<i32, 3, 3>;
/// Column-major `3x4` matrix of `i32` (`Mat<i32, 3, 4>`).
pub type i32mat3x4 = Mat<i32, 3, 4>;
/// Column-major `4x2` matrix of `i32` (`Mat<i32, 4, 2>`).
pub type i32mat4x2 = Mat<i32, 4, 2>;
/// Column-major `4x3` matrix of `i32` (`Mat<i32, 4, 3>`).
pub type i32mat4x3 = Mat<i32, 4, 3>;
/// Column-major `4x4` matrix of `i32` (`Mat<i32, 4, 4>`).
pub type i32mat4x4 = Mat<i32, 4, 4>;
/// Column-major `2x2` matrix of `i64` (`Mat<i64, 2, 2>`).
pub type i64mat2 = Mat<i64, 2, 2>;
/// Column-major `3x3` matrix of `i64` (`Mat<i64, 3, 3>`).
pub type i64mat3 = Mat<i64, 3, 3>;
/// Column-major `4x4` matrix of `i64` (`Mat<i64, 4, 4>`).
pub type i64mat4 = Mat<i64, 4, 4>;
/// Column-major `2x2` matrix of `i64` (`Mat<i64, 2, 2>`).
pub type i64mat2x2 = Mat<i64, 2, 2>;
/// Column-major `2x3` matrix of `i64` (`Mat<i64, 2, 3>`).
pub type i64mat2x3 = Mat<i64, 2, 3>;
/// Column-major `2x4` matrix of `i64` (`Mat<i64, 2, 4>`).
pub type i64mat2x4 = Mat<i64, 2, 4>;
/// Column-major `3x2` matrix of `i64` (`Mat<i64, 3, 2>`).
pub type i64mat3x2 = Mat<i64, 3, 2>;
/// Column-major `3x3` matrix of `i64` (`Mat<i64, 3, 3>`).
pub type i64mat3x3 = Mat<i64, 3, 3>;
/// Column-major `3x4` matrix of `i64` (`Mat<i64, 3, 4>`).
pub type i64mat3x4 = Mat<i64, 3, 4>;
/// Column-major `4x2` matrix of `i64` (`Mat<i64, 4, 2>`).
pub type i64mat4x2 = Mat<i64, 4, 2>;
/// Column-major `4x3` matrix of `i64` (`Mat<i64, 4, 3>`).
pub type i64mat4x3 = Mat<i64, 4, 3>;
/// Column-major `4x4` matrix of `i64` (`Mat<i64, 4, 4>`).
pub type i64mat4x4 = Mat<i64, 4, 4>;
/// Column-major `2x2` matrix of `u32` (`Mat<u32, 2, 2>`).
pub type umat2 = Mat<u32, 2, 2>;
/// Column-major `3x3` matrix of `u32` (`Mat<u32, 3, 3>`).
pub type umat3 = Mat<u32, 3, 3>;
/// Column-major `4x4` matrix of `u32` (`Mat<u32, 4, 4>`).
pub type umat4 = Mat<u32, 4, 4>;
/// Column-major `2x2` matrix of `u32` (`Mat<u32, 2, 2>`).
pub type umat2x2 = Mat<u32, 2, 2>;
/// Column-major `2x3` matrix of `u32` (`Mat<u32, 2, 3>`).
pub type umat2x3 = Mat<u32, 2, 3>;
/// Column-major `2x4` matrix of `u32` (`Mat<u32, 2, 4>`).
pub type umat2x4 = Mat<u32, 2, 4>;
/// Column-major `3x2` matrix of `u32` (`Mat<u32, 3, 2>`).
pub type umat3x2 = Mat<u32, 3, 2>;
/// Column-major `3x3` matrix of `u32` (`Mat<u32, 3, 3>`).
pub type umat3x3 = Mat<u32, 3, 3>;
/// Column-major `3x4` matrix of `u32` (`Mat<u32, 3, 4>`).
pub type umat3x4 = Mat<u32, 3, 4>;
/// Column-major `4x2` matrix of `u32` (`Mat<u32, 4, 2>`).
pub type umat4x2 = Mat<u32, 4, 2>;
/// Column-major `4x3` matrix of `u32` (`Mat<u32, 4, 3>`).
pub type umat4x3 = Mat<u32, 4, 3>;
/// Column-major `4x4` matrix of `u32` (`Mat<u32, 4, 4>`).
pub type umat4x4 = Mat<u32, 4, 4>;
/// Column-major `2x2` matrix of `u8` (`Mat<u8, 2, 2>`).
pub type u8mat2 = Mat<u8, 2, 2>;
/// Column-major `3x3` matrix of `u8` (`Mat<u8, 3, 3>`).
pub type u8mat3 = Mat<u8, 3, 3>;
/// Column-major `4x4` matrix of `u8` (`Mat<u8, 4, 4>`).
pub type u8mat4 = Mat<u8, 4, 4>;
/// Column-major `2x2` matrix of `u8` (`Mat<u8, 2, 2>`).
pub type u8mat2x2 = Mat<u8, 2, 2>;
/// Column-major `2x3` matrix of `u8` (`Mat<u8, 2, 3>`).
pub type u8mat2x3 = Mat<u8, 2, 3>;
/// Column-major `2x4` matrix of `u8` (`Mat<u8, 2, 4>`).
pub type u8mat2x4 = Mat<u8, 2, 4>;
/// Column-major `3x2` matrix of `u8` (`Mat<u8, 3, 2>`).
pub type u8mat3x2 = Mat<u8, 3, 2>;
/// Column-major `3x3` matrix of `u8` (`Mat<u8, 3, 3>`).
pub type u8mat3x3 = Mat<u8, 3, 3>;
/// Column-major `3x4` matrix of `u8` (`Mat<u8, 3, 4>`).
pub type u8mat3x4 = Mat<u8, 3, 4>;
/// Column-major `4x2` matrix of `u8` (`Mat<u8, 4, 2>`).
pub type u8mat4x2 = Mat<u8, 4, 2>;
/// Column-major `4x3` matrix of `u8` (`Mat<u8, 4, 3>`).
pub type u8mat4x3 = Mat<u8, 4, 3>;
/// Column-major `4x4` matrix of `u8` (`Mat<u8, 4, 4>`).
pub type u8mat4x4 = Mat<u8, 4, 4>;
/// Column-major `2x2` matrix of `u16` (`Mat<u16, 2, 2>`).
pub type u16mat2 = Mat<u16, 2, 2>;
/// Column-major `3x3` matrix of `u16` (`Mat<u16, 3, 3>`).
pub type u16mat3 = Mat<u16, 3, 3>;
/// Column-major `4x4` matrix of `u16` (`Mat<u16, 4, 4>`).
pub type u16mat4 = Mat<u16, 4, 4>;
/// Column-major `2x2` matrix of `u16` (`Mat<u16, 2, 2>`).
pub type u16mat2x2 = Mat<u16, 2, 2>;
/// Column-major `2x3` matrix of `u16` (`Mat<u16, 2, 3>`).
pub type u16mat2x3 = Mat<u16, 2, 3>;
/// Column-major `2x4` matrix of `u16` (`Mat<u16, 2, 4>`).
pub type u16mat2x4 = Mat<u16, 2, 4>;
/// Column-major `3x2` matrix of `u16` (`Mat<u16, 3, 2>`).
pub type u16mat3x2 = Mat<u16, 3, 2>;
/// Column-major `3x3` matrix of `u16` (`Mat<u16, 3, 3>`).
pub type u16mat3x3 = Mat<u16, 3, 3>;
/// Column-major `3x4` matrix of `u16` (`Mat<u16, 3, 4>`).
pub type u16mat3x4 = Mat<u16, 3, 4>;
/// Column-major `4x2` matrix of `u16` (`Mat<u16, 4, 2>`).
pub type u16mat4x2 = Mat<u16, 4, 2>;
/// Column-major `4x3` matrix of `u16` (`Mat<u16, 4, 3>`).
pub type u16mat4x3 = Mat<u16, 4, 3>;
/// Column-major `4x4` matrix of `u16` (`Mat<u16, 4, 4>`).
pub type u16mat4x4 = Mat<u16, 4, 4>;
/// Column-major `2x2` matrix of `u32` (`Mat<u32, 2, 2>`).
pub type u32mat2 = Mat<u32, 2, 2>;
/// Column-major `3x3` matrix of `u32` (`Mat<u32, 3, 3>`).
pub type u32mat3 = Mat<u32, 3, 3>;
/// Column-major `4x4` matrix of `u32` (`Mat<u32, 4, 4>`).
pub type u32mat4 = Mat<u32, 4, 4>;
/// Column-major `2x2` matrix of `u32` (`Mat<u32, 2, 2>`).
pub type u32mat2x2 = Mat<u32, 2, 2>;
/// Column-major `2x3` matrix of `u32` (`Mat<u32, 2, 3>`).
pub type u32mat2x3 = Mat<u32, 2, 3>;
/// Column-major `2x4` matrix of `u32` (`Mat<u32, 2, 4>`).
pub type u32mat2x4 = Mat<u32, 2, 4>;
/// Column-major `3x2` matrix of `u32` (`Mat<u32, 3, 2>`).
pub type u32mat3x2 = Mat<u32, 3, 2>;
/// Column-major `3x3` matrix of `u32` (`Mat<u32, 3, 3>`).
pub type u32mat3x3 = Mat<u32, 3, 3>;
/// Column-major `3x4` matrix of `u32` (`Mat<u32, 3, 4>`).
pub type u32mat3x4 = Mat<u32, 3, 4>;
/// Column-major `4x2` matrix of `u32` (`Mat<u32, 4, 2>`).
pub type u32mat4x2 = Mat<u32, 4, 2>;
/// Column-major `4x3` matrix of `u32` (`Mat<u32, 4, 3>`).
pub type u32mat4x3 = Mat<u32, 4, 3>;
/// Column-major `4x4` matrix of `u32` (`Mat<u32, 4, 4>`).
pub type u32mat4x4 = Mat<u32, 4, 4>;
/// Column-major `2x2` matrix of `u64` (`Mat<u64, 2, 2>`).
pub type u64mat2 = Mat<u64, 2, 2>;
/// Column-major `3x3` matrix of `u64` (`Mat<u64, 3, 3>`).
pub type u64mat3 = Mat<u64, 3, 3>;
/// Column-major `4x4` matrix of `u64` (`Mat<u64, 4, 4>`).
pub type u64mat4 = Mat<u64, 4, 4>;
/// Column-major `2x2` matrix of `u64` (`Mat<u64, 2, 2>`).
pub type u64mat2x2 = Mat<u64, 2, 2>;
/// Column-major `2x3` matrix of `u64` (`Mat<u64, 2, 3>`).
pub type u64mat2x3 = Mat<u64, 2, 3>;
/// Column-major `2x4` matrix of `u64` (`Mat<u64, 2, 4>`).
pub type u64mat2x4 = Mat<u64, 2, 4>;
/// Column-major `3x2` matrix of `u64` (`Mat<u64, 3, 2>`).
pub type u64mat3x2 = Mat<u64, 3, 2>;
/// Column-major `3x3` matrix of `u64` (`Mat<u64, 3, 3>`).
pub type u64mat3x3 = Mat<u64, 3, 3>;
/// Column-major `3x4` matrix of `u64` (`Mat<u64, 3, 4>`).
pub type u64mat3x4 = Mat<u64, 3, 4>;
/// Column-major `4x2` matrix of `u64` (`Mat<u64, 4, 2>`).
pub type u64mat4x2 = Mat<u64, 4, 2>;
/// Column-major `4x3` matrix of `u64` (`Mat<u64, 4, 3>`).
pub type u64mat4x3 = Mat<u64, 4, 3>;
/// Column-major `4x4` matrix of `u64` (`Mat<u64, 4, 4>`).
pub type u64mat4x4 = Mat<u64, 4, 4>;

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> {
    /// Number of columns (`C`).
    pub const LEN: usize = C;

    /// Constructs a matrix from column array `c`.
    pub const fn from_cols(c: [Vec<T, R>; C]) Mat<T, C, R>
        ensures |r| forall i in 0..C { forall j in 0..R { r.c[i].e[j] == c[i].e[j] } }
        panics if false
    {
        return Mat::<T, C, R> { c: c };
    }
    /// Returns the zero matrix.
    pub const fn zero() Mat<T, C, R>
        ensures |r| forall i in 0..C { forall j in 0..R { r.c[i].e[j] == T::zero() } }
        panics if false
    {
        return Mat::<T, C, R> { c: [Vec::<T, R>::zero(); C] };
    }
    /// Returns a matrix with `s` on the main diagonal and `0` elsewhere.
    pub const fn diagonal(s: T) Mat<T, C, R>
        ensures |r| forall i in 0..C {
            forall j in 0..R {
                r.c[i].e[j] == if i == j {
                    s
                } else {
                    T::zero()
                }
            }
        }
        panics if false
    {
        let mut m = Mat::<T, C, R>::zero();
        for i in 0..C
            invariant forall ci in 0..i {
                forall rj in 0..R {
                    m.c[ci].e[rj] == if ci == rj {
                        s
                    } else {
                        T::zero()
                    }
                }
            }
            invariant forall ci in i..C { forall rj in 0..R { m.c[ci].e[rj] == T::zero() } }
        {
            if i < R {
                m.c[i].e[i] = s;
            }
        }
        return m;
    }
    /// Returns the identity matrix (`1` on the main diagonal, `0` elsewhere).
    pub const fn identity() Mat<T, C, R>
        ensures |r| forall i in 0..C {
            forall j in 0..R {
                r.c[i].e[j] == if i == j {
                    T::one()
                } else {
                    T::zero()
                }
            }
        }
        panics if false
    {
        return Mat::<T, C, R>::diagonal(T::one());
    }
    /// Copies overlapping entries from `m` and fills remaining entries from the identity matrix.
    ///
    /// Note: converting a 4x2 matrix into a 4x4 copies only the first two columns of `m`.
    pub const fn from_mat<const C2: usize, const R2: usize>(m: Mat<T, C2, R2>) Mat<T, C, R>
        panics if false
    {
        let mut r = Mat::<T, C, R>::identity();
        let cols = if C == 4 && R == 4 && C2 == 4 && R2 == 2 {
            2
        } else {
            C
        };
        for i in 0..cols {
            for j in 0..R {
                if i < C2 && j < R2 {
                    r.c[i].e[j] = m.c[i].e[j];
                }
            }
        }
        return r;
    }
    /// Casts every element to scalar type `U` via `Scalar::cast`.
    pub fn cast<U: Scalar>(self: Mat<T, C, R>) Mat<U, C, R> {
        let mut r = Mat::<U, C, R>::zero();
        for i in 0..C {
            r.c[i] = self.c[i].cast::<U>();
        }
        return r;
    }
}

extend<T: Scalar, const R: usize> Mat<T, 2, R> {
    /// Constructs a 2-column matrix from columns `c0` and `c1`.
    pub const fn cols(c0: Vec<T, R>, c1: Vec<T, R>) Mat<T, 2, R> {
        return Mat::<T, 2, R> { c: [c0, c1] };
    }
}

extend<T: Scalar, const R: usize> Mat<T, 3, R> {
    /// Constructs a 3-column matrix from columns `c0`, `c1`, and `c2`.
    pub const fn cols(c0: Vec<T, R>, c1: Vec<T, R>, c2: Vec<T, R>) Mat<T, 3, R> {
        return Mat::<T, 3, R> { c: [c0, c1, c2] };
    }
}

extend<T: Scalar, const R: usize> Mat<T, 4, R> {
    /// Constructs a 4-column matrix from columns `c0`, `c1`, `c2`, and `c3`.
    pub const fn cols(c0: Vec<T, R>, c1: Vec<T, R>, c2: Vec<T, R>, c3: Vec<T, R>) Mat<T, 4, R> {
        return Mat::<T, 4, R> { c: [c0, c1, c2, c3] };
    }
}

extend<T: Scalar> Mat<T, 2, 2> {
    /// Constructs a 2x2 matrix in column-major order (`x0, y0` is column 0).
    pub const fn new(x0: T, y0: T, x1: T, y1: T) Mat<T, 2, 2> {
        return Mat::<T, 2, 2> { c: [Vec::<T, 2> { e: [x0, y0] }, Vec::<T, 2> { e: [x1, y1] }] };
    }
}

extend<T: Scalar> Mat<T, 2, 3> {
    /// Constructs a 2x3 matrix in column-major order.
    pub const fn new(x0: T, y0: T, z0: T, x1: T, y1: T, z1: T) Mat<T, 2, 3> {
        return Mat::<T, 2, 3> { c: [Vec::<T, 3> { e: [x0, y0, z0] }, Vec::<T, 3> { e: [x1, y1, z1] }] };
    }
}

extend<T: Scalar> Mat<T, 2, 4> {
    /// Constructs a 2x4 matrix in column-major order.
    pub const fn new(x0: T, y0: T, z0: T, w0: T, x1: T, y1: T, z1: T, w1: T) Mat<T, 2, 4> {
        return Mat::<T, 2, 4> { c: [Vec::<T, 4> { e: [x0, y0, z0, w0] }, Vec::<T, 4> { e: [x1, y1, z1, w1] }] };
    }
}

extend<T: Scalar> Mat<T, 3, 2> {
    /// Constructs a 3x2 matrix in column-major order.
    pub const fn new(x0: T, y0: T, x1: T, y1: T, x2: T, y2: T) Mat<T, 3, 2> {
        return Mat::<T, 3, 2> {
            c: [Vec::<T, 2> { e: [x0, y0] }, Vec::<T, 2> { e: [x1, y1] }, Vec::<T, 2> { e: [x2, y2] }],
        };
    }
}

extend<T: Scalar> Mat<T, 3, 3> {
    /// Constructs a 3x3 matrix in column-major order.
    pub const fn new(x0: T, y0: T, z0: T, x1: T, y1: T, z1: T, x2: T, y2: T, z2: T) Mat<T, 3, 3> {
        return Mat::<T, 3, 3> {
            c: [Vec::<T, 3> { e: [x0, y0, z0] }, Vec::<T, 3> { e: [x1, y1, z1] }, Vec::<T, 3> { e: [x2, y2, z2] }],
        };
    }
}

extend<T: Scalar> Mat<T, 3, 4> {
    /// Constructs a 3x4 matrix in column-major order.
    pub const fn new(x0: T, y0: T, z0: T, w0: T, x1: T, y1: T, z1: T, w1: T, x2: T, y2: T, z2: T, w2: T) Mat<T, 3, 4> {
        return Mat::<T, 3, 4> {
            c: [
                Vec::<T, 4> { e: [x0, y0, z0, w0] },
                Vec::<T, 4> { e: [x1, y1, z1, w1] },
                Vec::<T, 4> { e: [x2, y2, z2, w2] },
            ],
        };
    }
}

extend<T: Scalar> Mat<T, 4, 2> {
    /// Constructs a 4x2 matrix in column-major order.
    pub const fn new(x0: T, y0: T, x1: T, y1: T, x2: T, y2: T, x3: T, y3: T) Mat<T, 4, 2> {
        return Mat::<T, 4, 2> {
            c: [
                Vec::<T, 2> { e: [x0, y0] },
                Vec::<T, 2> { e: [x1, y1] },
                Vec::<T, 2> { e: [x2, y2] },
                Vec::<T, 2> { e: [x3, y3] },
            ],
        };
    }
}

extend<T: Scalar> Mat<T, 4, 3> {
    /// Constructs a 4x3 matrix in column-major order.
    pub const fn new(x0: T, y0: T, z0: T, x1: T, y1: T, z1: T, x2: T, y2: T, z2: T, x3: T, y3: T, z3: T) Mat<T, 4, 3> {
        return Mat::<T, 4, 3> {
            c: [
                Vec::<T, 3> { e: [x0, y0, z0] },
                Vec::<T, 3> { e: [x1, y1, z1] },
                Vec::<T, 3> { e: [x2, y2, z2] },
                Vec::<T, 3> { e: [x3, y3, z3] },
            ],
        };
    }
}

extend<T: Scalar> Mat<T, 4, 4> {
    /// Constructs a 4x4 matrix in column-major order.
    pub const fn new(
        x0: T,
        y0: T,
        z0: T,
        w0: T,
        x1: T,
        y1: T,
        z1: T,
        w1: T,
        x2: T,
        y2: T,
        z2: T,
        w2: T,
        x3: T,
        y3: T,
        z3: T,
        w3: T,
    ) Mat<T, 4, 4> {
        return Mat::<T, 4, 4> {
            c: [
                Vec::<T, 4> { e: [x0, y0, z0, w0] },
                Vec::<T, 4> { e: [x1, y1, z1, w1] },
                Vec::<T, 4> { e: [x2, y2, z2, w2] },
                Vec::<T, 4> { e: [x3, y3, z3, w3] },
            ],
        };
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Len {
    pub const fn len(self: &Mat<T, C, R>) usize
        ensures |r| r == C
        panics if false
    {
        return C;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Index<Vec<T, R>, []Vec<T, R>> {
    pub fn index(self: &Mat<T, C, R>, i: usize) &Vec<T, R> {
        if i >= C {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &self.c[i];
    }
    pub fn index_range(self: &Mat<T, C, R>, r: Range<usize>) []Vec<T, R> {
        let (lo, hi) = col_range(r, C, "Mat<T, C, R>");
        return unsafe Slice::<Vec<T, R>> { ptr: (&self.c[0]) as *const Vec<T, R> + lo, len: hi - lo };
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as IndexMut<Vec<T, R>, []mut Vec<T, R>> {
    pub fn index_mut(self: &mut Mat<T, C, R>, i: usize) &mut Vec<T, R> {
        if i >= C {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &mut self.c[i];
    }
    pub fn index_range_mut(self: &mut Mat<T, C, R>, r: Range<usize>) []mut Vec<T, R> {
        let (lo, hi) = col_range(r, C, "Mat<T, C, R>");
        return unsafe SliceMut::<Vec<T, R>> { ptr: (&mut self.c[0]) as *mut Vec<T, R> + lo, len: hi - lo };
    }
}

const fn col_range(r: Range<usize>, n: usize, name: str) (usize, usize) {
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

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Eq {
    spec fn equiv(self: &Mat<T, C, R>, other: &Mat<T, C, R>) bool {
        return forall k in 0..C { Vec::<T, R>::equiv(&self.c[k], &other.c[k]) };
    }

    pub fn eq(self: &Mat<T, C, R>, other: &Mat<T, C, R>) bool {
        let mut i: usize = 0;
        while i < C
            invariant i <= C && forall k in 0..i { Vec::<T, R>::equiv(&self.c[k], &other.c[k]) }
        {
            let mut j: usize = 0;
            while j < R
                invariant j <= R && forall k in 0..i { Vec::<T, R>::equiv(&self.c[k], &other.c[k]) }
                invariant forall q in 0..j { T::equiv(&self.c[i].e[q], &other.c[i].e[q]) }
            {
                if self.c[i].e[j] != other.c[i].e[j] {
                    return false;
                }
                j += 1;
            }
            i += 1;
        }
        return true;
    }

    lemma equiv_refl(a: &Mat<T, C, R>) {
        fixed_equiv_refl(&a.c, C);
    }

    lemma equiv_sym(a: &Mat<T, C, R>, b: &Mat<T, C, R>) {
        fixed_equiv_sym(&a.c, &b.c, C);
    }

    lemma equiv_trans(a: &Mat<T, C, R>, b: &Mat<T, C, R>, c: &Mat<T, C, R>) {
        fixed_equiv_trans(&a.c, &b.c, &c.c, C);
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Neg {
    type Output = Mat<T, C, R>;
    pub fn neg(self: &Mat<T, C, R>) Mat<T, C, R> {
        let mut m = *self;
        for i in 0..C {
            m.c[i] = -self.c[i];
        }
        return m;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Add {
    type Output = Mat<T, C, R>;
    pub fn add(self: &Mat<T, C, R>, other: &Mat<T, C, R>) Mat<T, C, R> {
        let mut m = *self;
        for i in 0..C {
            m.c[i] = self.c[i] + other.c[i];
        }
        return m;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Sub {
    type Output = Mat<T, C, R>;
    pub fn sub(self: &Mat<T, C, R>, other: &Mat<T, C, R>) Mat<T, C, R> {
        let mut m = *self;
        for i in 0..C {
            m.c[i] = self.c[i] - other.c[i];
        }
        return m;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Add<T> {
    type Output = Mat<T, C, R>;
    pub fn add(self: &Mat<T, C, R>, s: &T) Mat<T, C, R> {
        let mut m = *self;
        for i in 0..C {
            m.c[i] = self.c[i] + *s;
        }
        return m;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Sub<T> {
    type Output = Mat<T, C, R>;
    pub fn sub(self: &Mat<T, C, R>, s: &T) Mat<T, C, R> {
        let mut m = *self;
        for i in 0..C {
            m.c[i] = self.c[i] - *s;
        }
        return m;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Mul<T> {
    type Output = Mat<T, C, R>;
    pub fn mul(self: &Mat<T, C, R>, s: &T) Mat<T, C, R> {
        let mut m = *self;
        for i in 0..C {
            m.c[i] = self.c[i] * *s;
        }
        return m;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Div<T> {
    type Output = Mat<T, C, R>;
    pub fn div(self: &Mat<T, C, R>, s: &T) Mat<T, C, R> {
        let mut m = *self;
        for i in 0..C {
            m.c[i] = self.c[i] / *s;
        }
        return m;
    }
}

extend<T: Scalar, const C: usize, const R: usize> T as Add<Mat<T, C, R>> {
    type Output = Mat<T, C, R>;
    pub fn add(self: &T, m: &Mat<T, C, R>) Mat<T, C, R> {
        let mut r = *m;
        for i in 0..C {
            r.c[i] = m.c[i] + *self;
        }
        return r;
    }
}

extend<T: Scalar, const C: usize, const R: usize> T as Sub<Mat<T, C, R>> {
    type Output = Mat<T, C, R>;
    pub fn sub(self: &T, m: &Mat<T, C, R>) Mat<T, C, R> {
        let mut r = *m;
        for i in 0..C {
            r.c[i] = *self - m.c[i];
        }
        return r;
    }
}

extend<T: Scalar, const C: usize, const R: usize> T as Mul<Mat<T, C, R>> {
    type Output = Mat<T, C, R>;
    pub fn mul(self: &T, m: &Mat<T, C, R>) Mat<T, C, R> {
        let mut r = *m;
        for i in 0..C {
            r.c[i] = m.c[i] * *self;
        }
        return r;
    }
}

extend<T: Scalar, const C: usize, const R: usize> T as Div<Mat<T, C, R>> {
    type Output = Mat<T, C, R>;
    pub fn div(self: &T, m: &Mat<T, C, R>) Mat<T, C, R> {
        let mut r = *m;
        for i in 0..C {
            r.c[i] = *self / m.c[i];
        }
        return r;
    }
}

extend<T: Scalar, const C: usize, const R: usize, const K: usize> Mat<T, C, R> as Mul<Mat<T, K, C>> {
    type Output = Mat<T, K, R>;
    @always_inline
    pub fn mul(self: &Mat<T, C, R>, b: &Mat<T, K, C>) Mat<T, K, R> {
        let mut m = Mat::<T, K, R>::zero();
        for k in 0..K {
            for r in 0..R {
                let mut s = self.c[0].e[r] * b.c[k].e[0];
                for i in 1..C {
                    s = s + self.c[i].e[r] * b.c[k].e[i];
                }
                m.c[k].e[r] = s;
            }
        }
        return m;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Mul<Vec<T, C>> {
    type Output = Vec<T, R>;
    @always_inline
    pub fn mul(self: &Mat<T, C, R>, v: &Vec<T, C>) Vec<T, R> {
        let mut r = Vec::<T, R>::zero();
        if C == 4 && R == 4 {
            let a4: [[T; 4]; 4] = [
                [mc(self, 0, 0), mc(self, 0, 1), mc(self, 0, 2), mc(self, 0, 3)],
                [mc(self, 1, 0), mc(self, 1, 1), mc(self, 1, 2), mc(self, 1, 3)],
                [mc(self, 2, 0), mc(self, 2, 1), mc(self, 2, 2), mc(self, 2, 3)],
                [mc(self, 3, 0), mc(self, 3, 1), mc(self, 3, 2), mc(self, 3, 3)],
            ];
            let v4: [T; 4] = [v.at(0), v.at(1), v.at(2), v.at(3)];
            let res = T::mul_col4(&a4, &v4);
            for j in 0..4usize {
                r.e[j] = res[j];
            }
            return r;
        }
        for j in 0..R {
            let mut s = self.c[0].e[j] * v.e[0];
            for i in 1..C {
                s = s + self.c[i].e[j] * v.e[i];
            }
            r.e[j] = s;
        }
        return r;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Vec<T, R> as Mul<Mat<T, C, R>> {
    type Output = Vec<T, C>;
    @always_inline
    pub fn mul(self: &Vec<T, R>, m: &Mat<T, C, R>) Vec<T, C> {
        let mut r = Vec::<T, C>::zero();
        if C == 4 && R == 4 {
            let m4: [[T; 4]; 4] = [
                [mc(m, 0, 0), mc(m, 0, 1), mc(m, 0, 2), mc(m, 0, 3)],
                [mc(m, 1, 0), mc(m, 1, 1), mc(m, 1, 2), mc(m, 1, 3)],
                [mc(m, 2, 0), mc(m, 2, 1), mc(m, 2, 2), mc(m, 2, 3)],
                [mc(m, 3, 0), mc(m, 3, 1), mc(m, 3, 2), mc(m, 3, 3)],
            ];
            let v4: [T; 4] = [self.at(0), self.at(1), self.at(2), self.at(3)];
            let res = T::mul_row4(&v4, &m4);
            for k in 0..4usize {
                r.e[k] = res[k];
            }
            return r;
        }
        for k in 0..C {
            let mut s = self.e[0] * m.c[k].e[0];
            for i in 1..R {
                s = s + self.e[i] * m.c[k].e[i];
            }
            r.e[k] = s;
        }
        return r;
    }
}

extend<T: Float> Mat<T, 2, 2> as Div {
    type Output = Mat<T, 2, 2>;
    pub fn div(self: &Mat<T, 2, 2>, other: &Mat<T, 2, 2>) Mat<T, 2, 2> {
        return *self * mat_inverse(*other);
    }
}

extend<T: Float> Mat<T, 2, 2> as Div<Vec<T, 2>> {
    type Output = Vec<T, 2>;
    pub fn div(self: &Mat<T, 2, 2>, v: &Vec<T, 2>) Vec<T, 2> {
        return mat_inverse(*self) * *v;
    }
}

extend<T: Float> Vec<T, 2> as Div<Mat<T, 2, 2>> {
    type Output = Vec<T, 2>;
    pub fn div(self: &Vec<T, 2>, m: &Mat<T, 2, 2>) Vec<T, 2> {
        return *self * mat_inverse(*m);
    }
}

extend<T: Float> Mat<T, 3, 3> as Div {
    type Output = Mat<T, 3, 3>;
    pub fn div(self: &Mat<T, 3, 3>, other: &Mat<T, 3, 3>) Mat<T, 3, 3> {
        return *self * mat_inverse(*other);
    }
}

extend<T: Float> Mat<T, 3, 3> as Div<Vec<T, 3>> {
    type Output = Vec<T, 3>;
    pub fn div(self: &Mat<T, 3, 3>, v: &Vec<T, 3>) Vec<T, 3> {
        return mat_inverse(*self) * *v;
    }
}

extend<T: Float> Vec<T, 3> as Div<Mat<T, 3, 3>> {
    type Output = Vec<T, 3>;
    pub fn div(self: &Vec<T, 3>, m: &Mat<T, 3, 3>) Vec<T, 3> {
        return *self * mat_inverse(*m);
    }
}

extend<T: Float> Mat<T, 4, 4> as Div {
    type Output = Mat<T, 4, 4>;
    pub fn div(self: &Mat<T, 4, 4>, other: &Mat<T, 4, 4>) Mat<T, 4, 4> {
        return *self * mat_inverse(*other);
    }
}

extend<T: Float> Mat<T, 4, 4> as Div<Vec<T, 4>> {
    type Output = Vec<T, 4>;
    pub fn div(self: &Mat<T, 4, 4>, v: &Vec<T, 4>) Vec<T, 4> {
        return mat_inverse(*self) * *v;
    }
}

extend<T: Float> Vec<T, 4> as Div<Mat<T, 4, 4>> {
    type Output = Vec<T, 4>;
    pub fn div(self: &Vec<T, 4>, m: &Mat<T, 4, 4>) Vec<T, 4> {
        return *self * mat_inverse(*m);
    }
}

/// Returns the transpose of `m` (`R` columns by `C` rows).
pub const fn transpose<T: Scalar, const C: usize, const R: usize>(m: Mat<T, C, R>) Mat<T, R, C>
    ensures |r| forall j in 0..R { forall i in 0..C { r.c[j].e[i] == m.c[i].e[j] } }
    panics if false
{
    let mut t = Mat::<T, R, C>::zero();
    for i in 0..C
        invariant forall ci in 0..i { forall rj in 0..R { t.c[rj].e[ci] == m.c[ci].e[rj] } }
    {
        for j in 0..R
            invariant forall ci in 0..i { forall rj in 0..R { t.c[rj].e[ci] == m.c[ci].e[rj] } }
            invariant forall rj in 0..j { t.c[rj].e[i] == m.c[i].e[rj] }
        {
            t.c[j].e[i] = m.c[i].e[j];
        }
    }
    return t;
}

/// Computes the element-wise (Hadamard) product of `x` and `y`.
pub const fn matrix_comp_mult<T: Scalar, const C: usize, const R: usize>(x: Mat<T, C, R>, y: Mat<T, C, R>) Mat<T, C, R> {
    let mut m = x;
    for i in 0..C {
        m.c[i] = x.c[i] * y.c[i];
    }
    return m;
}

/// Computes the outer product `c * transpose(r)` (column `i` is `c * r[i]`).
pub fn outer_product<T: Scalar, const R: usize, const C: usize>(c: Vec<T, R>, r: Vec<T, C>) Mat<T, C, R> {
    let mut m = Mat::<T, C, R>::zero();
    for i in 0..C {
        m.c[i] = c * r.e[i];
    }
    return m;
}

const fn mc<T: Scalar, const C: usize, const R: usize>(m: &Mat<T, C, R>, col: usize, row: usize) T {
    return m.c[col].e[row];
}

const fn mc_set<T: Scalar, const C: usize, const R: usize>(m: &mut Mat<T, C, R>, col: usize, row: usize, v: T) {
    m.c[col].e[row] = v;
}

/// Computes the determinant of a 2x2, 3x3, or 4x4 matrix by cofactor expansion.
///
/// Note: `N` must be `2`, `3`, or `4` (enforced by `static_assert`).
pub const fn determinant<T: Scalar, const N: usize>(m: Mat<T, N, N>) T {
    static_assert(N >= 2 && N <= 4, "determinant of a 2x2, 3x3 or 4x4 matrix");
    if N == 2 {
        return mc(&m, 0, 0) * mc(&m, 1, 1) - mc(&m, 1, 0) * mc(&m, 0, 1);
    }
    if N == 3 {
        return mc(&m, 0, 0) * (mc(&m, 1, 1) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 1, 2)) - mc(&m, 1, 0) * (mc(&m, 0, 1) * mc(
            &m,
            2,
            2,
        ) - mc(&m, 2, 1) * mc(&m, 0, 2)) + mc(&m, 2, 0) * (mc(&m, 0, 1) * mc(&m, 1, 2) - mc(&m, 1, 1) * mc(&m, 0, 2));
    }
    let s00 = mc(&m, 2, 2) * mc(&m, 3, 3) - mc(&m, 3, 2) * mc(&m, 2, 3);
    let s01 = mc(&m, 2, 1) * mc(&m, 3, 3) - mc(&m, 3, 1) * mc(&m, 2, 3);
    let s02 = mc(&m, 2, 1) * mc(&m, 3, 2) - mc(&m, 3, 1) * mc(&m, 2, 2);
    let s03 = mc(&m, 2, 0) * mc(&m, 3, 3) - mc(&m, 3, 0) * mc(&m, 2, 3);
    let s04 = mc(&m, 2, 0) * mc(&m, 3, 2) - mc(&m, 3, 0) * mc(&m, 2, 2);
    let s05 = mc(&m, 2, 0) * mc(&m, 3, 1) - mc(&m, 3, 0) * mc(&m, 2, 1);
    let d0 = mc(&m, 1, 1) * s00 - mc(&m, 1, 2) * s01 + mc(&m, 1, 3) * s02;
    let d1 = -(mc(&m, 1, 0) * s00 - mc(&m, 1, 2) * s03 + mc(&m, 1, 3) * s04);
    let d2 = mc(&m, 1, 0) * s01 - mc(&m, 1, 1) * s03 + mc(&m, 1, 3) * s05;
    let d3 = -(mc(&m, 1, 0) * s02 - mc(&m, 1, 1) * s04 + mc(&m, 1, 2) * s05);
    return mc(&m, 0, 0) * d0 + mc(&m, 0, 1) * d1 + mc(&m, 0, 2) * d2 + mc(&m, 0, 3) * d3;
}

/// Dispatch interface for [`inverse`] (implemented by 2x2, 3x3, and 4x4 float matrices and `Quat`).
pub interface Invertible: Copy {
    /// Returns the multiplicative inverse of `self`.
    fn inverse(self: Self) Self;
}

/// Computes the inverse of a 2x2, 3x3, or 4x4 float matrix (by cofactors) or a quaternion.
///
/// Note: a singular matrix produces infinities or NaNs.
pub fn inverse<G: Invertible>(x: G) G {
    return x.inverse();
}

extend<T: Float> Mat<T, 2, 2> as Invertible {
    pub fn inverse(self: Mat<T, 2, 2>) Mat<T, 2, 2> {
        return mat_inverse(self);
    }
}

extend<T: Float> Mat<T, 3, 3> as Invertible {
    pub fn inverse(self: Mat<T, 3, 3>) Mat<T, 3, 3> {
        return mat_inverse(self);
    }
}

extend<T: Float> Mat<T, 4, 4> as Invertible {
    pub fn inverse(self: Mat<T, 4, 4>) Mat<T, 4, 4> {
        return mat_inverse(self);
    }
}

fn mat_inverse<T: Float, const N: usize>(m: Mat<T, N, N>) Mat<T, N, N> {
    static_assert(N >= 2 && N <= 4, "inverse of a 2x2, 3x3 or 4x4 matrix");
    let mut r = m;
    if N == 2 {
        let od = T::one() / (mc(&m, 0, 0) * mc(&m, 1, 1) - mc(&m, 1, 0) * mc(&m, 0, 1));
        mc_set(&mut r, 0, 0, mc(&m, 1, 1) * od);
        mc_set(&mut r, 0, 1, -mc(&m, 0, 1) * od);
        mc_set(&mut r, 1, 0, -mc(&m, 1, 0) * od);
        mc_set(&mut r, 1, 1, mc(&m, 0, 0) * od);
        return r;
    }
    if N == 3 {
        let od = T::one() / (mc(&m, 0, 0) * (mc(&m, 1, 1) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 1, 2)) - mc(&m, 1, 0) * (mc(
            &m,
            0,
            1,
        ) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 0, 2)) + mc(&m, 2, 0) * (mc(&m, 0, 1) * mc(&m, 1, 2) - mc(&m, 1, 1) * mc(
            &m,
            0,
            2,
        )));
        mc_set(&mut r, 0, 0, (mc(&m, 1, 1) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 1, 2)) * od);
        mc_set(&mut r, 1, 0, -(mc(&m, 1, 0) * mc(&m, 2, 2) - mc(&m, 2, 0) * mc(&m, 1, 2)) * od);
        mc_set(&mut r, 2, 0, (mc(&m, 1, 0) * mc(&m, 2, 1) - mc(&m, 2, 0) * mc(&m, 1, 1)) * od);
        mc_set(&mut r, 0, 1, -(mc(&m, 0, 1) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 0, 2)) * od);
        mc_set(&mut r, 1, 1, (mc(&m, 0, 0) * mc(&m, 2, 2) - mc(&m, 2, 0) * mc(&m, 0, 2)) * od);
        mc_set(&mut r, 2, 1, -(mc(&m, 0, 0) * mc(&m, 2, 1) - mc(&m, 2, 0) * mc(&m, 0, 1)) * od);
        mc_set(&mut r, 0, 2, (mc(&m, 0, 1) * mc(&m, 1, 2) - mc(&m, 1, 1) * mc(&m, 0, 2)) * od);
        mc_set(&mut r, 1, 2, -(mc(&m, 0, 0) * mc(&m, 1, 2) - mc(&m, 1, 0) * mc(&m, 0, 2)) * od);
        mc_set(&mut r, 2, 2, (mc(&m, 0, 0) * mc(&m, 1, 1) - mc(&m, 1, 0) * mc(&m, 0, 1)) * od);
        return r;
    }
    let c00 = mc(&m, 2, 2) * mc(&m, 3, 3) - mc(&m, 3, 2) * mc(&m, 2, 3);
    let c02 = mc(&m, 1, 2) * mc(&m, 3, 3) - mc(&m, 3, 2) * mc(&m, 1, 3);
    let c03 = mc(&m, 1, 2) * mc(&m, 2, 3) - mc(&m, 2, 2) * mc(&m, 1, 3);
    let c04 = mc(&m, 2, 1) * mc(&m, 3, 3) - mc(&m, 3, 1) * mc(&m, 2, 3);
    let c06 = mc(&m, 1, 1) * mc(&m, 3, 3) - mc(&m, 3, 1) * mc(&m, 1, 3);
    let c07 = mc(&m, 1, 1) * mc(&m, 2, 3) - mc(&m, 2, 1) * mc(&m, 1, 3);
    let c08 = mc(&m, 2, 1) * mc(&m, 3, 2) - mc(&m, 3, 1) * mc(&m, 2, 2);
    let c10 = mc(&m, 1, 1) * mc(&m, 3, 2) - mc(&m, 3, 1) * mc(&m, 1, 2);
    let c11 = mc(&m, 1, 1) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 1, 2);
    let c12 = mc(&m, 2, 0) * mc(&m, 3, 3) - mc(&m, 3, 0) * mc(&m, 2, 3);
    let c14 = mc(&m, 1, 0) * mc(&m, 3, 3) - mc(&m, 3, 0) * mc(&m, 1, 3);
    let c15 = mc(&m, 1, 0) * mc(&m, 2, 3) - mc(&m, 2, 0) * mc(&m, 1, 3);
    let c16 = mc(&m, 2, 0) * mc(&m, 3, 2) - mc(&m, 3, 0) * mc(&m, 2, 2);
    let c18 = mc(&m, 1, 0) * mc(&m, 3, 2) - mc(&m, 3, 0) * mc(&m, 1, 2);
    let c19 = mc(&m, 1, 0) * mc(&m, 2, 2) - mc(&m, 2, 0) * mc(&m, 1, 2);
    let c20 = mc(&m, 2, 0) * mc(&m, 3, 1) - mc(&m, 3, 0) * mc(&m, 2, 1);
    let c22 = mc(&m, 1, 0) * mc(&m, 3, 1) - mc(&m, 3, 0) * mc(&m, 1, 1);
    let c23 = mc(&m, 1, 0) * mc(&m, 2, 1) - mc(&m, 2, 0) * mc(&m, 1, 1);
    let f0 = Vec::<T, 4> { e: [c00, c00, c02, c03] };
    let f1 = Vec::<T, 4> { e: [c04, c04, c06, c07] };
    let f2 = Vec::<T, 4> { e: [c08, c08, c10, c11] };
    let f3 = Vec::<T, 4> { e: [c12, c12, c14, c15] };
    let f4 = Vec::<T, 4> { e: [c16, c16, c18, c19] };
    let f5 = Vec::<T, 4> { e: [c20, c20, c22, c23] };
    let v0 = Vec::<T, 4> { e: [mc(&m, 1, 0), mc(&m, 0, 0), mc(&m, 0, 0), mc(&m, 0, 0)] };
    let v1 = Vec::<T, 4> { e: [mc(&m, 1, 1), mc(&m, 0, 1), mc(&m, 0, 1), mc(&m, 0, 1)] };
    let v2 = Vec::<T, 4> { e: [mc(&m, 1, 2), mc(&m, 0, 2), mc(&m, 0, 2), mc(&m, 0, 2)] };
    let v3 = Vec::<T, 4> { e: [mc(&m, 1, 3), mc(&m, 0, 3), mc(&m, 0, 3), mc(&m, 0, 3)] };
    let i0 = v1 * f0 - v2 * f1 + v3 * f2;
    let i1 = v0 * f0 - v2 * f3 + v3 * f4;
    let i2 = v0 * f1 - v1 * f3 + v3 * f5;
    let i3 = v0 * f2 - v1 * f4 + v2 * f5;
    let p = T::one();
    let n = -T::one();
    let sa = Vec::<T, 4> { e: [p, n, p, n] };
    let sb = Vec::<T, 4> { e: [n, p, n, p] };
    let c0 = i0 * sa;
    let c1 = i1 * sb;
    let c2 = i2 * sa;
    let c3 = i3 * sb;
    let row0 = Vec::<T, 4> { e: [c0.e[0], c1.e[0], c2.e[0], c3.e[0]] };
    let d = mc(&m, 0, 0) * row0.e[0];
    let e1 = mc(&m, 0, 1) * row0.e[1];
    let e2 = mc(&m, 0, 2) * row0.e[2];
    let e3 = mc(&m, 0, 3) * row0.e[3];
    let od = T::one() / (d + e1 + (e2 + e3));
    let cs = [c0, c1, c2, c3];
    for k in 0usize..4 {
        for j in 0usize..4 {
            mc_set(&mut r, k, j, cs[k].e[j] * od);
        }
    }
    return r;
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as ValuePtr<T> {
    pub fn value_ptr(self: &Mat<T, C, R>) *const T {
        return &self.c[0].e[0];
    }
    pub fn value_ptr_mut(self: &mut Mat<T, C, R>) *mut T {
        return &mut self.c[0].e[0];
    }
}

unsafe fn mat_from_ptr<T: Scalar, const C: usize, const R: usize>(ptr: *const T) Mat<T, C, R> {
    let mut m = Mat::<T, C, R>::zero();
    for i in 0..C {
        for j in 0..R {
            m.c[i].e[j] = ptr[i * R + j];
        }
    }
    return m;
}

/// Reads a 2x2 column-major matrix from 4 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 4 contiguous `T` values.
pub unsafe fn make_mat2x2<T: Scalar>(ptr: *const T) Mat<T, 2, 2> {
    return mat_from_ptr::<T, 2, 2>(ptr);
}

/// Reads a 2x3 column-major matrix from 6 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 6 contiguous `T` values.
pub unsafe fn make_mat2x3<T: Scalar>(ptr: *const T) Mat<T, 2, 3> {
    return mat_from_ptr::<T, 2, 3>(ptr);
}

/// Reads a 2x4 column-major matrix from 8 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 8 contiguous `T` values.
pub unsafe fn make_mat2x4<T: Scalar>(ptr: *const T) Mat<T, 2, 4> {
    return mat_from_ptr::<T, 2, 4>(ptr);
}

/// Reads a 3x2 column-major matrix from 6 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 6 contiguous `T` values.
pub unsafe fn make_mat3x2<T: Scalar>(ptr: *const T) Mat<T, 3, 2> {
    return mat_from_ptr::<T, 3, 2>(ptr);
}

/// Reads a 3x3 column-major matrix from 9 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 9 contiguous `T` values.
pub unsafe fn make_mat3x3<T: Scalar>(ptr: *const T) Mat<T, 3, 3> {
    return mat_from_ptr::<T, 3, 3>(ptr);
}

/// Reads a 3x4 column-major matrix from 12 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 12 contiguous `T` values.
pub unsafe fn make_mat3x4<T: Scalar>(ptr: *const T) Mat<T, 3, 4> {
    return mat_from_ptr::<T, 3, 4>(ptr);
}

/// Reads a 4x2 column-major matrix from 8 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 8 contiguous `T` values.
pub unsafe fn make_mat4x2<T: Scalar>(ptr: *const T) Mat<T, 4, 2> {
    return mat_from_ptr::<T, 4, 2>(ptr);
}

/// Reads a 4x3 column-major matrix from 12 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 12 contiguous `T` values.
pub unsafe fn make_mat4x3<T: Scalar>(ptr: *const T) Mat<T, 4, 3> {
    return mat_from_ptr::<T, 4, 3>(ptr);
}

/// Reads a 4x4 column-major matrix from 16 contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 16 contiguous `T` values.
pub unsafe fn make_mat4x4<T: Scalar>(ptr: *const T) Mat<T, 4, 4> {
    return mat_from_ptr::<T, 4, 4>(ptr);
}

/// Reads a 2x2 column-major matrix from `ptr` (alias for [`make_mat2x2`]).
///
/// Safety: `ptr` must be valid for reading 4 contiguous `T` values.
pub unsafe fn make_mat2<T: Scalar>(ptr: *const T) Mat<T, 2, 2> {
    return mat_from_ptr::<T, 2, 2>(ptr);
}

/// Reads a 3x3 column-major matrix from `ptr` (alias for [`make_mat3x3`]).
///
/// Safety: `ptr` must be valid for reading 9 contiguous `T` values.
pub unsafe fn make_mat3<T: Scalar>(ptr: *const T) Mat<T, 3, 3> {
    return mat_from_ptr::<T, 3, 3>(ptr);
}

/// Reads a 4x4 column-major matrix from `ptr` (alias for [`make_mat4x4`]).
///
/// Safety: `ptr` must be valid for reading 16 contiguous `T` values.
pub unsafe fn make_mat4<T: Scalar>(ptr: *const T) Mat<T, 4, 4> {
    return mat_from_ptr::<T, 4, 4>(ptr);
}

/// Returns row `index` of `m` as a `Vec<T, C>`.
///
/// Panics: if `index >= R`.
pub fn row<T: Scalar, const C: usize, const R: usize>(m: Mat<T, C, R>, index: usize) Vec<T, C> {
    assert(index < R, "row: index out of bounds");
    let mut r = Vec::<T, C>::zero();
    for i in 0..C {
        r.e[i] = m.c[i].e[index];
    }
    return r;
}

/// Returns a copy of `m` with row `index` replaced by `x`.
///
/// Panics: if `index >= R`.
pub fn set_row<T: Scalar, const C: usize, const R: usize>(m: Mat<T, C, R>, index: usize, x: Vec<T, C>) Mat<T, C, R> {
    assert(index < R, "set_row: index out of bounds");
    let mut r = m;
    for i in 0..C {
        r.c[i].e[index] = x.e[i];
    }
    return r;
}

/// Returns column `index` of `m`.
///
/// Panics: if `index >= C`.
pub const fn column<T: Scalar, const C: usize, const R: usize>(m: Mat<T, C, R>, index: usize) Vec<T, R> {
    return m[index];
}

/// Returns a copy of `m` with column `index` replaced by `x`.
///
/// Panics: if `index >= C`.
pub const fn set_column<T: Scalar, const C: usize, const R: usize>(m: Mat<T, C, R>, index: usize, x: Vec<T, R>) Mat<
    T,
    C,
    R
> {
    let mut r = m;
    r[index] = x;
    return r;
}

/// Dispatch interface for [`affine_inverse`] (implemented by 3x3 and 4x4 float matrices).
pub interface AffineInverse: Copy {
    /// Computes the inverse assuming `self` is an affine transform (last row `0, .., 0, 1`).
    fn affine_inverse(self: Self) Self;
}

/// Inverts an affine 3x3 or 4x4 matrix by inverting its linear block (faster than [`inverse`]).
pub fn affine_inverse<G: AffineInverse>(m: G) G {
    return m.affine_inverse();
}

extend<T: Float> Mat<T, 3, 3> as AffineInverse {
    pub fn affine_inverse(self: Mat<T, 3, 3>) Mat<T, 3, 3> {
        let inv = mat_inverse(Mat::<T, 2, 2>::from_mat(self));
        let t = -inv * self.c[2].truncate::<2>();
        return Mat::<T, 3, 3>::cols(inv.c[0].append(T::zero()), inv.c[1].append(T::zero()), t.append(T::one()));
    }
}

extend<T: Float> Mat<T, 4, 4> as AffineInverse {
    pub fn affine_inverse(self: Mat<T, 4, 4>) Mat<T, 4, 4> {
        let inv = mat_inverse(Mat::<T, 3, 3>::from_mat(self));
        let t = -inv * self.c[3].truncate::<3>();
        return Mat::<T, 4, 4>::cols(
            inv.c[0].append(T::zero()),
            inv.c[1].append(T::zero()),
            inv.c[2].append(T::zero()),
            t.append(T::one()),
        );
    }
}

/// Computes the transposed inverse of a 2x2, 3x3, or 4x4 float matrix by cofactors.
///
/// Note: `N` must be `2`, `3`, or `4` (enforced by `static_assert`); the 2x2 case returns the
/// untransposed inverse for GLM compatibility.
pub const fn inverse_transpose<T: Float, const N: usize>(m: Mat<T, N, N>) Mat<T, N, N> {
    static_assert(N >= 2 && N <= 4, "inverse_transpose of a 2x2, 3x3 or 4x4 matrix");
    let mut r = m;
    if N == 2 {
        let d = mc(&m, 0, 0) * mc(&m, 1, 1) - mc(&m, 1, 0) * mc(&m, 0, 1);
        mc_set(&mut r, 0, 0, mc(&m, 1, 1) / d);
        mc_set(&mut r, 0, 1, -mc(&m, 0, 1) / d);
        mc_set(&mut r, 1, 0, -mc(&m, 1, 0) / d);
        mc_set(&mut r, 1, 1, mc(&m, 0, 0) / d);
        return r;
    }
    if N == 3 {
        let d = mc(&m, 0, 0) * (mc(&m, 1, 1) * mc(&m, 2, 2) - mc(&m, 1, 2) * mc(&m, 2, 1)) - mc(&m, 0, 1) * (mc(
            &m,
            1,
            0,
        ) * mc(&m, 2, 2) - mc(&m, 1, 2) * mc(&m, 2, 0)) + mc(&m, 0, 2) * (mc(&m, 1, 0) * mc(&m, 2, 1) - mc(&m, 1, 1) * mc(
            &m,
            2,
            0,
        ));
        mc_set(&mut r, 0, 0, mc(&m, 1, 1) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 1, 2));
        mc_set(&mut r, 0, 1, -(mc(&m, 1, 0) * mc(&m, 2, 2) - mc(&m, 2, 0) * mc(&m, 1, 2)));
        mc_set(&mut r, 0, 2, mc(&m, 1, 0) * mc(&m, 2, 1) - mc(&m, 2, 0) * mc(&m, 1, 1));
        mc_set(&mut r, 1, 0, -(mc(&m, 0, 1) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 0, 2)));
        mc_set(&mut r, 1, 1, mc(&m, 0, 0) * mc(&m, 2, 2) - mc(&m, 2, 0) * mc(&m, 0, 2));
        mc_set(&mut r, 1, 2, -(mc(&m, 0, 0) * mc(&m, 2, 1) - mc(&m, 2, 0) * mc(&m, 0, 1)));
        mc_set(&mut r, 2, 0, mc(&m, 0, 1) * mc(&m, 1, 2) - mc(&m, 1, 1) * mc(&m, 0, 2));
        mc_set(&mut r, 2, 1, -(mc(&m, 0, 0) * mc(&m, 1, 2) - mc(&m, 1, 0) * mc(&m, 0, 2)));
        mc_set(&mut r, 2, 2, mc(&m, 0, 0) * mc(&m, 1, 1) - mc(&m, 1, 0) * mc(&m, 0, 1));
        for k in 0usize..3 {
            for j in 0usize..3 {
                mc_set(&mut r, k, j, mc(&r, k, j) / d);
            }
        }
        return r;
    }
    let s00 = mc(&m, 2, 2) * mc(&m, 3, 3) - mc(&m, 3, 2) * mc(&m, 2, 3);
    let s01 = mc(&m, 2, 1) * mc(&m, 3, 3) - mc(&m, 3, 1) * mc(&m, 2, 3);
    let s02 = mc(&m, 2, 1) * mc(&m, 3, 2) - mc(&m, 3, 1) * mc(&m, 2, 2);
    let s03 = mc(&m, 2, 0) * mc(&m, 3, 3) - mc(&m, 3, 0) * mc(&m, 2, 3);
    let s04 = mc(&m, 2, 0) * mc(&m, 3, 2) - mc(&m, 3, 0) * mc(&m, 2, 2);
    let s05 = mc(&m, 2, 0) * mc(&m, 3, 1) - mc(&m, 3, 0) * mc(&m, 2, 1);
    let s06 = mc(&m, 1, 2) * mc(&m, 3, 3) - mc(&m, 3, 2) * mc(&m, 1, 3);
    let s07 = mc(&m, 1, 1) * mc(&m, 3, 3) - mc(&m, 3, 1) * mc(&m, 1, 3);
    let s08 = mc(&m, 1, 1) * mc(&m, 3, 2) - mc(&m, 3, 1) * mc(&m, 1, 2);
    let s09 = mc(&m, 1, 0) * mc(&m, 3, 3) - mc(&m, 3, 0) * mc(&m, 1, 3);
    let s10 = mc(&m, 1, 0) * mc(&m, 3, 2) - mc(&m, 3, 0) * mc(&m, 1, 2);
    let s11 = mc(&m, 1, 0) * mc(&m, 3, 1) - mc(&m, 3, 0) * mc(&m, 1, 1);
    let s12 = mc(&m, 1, 2) * mc(&m, 2, 3) - mc(&m, 2, 2) * mc(&m, 1, 3);
    let s13 = mc(&m, 1, 1) * mc(&m, 2, 3) - mc(&m, 2, 1) * mc(&m, 1, 3);
    let s14 = mc(&m, 1, 1) * mc(&m, 2, 2) - mc(&m, 2, 1) * mc(&m, 1, 2);
    let s15 = mc(&m, 1, 0) * mc(&m, 2, 3) - mc(&m, 2, 0) * mc(&m, 1, 3);
    let s16 = mc(&m, 1, 0) * mc(&m, 2, 2) - mc(&m, 2, 0) * mc(&m, 1, 2);
    let s17 = mc(&m, 1, 0) * mc(&m, 2, 1) - mc(&m, 2, 0) * mc(&m, 1, 1);
    let a0 = mc(&m, 0, 0);
    let a1 = mc(&m, 0, 1);
    let a2 = mc(&m, 0, 2);
    let a3 = mc(&m, 0, 3);
    let b0 = mc(&m, 1, 0);
    let b1 = mc(&m, 1, 1);
    let b2 = mc(&m, 1, 2);
    let b3 = mc(&m, 1, 3);
    mc_set(&mut r, 0, 0, b1 * s00 - b2 * s01 + b3 * s02);
    mc_set(&mut r, 0, 1, -(b0 * s00 - b2 * s03 + b3 * s04));
    mc_set(&mut r, 0, 2, b0 * s01 - b1 * s03 + b3 * s05);
    mc_set(&mut r, 0, 3, -(b0 * s02 - b1 * s04 + b2 * s05));
    mc_set(&mut r, 1, 0, -(a1 * s00 - a2 * s01 + a3 * s02));
    mc_set(&mut r, 1, 1, a0 * s00 - a2 * s03 + a3 * s04);
    mc_set(&mut r, 1, 2, -(a0 * s01 - a1 * s03 + a3 * s05));
    mc_set(&mut r, 1, 3, a0 * s02 - a1 * s04 + a2 * s05);
    mc_set(&mut r, 2, 0, a1 * s06 - a2 * s07 + a3 * s08);
    mc_set(&mut r, 2, 1, -(a0 * s06 - a2 * s09 + a3 * s10));
    mc_set(&mut r, 2, 2, a0 * s07 - a1 * s09 + a3 * s11);
    mc_set(&mut r, 2, 3, -(a0 * s08 - a1 * s10 + a2 * s11));
    mc_set(&mut r, 3, 0, -(a1 * s12 - a2 * s13 + a3 * s14));
    mc_set(&mut r, 3, 1, a0 * s12 - a2 * s15 + a3 * s16);
    mc_set(&mut r, 3, 2, -(a0 * s13 - a1 * s15 + a3 * s17));
    mc_set(&mut r, 3, 3, a0 * s14 - a1 * s16 + a2 * s17);
    let d = a0 * mc(&r, 0, 0) + a1 * mc(&r, 0, 1) + a2 * mc(&r, 0, 2) + a3 * mc(&r, 0, 3);
    for k in 0usize..4 {
        for j in 0usize..4 {
            mc_set(&mut r, k, j, mc(&r, k, j) / d);
        }
    }
    return r;
}

/// Builds a 2x2 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal2x2<T: Scalar>(v: Vec<T, 2>) Mat<T, 2, 2> {
    return diagonal_of(v);
}

/// Builds a 2x3 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal2x3<T: Scalar>(v: Vec<T, 2>) Mat<T, 2, 3> {
    return diagonal_of(v);
}

/// Builds a 2x4 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal2x4<T: Scalar>(v: Vec<T, 2>) Mat<T, 2, 4> {
    return diagonal_of(v);
}

/// Builds a 3x2 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal3x2<T: Scalar>(v: Vec<T, 2>) Mat<T, 3, 2> {
    return diagonal_of(v);
}

/// Builds a 3x3 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal3x3<T: Scalar>(v: Vec<T, 3>) Mat<T, 3, 3> {
    return diagonal_of(v);
}

/// Builds a 3x4 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal3x4<T: Scalar>(v: Vec<T, 3>) Mat<T, 3, 4> {
    return diagonal_of(v);
}

/// Builds a 4x2 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal4x2<T: Scalar>(v: Vec<T, 2>) Mat<T, 4, 2> {
    return diagonal_of(v);
}

/// Builds a 4x3 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal4x3<T: Scalar>(v: Vec<T, 3>) Mat<T, 4, 3> {
    return diagonal_of(v);
}

/// Builds a 4x4 matrix with `v` on the main diagonal and `0` elsewhere.
pub fn diagonal4x4<T: Scalar>(v: Vec<T, 4>) Mat<T, 4, 4> {
    return diagonal_of(v);
}

fn diagonal_of<T: Scalar, const C: usize, const R: usize, const N: usize>(v: Vec<T, N>) Mat<T, C, R> {
    static_assert(N <= C && N <= R, "diagonal longer than the matrix");
    let mut r = Mat::<T, C, R>::identity();
    for i in 0..N {
        r.c[i].e[i] = v.e[i];
    }
    return r;
}

/// Dispatch interface for [`adjugate`] (implemented by 2x2, 3x3, and 4x4 matrices).
pub interface Adjugate: Copy {
    /// Returns the transposed cofactor matrix of `self`.
    fn adjugate(self: Self) Self;
}

/// Computes the adjugate (transposed cofactor matrix) of a 2x2, 3x3, or 4x4 matrix.
pub fn adjugate<G: Adjugate>(m: G) G {
    return m.adjugate();
}

extend<T: Scalar> Mat<T, 2, 2> as Adjugate {
    pub fn adjugate(self: Mat<T, 2, 2>) Mat<T, 2, 2> {
        let m = self.c;
        return Mat::<T, 2, 2>::new(m[1].e[1], -m[0].e[1], -m[1].e[0], m[0].e[0]);
    }
}

extend<T: Scalar> Mat<T, 3, 3> as Adjugate {
    pub fn adjugate(self: Mat<T, 3, 3>) Mat<T, 3, 3> {
        let m = self.c;
        let m00 = determinant(Mat::<T, 2, 2>::new(m[1].e[1], m[2].e[1], m[1].e[2], m[2].e[2]));
        let m01 = determinant(Mat::<T, 2, 2>::new(m[0].e[1], m[2].e[1], m[0].e[2], m[2].e[2]));
        let m02 = determinant(Mat::<T, 2, 2>::new(m[0].e[1], m[1].e[1], m[0].e[2], m[1].e[2]));
        let m10 = determinant(Mat::<T, 2, 2>::new(m[1].e[0], m[2].e[0], m[1].e[2], m[2].e[2]));
        let m11 = determinant(Mat::<T, 2, 2>::new(m[0].e[0], m[2].e[0], m[0].e[2], m[2].e[2]));
        let m12 = determinant(Mat::<T, 2, 2>::new(m[0].e[0], m[1].e[0], m[0].e[2], m[1].e[2]));
        let m20 = determinant(Mat::<T, 2, 2>::new(m[1].e[0], m[2].e[0], m[1].e[1], m[2].e[1]));
        let m21 = determinant(Mat::<T, 2, 2>::new(m[0].e[0], m[2].e[0], m[0].e[1], m[2].e[1]));
        let m22 = determinant(Mat::<T, 2, 2>::new(m[0].e[0], m[1].e[0], m[0].e[1], m[1].e[1]));
        return Mat::<T, 3, 3>::new(m00, -m01, m02, -m10, m11, -m12, m20, -m21, m22);
    }
}

extend<T: Scalar> Mat<T, 4, 4> as Adjugate {
    pub fn adjugate(self: Mat<T, 4, 4>) Mat<T, 4, 4> {
        let (a, b, c, d) = (self.c[0].e, self.c[1].e, self.c[2].e, self.c[3].e);
        let m00 = determinant(Mat::<T, 3, 3>::new(b[1], b[2], b[3], c[1], c[2], c[3], d[1], d[2], d[3]));
        let m01 = determinant(Mat::<T, 3, 3>::new(b[0], b[2], b[3], c[0], c[2], c[3], d[0], d[2], d[3]));
        let m02 = determinant(Mat::<T, 3, 3>::new(b[0], b[1], b[3], c[0], c[1], c[3], d[0], d[1], d[3]));
        let m03 = determinant(Mat::<T, 3, 3>::new(b[0], b[1], b[2], c[0], c[1], c[2], d[0], d[1], d[2]));
        let m10 = determinant(Mat::<T, 3, 3>::new(a[1], a[2], a[3], c[1], c[2], c[3], d[1], d[2], d[3]));
        let m11 = determinant(Mat::<T, 3, 3>::new(a[0], a[2], a[3], c[0], c[2], c[3], d[0], d[2], d[3]));
        let m12 = determinant(Mat::<T, 3, 3>::new(a[0], a[1], a[3], c[0], c[1], c[3], d[0], d[1], d[3]));
        let m13 = determinant(Mat::<T, 3, 3>::new(a[0], a[1], a[2], c[0], c[1], c[2], d[0], d[1], d[2]));
        let m20 = determinant(Mat::<T, 3, 3>::new(a[1], a[2], a[3], b[1], b[2], b[3], d[1], d[2], d[3]));
        let m21 = determinant(Mat::<T, 3, 3>::new(a[0], a[2], a[3], b[0], b[2], b[3], d[0], d[2], d[3]));
        let m22 = determinant(Mat::<T, 3, 3>::new(a[0], a[1], a[3], b[0], b[1], b[3], d[0], d[1], d[3]));
        let m23 = determinant(Mat::<T, 3, 3>::new(a[0], a[1], a[2], b[0], b[1], b[2], d[0], d[1], d[2]));
        let m30 = determinant(Mat::<T, 3, 3>::new(a[1], a[2], a[3], b[1], b[2], b[3], c[1], c[2], c[3]));
        let m31 = determinant(Mat::<T, 3, 3>::new(a[0], a[2], a[3], b[0], b[2], b[3], c[0], c[2], c[3]));
        let m32 = determinant(Mat::<T, 3, 3>::new(a[0], a[1], a[3], b[0], b[1], b[3], c[0], c[1], c[3]));
        let m33 = determinant(Mat::<T, 3, 3>::new(a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2]));
        return Mat::<T, 4, 4>::new(
            m00,
            -m10,
            m20,
            -m30,
            -m01,
            m11,
            -m21,
            m31,
            m02,
            -m12,
            m22,
            -m32,
            -m03,
            m13,
            -m23,
            m33,
        );
    }
}
