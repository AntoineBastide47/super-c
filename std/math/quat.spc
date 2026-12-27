// Quaternions (`Quat<T>`) stored as `(x, y, z, w)` and constructed `w` first (`Quat::new(w, x, y, z)`).
// `q * v` rotates vector `v` and `v * q` applies the inverse rotation.
// Shared names (`dot`, `normalize`, `cross`, `inverse`, `exp`, `log`, `mix`, `rotate`) implement
// their dispatch interfaces; `cross_quat_vec`, `cross_vec_quat`, and `quat_rotate` rotate vectors.
import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
import std::math::common as *;
import std::math::elementary as *;
import std::math::geometric as *;
import std::math::compare as *;
import std::math::transform as *;

/// Quaternion `w + xi + yj + zk` stored in `(x, y, z, w)` memory order.
///
/// Construct with [`Quat::new`] (`w` first) or [`angle_axis`].
///
/// ```superc
/// # import std::math::all as *;
/// # fn main() i32 {
/// let q = angle_axis(half_pi::<f32>(), vec3::new(0.0, 0.0, 1.0));
/// let v = q * vec3::new(1.0, 0.0, 0.0);
/// assert(abs(v.x()) < 1e-5 && abs(v.y() - 1.0) < 1e-5);
/// # return 0;
/// # }
/// ```
pub struct Quat<T: Float> {
    /// `i` (x) imaginary component.
    pub x: T,
    /// `j` (y) imaginary component.
    pub y: T,
    /// `k` (z) imaginary component.
    pub z: T,
    /// Scalar (real) component.
    pub w: T,
}

/// Single-precision quaternion (`Quat<f32>`).
pub type quat = Quat<f32>;
/// Single-precision quaternion (`Quat<f32>`).
pub type fquat = Quat<f32>;
/// Single-precision quaternion (`Quat<f32>`).
pub type f32quat = Quat<f32>;
/// Double-precision quaternion (`Quat<f64>`).
pub type dquat = Quat<f64>;
/// Double-precision quaternion (`Quat<f64>`).
pub type f64quat = Quat<f64>;

/// Dispatch interface for [`slerp`] (implemented by [`Quat`] and unit `Vec<T, 3>`).
pub interface Slerp<T: Float>: Copy {
    /// Spherically interpolates from `self` to `y` by factor `a`.
    fn slerp(self: Self, y: Self, a: T) Self;
}

/// Dispatch interface for [`lerp`] (implemented by [`Quat`] and `DualQuat`).
pub interface Lerp<T: Float>: Copy {
    /// Linearly interpolates from `self` to `y` by factor `a`.
    fn lerp(self: Self, y: Self, a: T) Self;
}

/// Dispatch interface for [`quat_rotate`] (implemented by `Vec<T, 3>` and `Vec<T, 4>`).
pub interface QuatRotate<T: Float>: Copy {
    /// Rotates `self` by quaternion `q`.
    fn quat_rotate(self: Self, q: Quat<T>) Self;
}

extend<T: Float> Quat<T> {
    /// Constructs `w + xi + yj + zk` with the scalar component `w` first.
    @always_inline
    pub const fn new(w: T, x: T, y: T, z: T) Quat<T> {
        return Quat::<T> { x: x, y: y, z: z, w: w };
    }
    /// Constructs a quaternion from scalar part `s` and vector part `v`.
    @always_inline
    pub const fn from_scalar_vec(s: T, v: Vec<T, 3>) Quat<T> {
        return Quat::<T> { x: v.e[0], y: v.e[1], z: v.e[2], w: s };
    }
    /// Number of scalar components (`4`).
    pub const LEN: usize = 4;

    /// Returns the identity rotation `1 + 0i + 0j + 0k`.
    @always_inline
    pub fn identity() Quat<T> {
        return Quat::<T> { x: T::zero(), y: T::zero(), z: T::zero(), w: T::one() };
    }
    /// Casts every component to float type `U`.
    pub fn cast<U: Float>(self: Quat<T>) Quat<U> {
        return Quat::<U> { x: self.x.cast::<U>(), y: self.y.cast::<U>(), z: self.z.cast::<U>(), w: self.w.cast::<U>() };
    }
    /// Builds the normalized shortest-arc rotation turning direction `u` onto `v`.
    ///
    /// Note: for opposite vectors, returns a 180-degree rotation around an axis orthogonal to `u`.
    pub fn from_vectors(u: Vec<T, 3>, v: Vec<T, 3>) Quat<T> {
        let norm_u_norm_v = (dot(u, u) * dot(v, v)).sqrt();
        let real_part = norm_u_norm_v + dot(u, v);
        if real_part.less(T::from_f32(1e-6) * norm_u_norm_v) {
            let t = if u.e[0].abs().greater(u.e[2].abs()) {
                Vec::<T, 3>::new(-u.e[1], u.e[0], T::zero())
            } else {
                Vec::<T, 3>::new(T::zero(), -u.e[2], u.e[1])
            };
            return normalize(Quat::<T>::new(T::zero(), t.e[0], t.e[1], t.e[2]));
        }
        let t = cross(u, v);
        return normalize(Quat::<T>::new(real_part, t.e[0], t.e[1], t.e[2]));
    }
    /// Builds a rotation quaternion from Euler angles `(pitch, yaw, roll)` in radians.
    pub fn from_euler(angles: Vec<T, 3>) Quat<T> {
        let half = T::from_f64(0.5);
        let hx = angles.e[0] * half;
        let hy = angles.e[1] * half;
        let hz = angles.e[2] * half;
        let cx = hx.cos();
        let cy = hy.cos();
        let cz = hz.cos();
        let sx = hx.sin();
        let sy = hy.sin();
        let sz = hz.sin();
        return Quat::<T>::new(
            cx * cy * cz + sx * sy * sz,
            sx * cy * cz - cx * sy * sz,
            cx * sy * cz + sx * cy * sz,
            cx * cy * sz - sx * sy * cz,
        );
    }
    /// Extracts a unit quaternion from a 3x3 or 4x4 rotation matrix via [`quat_cast`].
    pub fn from_mat<const N: usize>(m: Mat<T, N, N>) Quat<T> {
        return quat_cast(m);
    }
}

extend<T: Float> Quat<T> as Len {
    pub const fn len(self: &Quat<T>) usize {
        return 4;
    }
}

extend<T: Float> Quat<T> as Index<T, []T> {
    pub fn index(self: &Quat<T>, i: usize) &T {
        return switch i {
            0 => &self.x,
            1 => &self.y,
            2 => &self.z,
            3 => &self.w,
            _ => panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds"),
        };
    }
    pub fn index_range(self: &Quat<T>, r: Range<usize>) []T {
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        if r.start > hi || hi > 4 {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe Slice::<T> { ptr: (&self.x) as *const T + r.start, len: hi - r.start };
    }
}

extend<T: Float> Quat<T> as IndexMut<T, []mut T> {
    pub fn index_mut(self: &mut Quat<T>, i: usize) &mut T {
        return switch i {
            0 => &mut self.x,
            1 => &mut self.y,
            2 => &mut self.z,
            3 => &mut self.w,
            _ => panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds"),
        };
    }
    pub fn index_range_mut(self: &mut Quat<T>, r: Range<usize>) []mut T {
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        if r.start > hi || hi > 4 {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe SliceMut::<T> { ptr: (&mut self.x) as *mut T + r.start, len: hi - r.start };
    }
}

extend<T: Float> Quat<T> as Eq {
    spec fn equiv(self: &Quat<T>, other: &Quat<T>) bool {
        return T::equiv(&self.x, &other.x) && T::equiv(&self.y, &other.y) && T::equiv(&self.z, &other.z) && T::equiv(
            &self.w,
            &other.w,
        );
    }

    pub fn eq(self: &Quat<T>, other: &Quat<T>) bool {
        return self.x == other.x && self.y == other.y && self.z == other.z && self.w == other.w;
    }

    lemma equiv_refl(a: &Quat<T>) {
        T::equiv_refl(&a.x);
        T::equiv_refl(&a.y);
        T::equiv_refl(&a.z);
        T::equiv_refl(&a.w);
    }

    lemma equiv_sym(a: &Quat<T>, b: &Quat<T>) {
        T::equiv_sym(&a.x, &b.x);
        T::equiv_sym(&a.y, &b.y);
        T::equiv_sym(&a.z, &b.z);
        T::equiv_sym(&a.w, &b.w);
    }

    lemma equiv_trans(a: &Quat<T>, b: &Quat<T>, c: &Quat<T>) {
        T::equiv_trans(&a.x, &b.x, &c.x);
        T::equiv_trans(&a.y, &b.y, &c.y);
        T::equiv_trans(&a.z, &b.z, &c.z);
        T::equiv_trans(&a.w, &b.w, &c.w);
    }
}

extend<T: Float> Quat<T> as Neg {
    type Output = Quat<T>;
    @always_inline
    pub fn neg(self: &Quat<T>) Quat<T> {
        return Quat::<T>::new(-self.w, -self.x, -self.y, -self.z);
    }
}

extend<T: Float> Quat<T> as Add {
    type Output = Quat<T>;
    @always_inline
    pub fn add(self: &Quat<T>, p: &Quat<T>) Quat<T> {
        return Quat::<T>::new(self.w + p.w, self.x + p.x, self.y + p.y, self.z + p.z);
    }
}

extend<T: Float> Quat<T> as Sub {
    type Output = Quat<T>;
    @always_inline
    pub fn sub(self: &Quat<T>, p: &Quat<T>) Quat<T> {
        return Quat::<T>::new(self.w - p.w, self.x - p.x, self.y - p.y, self.z - p.z);
    }
}

extend<T: Float> Quat<T> as Mul {
    type Output = Quat<T>;
    @always_inline
    pub fn mul(self: &Quat<T>, q: &Quat<T>) Quat<T> {
        let p = *self;
        return Quat::<T>::new(
            p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
            p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
            p.w * q.y + p.y * q.w + p.z * q.x - p.x * q.z,
            p.w * q.z + p.z * q.w + p.x * q.y - p.y * q.x,
        );
    }
}

extend<T: Float> Quat<T> as Mul<T> {
    type Output = Quat<T>;
    @always_inline
    pub fn mul(self: &Quat<T>, s: &T) Quat<T> {
        return Quat::<T>::new(self.w * *s, self.x * *s, self.y * *s, self.z * *s);
    }
}

extend<T: Float> T as Mul<Quat<T>> {
    type Output = Quat<T>;
    @always_inline
    pub fn mul(self: &T, q: &Quat<T>) Quat<T> {
        return *q * *self;
    }
}

extend<T: Float> Quat<T> as Div<T> {
    type Output = Quat<T>;
    @always_inline
    pub fn div(self: &Quat<T>, s: &T) Quat<T> {
        return Quat::<T>::new(self.w / *s, self.x / *s, self.y / *s, self.z / *s);
    }
}

extend<T: Float> Quat<T> as Mul<Vec<T, 3>> {
    type Output = Vec<T, 3>;
    @always_inline
    pub fn mul(self: &Quat<T>, v: &Vec<T, 3>) Vec<T, 3> {
        let qx = self.x;
        let qy = self.y;
        let qz = self.z;
        let qw = self.w;
        let vx = v.e[0];
        let vy = v.e[1];
        let vz = v.e[2];
        let uvx = qy * vz - vy * qz;
        let uvy = qz * vx - vz * qx;
        let uvz = qx * vy - vx * qy;
        let uuvx = qy * uvz - uvy * qz;
        let uuvy = qz * uvx - uvz * qx;
        let uuvz = qx * uvy - uvx * qy;
        let two = T::from_f64(2.0);
        return Vec::<T, 3> {
            e: [vx + (uvx * qw + uuvx) * two, vy + (uvy * qw + uuvy) * two, vz + (uvz * qw + uuvz) * two],
        };
    }
}

extend<T: Float> Vec<T, 3> as Mul<Quat<T>> {
    type Output = Vec<T, 3>;
    @always_inline
    pub fn mul(self: &Vec<T, 3>, q: &Quat<T>) Vec<T, 3> {
        return q.inverse() * *self;
    }
}

extend<T: Float> Quat<T> as Mul<Vec<T, 4>> {
    type Output = Vec<T, 4>;
    @always_inline
    pub fn mul(self: &Quat<T>, v: &Vec<T, 4>) Vec<T, 4> {
        let r = *self * Vec::<T, 3> { e: [v.e[0], v.e[1], v.e[2]] };
        return Vec::<T, 4> { e: [r.e[0], r.e[1], r.e[2], v.e[3]] };
    }
}

extend<T: Float> Vec<T, 4> as Mul<Quat<T>> {
    type Output = Vec<T, 4>;
    @always_inline
    pub fn mul(self: &Vec<T, 4>, q: &Quat<T>) Vec<T, 4> {
        return q.inverse() * *self;
    }
}

extend<T: Float> Quat<T> as Invertible {
    @always_inline
    pub fn inverse(self: Quat<T>) Quat<T> {
        return conjugate(self) / dot(self, self);
    }
}

extend<T: Float> Quat<T> as ValuePtr<T> {
    pub fn value_ptr(self: &Quat<T>) *const T {
        return &self.x;
    }
    pub fn value_ptr_mut(self: &mut Quat<T>) *mut T {
        return &mut self.x;
    }
}

/// Reads `(x, y, z, w)` in storage order from four contiguous `T` values at `ptr`.
///
/// Safety: `ptr` must be valid for reading 4 contiguous `T` values.
pub unsafe const fn make_quat<T: Float>(ptr: *const T) Quat<T> {
    return Quat::<T> { x: ptr[0], y: ptr[1], z: ptr[2], w: ptr[3] };
}

fn mix_of<T: Float>(x: T, y: T, a: T) T {
    return x * (T::one() - a) + y * a;
}

/// Returns the quaternion conjugate `(w, -x, -y, -z)`.
@always_inline
pub const fn conjugate<T: Float>(q: Quat<T>) Quat<T> {
    return Quat::<T>::new(q.w, -q.x, -q.y, -q.z);
}

/// Linearly blends `x` and `y` by `a` (unnormalized for [`Quat`]; shortest-arc blend for `DualQuat`).
///
/// Panics: if `a` is outside `[0, 1]` or NaN.
pub fn lerp<T: Float, G: Lerp<T>>(x: G, y: G, a: T) G {
    return x.lerp(y, a);
}

/// Spherically interpolates `x` and `y` by `a` along the shorter arc (falling back to linear blend near `cos == 1`).
pub fn slerp<T: Float, G: Slerp<T>>(x: G, y: G, a: T) G {
    return x.slerp(y, a);
}

/// Spherically interpolates `x` to `y` by `a` with `k` extra half-turns (`k` full rotation spins; negative reverses).
pub fn slerp_spin<T: Float, S: Int>(x: Quat<T>, y: Quat<T>, a: T, k: S) Quat<T> {
    let mut z = y;
    let mut cos_theta = dot(x, y);
    if cos_theta.less(T::zero()) {
        z = -y;
        cos_theta = -cos_theta;
    }
    if cos_theta.greater(T::one() - epsilon::<T>()) {
        return Quat::<T>::new(mix_of(x.w, z.w, a), mix_of(x.x, z.x, a), mix_of(x.y, z.y, a), mix_of(x.z, z.z, a));
    }
    let angle = cos_theta.acos();
    let phi = angle + k.cast::<T>() * pi::<T>();
    return ((angle - a * phi).sin() * x + (a * phi).sin() * z) / angle.sin();
}

/// Returns the rotation angle of unit quaternion `x` in radians, in `[0, 2 * pi]`.
pub fn angle<T: Float>(x: Quat<T>) T {
    if x.w.abs().greater(cos_one_over_two::<T>()) {
        let a = (x.x * x.x + x.y * x.y + x.z * x.z).sqrt().asin() * T::from_i64(2);
        if x.w.less(T::zero()) {
            return pi::<T>() * T::from_i64(2) - a;
        }
        return a;
    }
    return x.w.acos() * T::from_i64(2);
}

/// Returns the rotation axis of unit quaternion `x`, defaulting to `(0, 0, 1)` when `1 - w^2 <= 0`.
pub fn axis<T: Float>(x: Quat<T>) Vec<T, 3> {
    let tmp1 = T::one() - x.w * x.w;
    if tmp1.less_equal(T::zero()) {
        return Vec::<T, 3>::new(T::zero(), T::zero(), T::one());
    }
    let tmp2 = T::one() / tmp1.sqrt();
    return Vec::<T, 3>::new(x.x * tmp2, x.y * tmp2, x.z * tmp2);
}

/// Constructs the rotation quaternion of `angle` radians around unit axis `v`.
@always_inline
pub fn angle_axis<T: Float>(angle: T, v: Vec<T, 3>) Quat<T> {
    let half = angle * T::from_f64(0.5);
    let s = half.sin();
    return Quat::<T>::new(half.cos(), v.e[0] * s, v.e[1] * s, v.e[2] * s);
}

/// Extracts Euler angles `(pitch, yaw, roll)` in radians from quaternion `x`.
pub fn euler_angles<T: Float>(x: Quat<T>) Vec<T, 3> {
    return Vec::<T, 3>::new(pitch(x), yaw(x), roll(x));
}

/// Extracts the rotation angle around the z axis in radians (returns `0` near the singularity).
pub fn roll<T: Float>(q: Quat<T>) T {
    let y = T::from_i64(2) * (q.x * q.y + q.w * q.z);
    let x = q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z;
    if all(equal_eps(Vec::<T, 2>::new(x, y), Vec::<T, 2>::splat(T::zero()), epsilon::<T>())) {
        return T::zero();
    }
    return y.atan2(x);
}

/// Extracts the rotation angle around the x axis in radians (`2 * atan2(x, w)` near the singularity).
pub fn pitch<T: Float>(q: Quat<T>) T {
    let y = T::from_i64(2) * (q.y * q.z + q.w * q.x);
    let x = q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z;
    if all(equal_eps(Vec::<T, 2>::new(x, y), Vec::<T, 2>::splat(T::zero()), epsilon::<T>())) {
        return T::from_i64(2) * q.x.atan2(q.w);
    }
    return y.atan2(x);
}

/// Extracts the rotation angle around the y axis in radians (`asin(clamp(-2 * (x*z - w*y), -1, 1))`).
pub fn yaw<T: Float>(q: Quat<T>) T {
    return clamp(T::from_i64(-2) * (q.x * q.z - q.w * q.y), T::from_i64(-1), T::one()).asin();
}

/// Converts unit quaternion `q` into a 3x3 rotation matrix.
@always_inline
pub fn mat3_cast<T: Float>(q: Quat<T>) Mat<T, 3, 3> {
    let qxx = q.x * q.x;
    let qyy = q.y * q.y;
    let qzz = q.z * q.z;
    let qxz = q.x * q.z;
    let qxy = q.x * q.y;
    let qyz = q.y * q.z;
    let qwx = q.w * q.x;
    let qwy = q.w * q.y;
    let qwz = q.w * q.z;
    let two = T::from_i64(2);
    return Mat::<T, 3, 3>::new(
        T::one() - two * (qyy + qzz),
        two * (qxy + qwz),
        two * (qxz - qwy),
        two * (qxy - qwz),
        T::one() - two * (qxx + qzz),
        two * (qyz + qwx),
        two * (qxz + qwy),
        two * (qyz - qwx),
        T::one() - two * (qxx + qyy),
    );
}

/// Converts unit quaternion `q` into a 4x4 homogeneous rotation matrix.
@always_inline
pub fn mat4_cast<T: Float>(q: Quat<T>) Mat<T, 4, 4> {
    return Mat::<T, 4, 4>::from_mat(mat3_cast(q));
}

/// Extracts the unit quaternion of the rotation in the upper-left 3x3 block of `m`.
///
/// Note: `N` must be `3` or `4` (enforced by `static_assert`).
pub fn quat_cast<T: Float, const N: usize>(m: Mat<T, N, N>) Quat<T> {
    static_assert(N == 3 || N == 4, "quat_cast of a 3x3 or 4x4 matrix");
    let m00 = m.c[0].e[0];
    let m01 = m.c[0].e[1];
    let m02 = m.c[0].e[2];
    let m10 = m.c[1].e[0];
    let m11 = m.c[1].e[1];
    let m12 = m.c[1].e[2];
    let m20 = m.c[2].e[0];
    let m21 = m.c[2].e[1];
    let m22 = m.c[2].e[2];
    let four_x_squared_minus1 = m00 - m11 - m22;
    let four_y_squared_minus1 = m11 - m00 - m22;
    let four_z_squared_minus1 = m22 - m00 - m11;
    let four_w_squared_minus1 = m00 + m11 + m22;
    let mut biggest_index = 0;
    let mut four_biggest_squared_minus1 = four_w_squared_minus1;
    if four_x_squared_minus1.greater(four_biggest_squared_minus1) {
        four_biggest_squared_minus1 = four_x_squared_minus1;
        biggest_index = 1;
    }
    if four_y_squared_minus1.greater(four_biggest_squared_minus1) {
        four_biggest_squared_minus1 = four_y_squared_minus1;
        biggest_index = 2;
    }
    if four_z_squared_minus1.greater(four_biggest_squared_minus1) {
        four_biggest_squared_minus1 = four_z_squared_minus1;
        biggest_index = 3;
    }
    let biggest_val = (four_biggest_squared_minus1 + T::one()).sqrt() * T::from_f64(0.5);
    let mult = T::from_f64(0.25) / biggest_val;
    return switch biggest_index {
        0 => Quat::<T>::new(biggest_val, (m12 - m21) * mult, (m20 - m02) * mult, (m01 - m10) * mult),
        1 => Quat::<T>::new((m12 - m21) * mult, biggest_val, (m01 + m10) * mult, (m20 + m02) * mult),
        2 => Quat::<T>::new((m20 - m02) * mult, (m01 + m10) * mult, biggest_val, (m12 + m21) * mult),
        _ => Quat::<T>::new((m01 - m10) * mult, (m20 + m02) * mult, (m12 + m21) * mult, biggest_val),
    };
}

/// Builds a right-handed look-at orientation quaternion (alias for [`quat_look_at_rh`]).
pub fn quat_look_at<T: Float>(direction: Vec<T, 3>, up: Vec<T, 3>) Quat<T> {
    return quat_look_at_rh(direction, up);
}

/// Builds a right-handed rotation quaternion looking along `direction` (`-z` forward) with `up` above.
pub fn quat_look_at_rh<T: Float>(direction: Vec<T, 3>, up: Vec<T, 3>) Quat<T> {
    return look_at_basis(-direction, up);
}

/// Builds a left-handed rotation quaternion looking along `direction` (`+z` forward) with `up` above.
pub fn quat_look_at_lh<T: Float>(direction: Vec<T, 3>, up: Vec<T, 3>) Quat<T> {
    return look_at_basis(direction, up);
}

fn look_at_basis<T: Float>(c2: Vec<T, 3>, up: Vec<T, 3>) Quat<T> {
    let right = cross(up, c2);
    let c0 = right * inversesqrt(max(T::from_f64(0.00001), dot(right, right)));
    let c1 = cross(c2, c0);
    return quat_cast(Mat::<T, 3, 3>::cols(c0, c1, c2));
}

/// Returns the identity quaternion `1 + 0i + 0j + 0k` (alias for [`Quat::identity`]).
pub fn quat_identity<T: Float>() Quat<T> {
    return Quat::<T>::new(T::one(), T::zero(), T::zero(), T::zero());
}

/// Rotates `v` by quaternion `q` (`q * v`).
pub const fn cross_quat_vec<T: Float>(q: Quat<T>, v: Vec<T, 3>) Vec<T, 3> {
    return q * v;
}

/// Rotates `v` by the inverse of quaternion `q` (`inverse(q) * v`).
pub fn cross_vec_quat<T: Float>(v: Vec<T, 3>, q: Quat<T>) Vec<T, 3> {
    return q.inverse() * v;
}

/// Evaluates spherical quadrangle interpolation between `q1` and `q2` with tangents `s1`, `s2` at `h`.
pub fn squad<T: Float>(q1: Quat<T>, q2: Quat<T>, s1: Quat<T>, s2: Quat<T>, h: T) Quat<T> {
    return q1.mix(q2, h).mix(s1.mix(s2, h), T::from_i64(2) * (T::one() - h) * h);
}

/// Computes the [`squad`] intermediate control point at `curr` between `prev` and `next`.
///
/// Note: returns zero if the two logarithms cancel to a vector part below `epsilon`.
pub fn intermediate<T: Float>(prev: Quat<T>, curr: Quat<T>, next: Quat<T>) Quat<T> {
    let inv_quat = curr.inverse();
    return (((next * inv_quat).log() + (prev * inv_quat).log()) / T::from_i64(-4)).exp() * curr;
}

/// Rotates a `Vec<T, 3>` or the `xyz` part of a `Vec<T, 4>` (keeping `w`) by quaternion `q`.
pub fn quat_rotate<T: Float, V: QuatRotate<T>>(q: Quat<T>, v: V) V {
    return v.quat_rotate(q);
}

/// Reconstructs the negative real component `-sqrt(1 - x^2 - y^2 - z^2)` (or `0` if negative) for a unit quaternion.
pub fn extract_real_component<T: Float>(q: Quat<T>) T {
    let w = T::one() - q.x * q.x - q.y * q.y - q.z * q.z;
    if w.less(T::zero()) {
        return T::zero();
    }
    return -w.sqrt();
}

extend<T: Float> Quat<T> as Length2<T> {
    @always_inline
    pub fn length2(self: Quat<T>) T {
        return self.x * self.x + self.y * self.y + self.z * self.z + self.w * self.w;
    }
    @always_inline
    pub fn distance2(self: Quat<T>, p1: Quat<T>) T {
        return (p1 - self).length2();
    }
}

/// Converts unit quaternion `q` into a 3x3 rotation matrix (alias for [`mat3_cast`]).
pub fn to_mat3<T: Float>(q: Quat<T>) Mat<T, 3, 3> {
    return mat3_cast(q);
}

/// Converts unit quaternion `q` into a 4x4 rotation matrix (alias for [`mat4_cast`]).
pub fn to_mat4<T: Float>(q: Quat<T>) Mat<T, 4, 4> {
    return mat4_cast(q);
}

/// Extracts a unit quaternion from a 3x3 or 4x4 rotation matrix (alias for [`quat_cast`]).
pub fn to_quat<T: Float, const N: usize>(m: Mat<T, N, N>) Quat<T> {
    return quat_cast(m);
}

/// Spherically interpolates `x` to `y` along the shorter arc, clamping `a <= 0` to `x` and `a >= 1` to `y`.
pub fn short_mix<T: Float>(x: Quat<T>, y: Quat<T>, a: T) Quat<T> {
    if a.less_equal(T::zero()) {
        return x;
    }
    if a.greater_equal(T::one()) {
        return y;
    }
    let mut f_cos = dot(x, y);
    let mut y2 = y;
    if f_cos.less(T::zero()) {
        y2 = -y;
        f_cos = -f_cos;
    }
    let k0: T;
    let k1: T;
    if f_cos.greater(T::one() - epsilon::<T>()) {
        k0 = T::one() - a;
        k1 = T::zero() + a;
    } else {
        let f_sin = (T::one() - f_cos * f_cos).sqrt();
        let f_angle = f_sin.atan2(f_cos);
        let f_one_over_sin = T::one() / f_sin;
        k0 = ((T::one() - a) * f_angle).sin() * f_one_over_sin;
        k1 = ((T::zero() + a) * f_angle).sin() * f_one_over_sin;
    }
    return Quat::<T>::new(k0 * x.w + k1 * y2.w, k0 * x.x + k1 * y2.x, k0 * x.y + k1 * y2.y, k0 * x.z + k1 * y2.z);
}

/// Computes normalized linear interpolation `normalize(x * (1 - a) + y * a)`.
@always_inline
pub fn fast_mix<T: Float>(x: Quat<T>, y: Quat<T>, a: T) Quat<T> {
    return normalize(x * (T::one() - a) + y * a);
}

/// Builds the shortest-arc rotation turning unit vector `orig` onto unit vector `dest`.
///
/// Note: returns identity when `dot(orig, dest) >= 1 - epsilon` and a 180-degree rotation around an
/// orthogonal axis when `orig` and `dest` are opposite.
pub fn rotation<T: Float>(orig: Vec<T, 3>, dest: Vec<T, 3>) Quat<T> {
    let cos_theta = dot(orig, dest);
    if cos_theta.greater_equal(T::one() - epsilon::<T>()) {
        return quat_identity::<T>();
    }
    if cos_theta.less(T::from_i64(-1) + epsilon::<T>()) {
        let mut rotation_axis = cross(Vec::<T, 3>::new(T::zero(), T::zero(), T::one()), orig);
        if dot(rotation_axis, rotation_axis).less(epsilon::<T>()) {
            rotation_axis = cross(Vec::<T, 3>::new(T::one(), T::zero(), T::zero()), orig);
        }
        return angle_axis(pi::<T>(), normalize(rotation_axis));
    }
    let rotation_axis = cross(orig, dest);
    let s = ((T::one() + cos_theta) * T::from_i64(2)).sqrt();
    let invs = T::one() / s;
    return Quat::<T>::new(
        s * T::from_f32(0.5),
        rotation_axis.e[0] * invs,
        rotation_axis.e[1] * invs,
        rotation_axis.e[2] * invs,
    );
}

extend<T: Float> Quat<T> as Dot<T> {
    @always_inline
    pub fn dot(self: Quat<T>, y: Quat<T>) T {
        return self.w * y.w + self.x * y.x + (self.y * y.y + self.z * y.z);
    }
}

extend<T: Float> Quat<T> as Normalize {
    @always_inline
    pub fn normalize(self: Quat<T>) Quat<T> {
        let len = dot(self, self).sqrt();
        if sizeof(T) == 4 {
            let zero_len = len.less_equal(T::zero());
            let inv = T::one() / if zero_len {
                T::one()
            } else {
                len
            };
            let z = T::zero();
            return Quat::<T>::new(
                if zero_len {
                    T::one()
                } else {
                    self.w * inv
                },
                if zero_len {
                    z
                } else {
                    self.x * inv
                },
                if zero_len {
                    z
                } else {
                    self.y * inv
                },
                if zero_len {
                    z
                } else {
                    self.z * inv
                },
            );
        }
        if len.less_equal(T::zero()) {
            return Quat::<T>::identity();
        }
        let one_over_len = T::one() / len;
        return Quat::<T>::new(
            self.w * one_over_len,
            self.x * one_over_len,
            self.y * one_over_len,
            self.z * one_over_len,
        );
    }
}

extend<T: Float> Quat<T> as Cross {
    @always_inline
    pub fn cross(self: Quat<T>, y: Quat<T>) Quat<T> {
        return self * y;
    }
}

extend<T: Float> Quat<T> as Mix<T> {
    pub fn mix(self: Quat<T>, y: Quat<T>, a: T) Quat<T> {
        let x = self;
        let cos_theta = dot(x, y);
        if cos_theta.greater(T::one() - epsilon::<T>()) {
            return Quat::<T>::new(mix_of(x.w, y.w, a), mix_of(x.x, y.x, a), mix_of(x.y, y.y, a), mix_of(x.z, y.z, a));
        }
        let angle = cos_theta.acos();
        return (((T::one() - a) * angle).sin() * x + (a * angle).sin() * y) / angle.sin();
    }
}

extend<T: Float> Quat<T> as Classify {
    type Bools = Vec<bool, 4>;
    pub const fn isnan(self: Quat<T>) Vec<bool, 4>
        ensures |r| r.e[0] == self.x.is_nan() && r.e[1] == self.y.is_nan() && r.e[2] == self.z.is_nan() && r.e[3] == self.w.is_nan()
    {
        return Vec::<bool, 4>::new(self.x.is_nan(), self.y.is_nan(), self.z.is_nan(), self.w.is_nan());
    }
    pub const fn isinf(self: Quat<T>) Vec<bool, 4>
        ensures |r| r.e[0] == self.x.is_inf() && r.e[1] == self.y.is_inf() && r.e[2] == self.z.is_inf() && r.e[3] == self.w.is_inf()
    {
        return Vec::<bool, 4>::new(self.x.is_inf(), self.y.is_inf(), self.z.is_inf(), self.w.is_inf());
    }
}

extend<T: Float> Quat<T> as Exponential {
    pub fn exp(self: Quat<T>) Quat<T> {
        let u = Vec::<T, 3>::new(self.x, self.y, self.z);
        let angle = length(u);
        if angle.less(epsilon::<T>()) {
            return Quat::<T>::new(T::zero(), T::zero(), T::zero(), T::zero());
        }
        let v = u / angle;
        return Quat::<T>::from_scalar_vec(angle.cos(), angle.sin() * v);
    }
    pub fn log(self: Quat<T>) Quat<T> {
        let u = Vec::<T, 3>::new(self.x, self.y, self.z);
        let vec3_len = length(u);
        if vec3_len.less(epsilon::<T>()) {
            if self.w.greater(T::zero()) {
                return Quat::<T>::new(self.w.ln(), T::zero(), T::zero(), T::zero());
            }
            if self.w.less(T::zero()) {
                return Quat::<T>::new((-self.w).ln(), pi::<T>(), T::zero(), T::zero());
            }
            return Quat::<T>::new(T::infinity(), T::infinity(), T::infinity(), T::infinity());
        }
        let t = vec3_len.atan2(self.w) / vec3_len;
        let quat_len2 = vec3_len * vec3_len + self.w * self.w;
        return Quat::<T>::new(T::from_f64(0.5) * quat_len2.ln(), t * self.x, t * self.y, t * self.z);
    }
    pub fn sqrt(self: Quat<T>) Quat<T> {
        return pow(self, T::from_f64(0.5));
    }
}

extend<T: Float> Quat<T> as Pow<T> {
    pub fn pow(self: Quat<T>, y: T) Quat<T> {
        let x = self;
        if y.greater(-epsilon::<T>()) && y.less(epsilon::<T>()) {
            return Quat::<T>::identity();
        }
        let magnitude = (x.x * x.x + x.y * x.y + x.z * x.z + x.w * x.w).sqrt();
        let mut angle = (x.w / magnitude).acos();
        if (x.w / magnitude).abs().greater(cos_one_over_two::<T>()) {
            let vector_magnitude = x.x * x.x + x.y * x.y + x.z * x.z;
            if vector_magnitude.less(T::min_positive()) {
                return Quat::<T>::new(x.w.pow(y), T::zero(), T::zero(), T::zero());
            }
            angle = (vector_magnitude.sqrt() / magnitude).asin();
        }
        let new_angle = angle * y;
        let div = new_angle.sin() / angle.sin();
        let mag = magnitude.pow(y - T::one());
        return Quat::<T>::new(new_angle.cos() * magnitude * mag, x.x * div * mag, x.y * div * mag, x.z * div * mag);
    }
}

extend<T: Float> Quat<T> as Relational {
    type Bools = Vec<bool, 4>;
    pub const fn equal(self: Quat<T>, y: Quat<T>) Vec<bool, 4>
        ensures |r| r.e[0] == self.x.equal(y.x) && r.e[1] == self.y.equal(y.y) && r.e[2] == self.z.equal(y.z) && r.e[3] == self.w.equal(
            y.w,
        )
    {
        return Vec::<bool, 4>::new(self.x.equal(y.x), self.y.equal(y.y), self.z.equal(y.z), self.w.equal(y.w));
    }
    pub const fn not_equal(self: Quat<T>, y: Quat<T>) Vec<bool, 4>
        ensures |r| r.e[0] == self.x.not_equal(y.x) && r.e[1] == self.y.not_equal(y.y) && r.e[2] == self.z.not_equal(
            y.z,
        ) && r.e[3] == self.w.not_equal(y.w)
    {
        return Vec::<bool, 4>::new(
            self.x.not_equal(y.x),
            self.y.not_equal(y.y),
            self.z.not_equal(y.z),
            self.w.not_equal(y.w),
        );
    }
}

extend<T: Float> Quat<T> as Ordered {
    type Bools = Vec<bool, 4>;
    pub const fn less_than(self: Quat<T>, y: Quat<T>) Vec<bool, 4>
        ensures |r| r.e[0] == self.x.less(y.x) && r.e[1] == self.y.less(y.y) && r.e[2] == self.z.less(y.z) && r.e[3] == self.w.less(
            y.w,
        )
    {
        return Vec::<bool, 4>::new(self.x.less(y.x), self.y.less(y.y), self.z.less(y.z), self.w.less(y.w));
    }
    pub const fn less_than_equal(self: Quat<T>, y: Quat<T>) Vec<bool, 4>
        ensures |r| r.e[0] == self.x.less_equal(y.x) && r.e[1] == self.y.less_equal(y.y) && r.e[2] == self.z.less_equal(
            y.z,
        ) && r.e[3] == self.w.less_equal(y.w)
    {
        return Vec::<bool, 4>::new(
            self.x.less_equal(y.x),
            self.y.less_equal(y.y),
            self.z.less_equal(y.z),
            self.w.less_equal(y.w),
        );
    }
    pub const fn greater_than(self: Quat<T>, y: Quat<T>) Vec<bool, 4>
        ensures |r| r.e[0] == self.x.greater(y.x) && r.e[1] == self.y.greater(y.y) && r.e[2] == self.z.greater(y.z) && r.e[3] == self.w.greater(
            y.w,
        )
    {
        return Vec::<bool, 4>::new(self.x.greater(y.x), self.y.greater(y.y), self.z.greater(y.z), self.w.greater(y.w));
    }
    pub const fn greater_than_equal(self: Quat<T>, y: Quat<T>) Vec<bool, 4>
        ensures |r| r.e[0] == self.x.greater_equal(y.x) && r.e[1] == self.y.greater_equal(y.y) && r.e[2] == self.z.greater_equal(
            y.z,
        ) && r.e[3] == self.w.greater_equal(y.w)
    {
        return Vec::<bool, 4>::new(
            self.x.greater_equal(y.x),
            self.y.greater_equal(y.y),
            self.z.greater_equal(y.z),
            self.w.greater_equal(y.w),
        );
    }
}

extend<T: Float> Quat<T> as EqualEps<T> {
    type Bools = Vec<bool, 4>;
    pub fn equal_eps(self: Quat<T>, y: Quat<T>, eps: T) Vec<bool, 4> {
        return less_than(abs(quat_diff(self, y)), Vec::<T, 4>::splat(eps));
    }
    pub fn not_equal_eps(self: Quat<T>, y: Quat<T>, eps: T) Vec<bool, 4> {
        return greater_than_equal(abs(quat_diff(self, y)), Vec::<T, 4>::splat(eps));
    }
}

extend<T: Float> Quat<T> as EpsilonEqual<T> {
    type Bools = Vec<bool, 4>;
    pub fn epsilon_equal(self: Quat<T>, y: Quat<T>, eps: T) Vec<bool, 4> {
        return less_than(abs(quat_diff(self, y)), Vec::<T, 4>::splat(eps));
    }
    pub fn epsilon_not_equal(self: Quat<T>, y: Quat<T>, eps: T) Vec<bool, 4> {
        return greater_than_equal(abs(quat_diff(self, y)), Vec::<T, 4>::splat(eps));
    }
}

const fn quat_diff<T: Float>(x: Quat<T>, y: Quat<T>) Vec<T, 4> {
    return Vec::<T, 4>::new(x.x - y.x, x.y - y.y, x.z - y.z, x.w - y.w);
}

extend<T: Float> Quat<T> as Rotate<T> {
    pub fn rotate(self: Quat<T>, angle: T, v: Vec<T, 3>) Quat<T> {
        let mut tmp = v;
        let len = length(tmp);
        if (len - T::one()).abs().greater(T::from_f64(0.001)) {
            let one_over_len = T::one() / len;
            tmp.e[0] = tmp.e[0] * one_over_len;
            tmp.e[1] = tmp.e[1] * one_over_len;
            tmp.e[2] = tmp.e[2] * one_over_len;
        }
        let sin = (angle * T::from_f64(0.5)).sin();
        return self * Quat::<T>::new((angle * T::from_f64(0.5)).cos(), tmp.e[0] * sin, tmp.e[1] * sin, tmp.e[2] * sin);
    }
}

extend<T: Float> Quat<T> as Slerp<T> {
    pub fn slerp(self: Quat<T>, y: Quat<T>, a: T) Quat<T> {
        let x = self;
        let mut z = y;
        let mut cos_theta = dot(x, y);
        if cos_theta.less(T::zero()) {
            z = -y;
            cos_theta = -cos_theta;
        }
        if cos_theta.greater(T::one() - epsilon::<T>()) {
            return Quat::<T>::new(mix_of(x.w, z.w, a), mix_of(x.x, z.x, a), mix_of(x.y, z.y, a), mix_of(x.z, z.z, a));
        }
        let angle = cos_theta.acos();
        return (((T::one() - a) * angle).sin() * x + (a * angle).sin() * z) / angle.sin();
    }
}

extend<T: Float> Quat<T> as Lerp<T> {
    @always_inline
    pub fn lerp(self: Quat<T>, y: Quat<T>, a: T) Quat<T> {
        assert(a.greater_equal(T::zero()) && a.less_equal(T::one()), "lerp: the interpolant is outside [0, 1]");
        return self * (T::one() - a) + y * a;
    }
}

extend<T: Float> Vec<T, 3> as QuatRotate<T> {
    @always_inline
    pub fn quat_rotate(self: Vec<T, 3>, q: Quat<T>) Vec<T, 3> {
        return q * self;
    }
}

extend<T: Float> Vec<T, 4> as QuatRotate<T> {
    @always_inline
    pub fn quat_rotate(self: Vec<T, 4>, q: Quat<T>) Vec<T, 4> {
        return q * self;
    }
}
