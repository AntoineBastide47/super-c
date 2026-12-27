// Dual quaternions (`DualQuat<T>`) representing rigid 3D transforms as rotation plus translation.
// `dq * v` transforms point `v` and `v * dq` applies the inverse transform.
// `normalize`, `inverse`, and `lerp` implement their dispatch interfaces; `dualquat_cast` accepts
// 2x4 or 3x4 matrices. No unary `+` operator is provided.
import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
import std::math::geometric as *;
import std::math::quat as *;

/// Rigid 3D transform `real + dual * e` (`e^2 = 0`) pairing a rotation and translation quaternion.
pub struct DualQuat<T: Float> {
    /// Rotation (real) quaternion part.
    pub real: Quat<T>,
    /// Translation-encoded dual quaternion part (`0.5 * t * real`).
    pub dual: Quat<T>,
}

/// Single-precision dual quaternion (`DualQuat<f32>`).
pub type dualquat = DualQuat<f32>;
/// Single-precision dual quaternion (`DualQuat<f32>`).
pub type fdualquat = DualQuat<f32>;
/// Double-precision dual quaternion (`DualQuat<f64>`).
pub type ddualquat = DualQuat<f64>;

/// Returns the identity rigid transform (real `1 + 0i + 0j + 0k`, dual `0`).
pub fn dual_quat_identity<T: Float>() DualQuat<T> {
    return DualQuat::<T>::identity();
}

/// Packs `x` into a 2x4 matrix with real `(x, y, z, w)` in column 0 and dual in column 1.
pub fn mat2x4_cast<T: Float>(x: DualQuat<T>) Mat<T, 2, 4> {
    let (r, d) = (x.real, x.dual);
    return Mat::<T, 2, 4>::new(r.x, r.y, r.z, r.w, d.x, d.y, d.z, d.w);
}

/// Converts `x` into a 3x4 rigid transform matrix with rotation rows and translation in the fourth column.
pub fn mat3x4_cast<T: Float>(x: DualQuat<T>) Mat<T, 3, 4> {
    let q = x.real;
    let mut r = q / length2(q);
    let rr = Quat::<T>::new(r.w * q.w, r.x * q.x, r.y * q.y, r.z * q.z);
    r = r * T::from_i64(2);
    let xy = r.x * q.y;
    let xz = r.x * q.z;
    let yz = r.y * q.z;
    let wx = r.w * q.x;
    let wy = r.w * q.y;
    let wz = r.w * q.z;
    let d = x.dual;
    let a = Vec::<T, 4>::new(
        rr.w + rr.x - rr.y - rr.z,
        xy - wz,
        xz + wy,
        -(d.w * r.x - d.x * r.w + d.y * r.z - d.z * r.y),
    );
    let b = Vec::<T, 4>::new(
        xy + wz,
        rr.w + rr.y - rr.x - rr.z,
        yz - wx,
        -(d.w * r.y - d.x * r.z - d.y * r.w + d.z * r.x),
    );
    let c = Vec::<T, 4>::new(
        xz - wy,
        yz + wx,
        rr.w + rr.z - rr.x - rr.y,
        -(d.w * r.z + d.x * r.y - d.y * r.x - d.z * r.w),
    );
    return Mat::<T, 3, 4>::cols(a, b, c);
}

/// Converts a 2x4 packed matrix or 3x4 rigid transform matrix into a [`DualQuat`].
///
/// Note: `C` must be `2` or `3` (enforced by `static_assert`).
pub fn dualquat_cast<T: Float, const C: usize>(x: Mat<T, C, 4>) DualQuat<T> {
    static_assert(C == 2 || C == 3, "dualquat_cast of a 2x4 or 3x4 matrix");
    if C == 2 {
        return DualQuat::<T>::new(
            Quat::<T>::new(x.c[0].e[3], x.c[0].e[0], x.c[0].e[1], x.c[0].e[2]),
            Quat::<T>::new(x.c[1].e[3], x.c[1].e[0], x.c[1].e[1], x.c[1].e[2]),
        );
    }
    return dualquat_of_affine(x[0], x[1], x[2]);
}

fn dualquat_of_affine<T: Float>(x0: Vec<T, 4>, x1: Vec<T, 4>, x2: Vec<T, 4>) DualQuat<T> {
    let half = T::from_f64(0.5);
    let mut real = Quat::<T>::new(T::zero(), T::zero(), T::zero(), T::zero());
    let trace = x0.e[0] + x1.e[1] + x2.e[2];
    if trace.greater(T::zero()) {
        let r = (T::one() + trace).sqrt();
        let invr = half / r;
        real.w = half * r;
        real.x = (x2.e[1] - x1.e[2]) * invr;
        real.y = (x0.e[2] - x2.e[0]) * invr;
        real.z = (x1.e[0] - x0.e[1]) * invr;
    } else if x0.e[0].greater(x1.e[1]) && x0.e[0].greater(x2.e[2]) {
        let r = (T::one() + x0.e[0] - x1.e[1] - x2.e[2]).sqrt();
        let invr = half / r;
        real.x = half * r;
        real.y = (x1.e[0] + x0.e[1]) * invr;
        real.z = (x0.e[2] + x2.e[0]) * invr;
        real.w = (x2.e[1] - x1.e[2]) * invr;
    } else if x1.e[1].greater(x2.e[2]) {
        let r = (T::one() + x1.e[1] - x0.e[0] - x2.e[2]).sqrt();
        let invr = half / r;
        real.x = (x1.e[0] + x0.e[1]) * invr;
        real.y = half * r;
        real.z = (x2.e[1] + x1.e[2]) * invr;
        real.w = (x0.e[2] - x2.e[0]) * invr;
    } else {
        let r = (T::one() + x2.e[2] - x0.e[0] - x1.e[1]).sqrt();
        let invr = half / r;
        real.x = (x0.e[2] + x2.e[0]) * invr;
        real.y = (x2.e[1] + x1.e[2]) * invr;
        real.z = half * r;
        real.w = (x1.e[0] - x0.e[1]) * invr;
    }
    let (t0, t1, t2) = (x0.e[3], x1.e[3], x2.e[3]);
    let dual = Quat::<T>::new(
        -half * (t0 * real.x + t1 * real.y + t2 * real.z),
        half * (t0 * real.w + t1 * real.z - t2 * real.y),
        half * (-t0 * real.z + t1 * real.w + t2 * real.x),
        half * (t0 * real.y - t1 * real.x + t2 * real.w),
    );
    return DualQuat::<T>::new(real, dual);
}

extend<T: Float> DualQuat<T> {
    /// Number of quaternion parts (`2`).
    pub const LEN: usize = 2;

    /// Constructs `real + dual * e`.
    pub const fn new(real: Quat<T>, dual: Quat<T>) DualQuat<T> {
        return DualQuat::<T> { real: real, dual: dual };
    }
    /// Constructs a pure rotation dual quaternion with zero dual part.
    pub fn from_real(real: Quat<T>) DualQuat<T> {
        return DualQuat::<T> { real: real, dual: Quat::<T>::new(T::zero(), T::zero(), T::zero(), T::zero()) };
    }
    /// Constructs a dual quaternion from rotation `q` followed by translation `p` (`dual = 0.5 * p * q`).
    pub fn from_orientation_translation(q: Quat<T>, p: Vec<T, 3>) DualQuat<T> {
        let (x, y, z) = (p.e[0], p.e[1], p.e[2]);
        let half = T::from_f64(0.5);
        let dual = Quat::<T>::new(
            T::from_f64(-0.5) * (x * q.x + y * q.y + z * q.z),
            half * (x * q.w + y * q.z - z * q.y),
            half * (-x * q.z + y * q.w + z * q.x),
            half * (x * q.y - y * q.x + z * q.w),
        );
        return DualQuat::<T> { real: q, dual: dual };
    }
    /// Converts a 2x4 or 3x4 matrix `m` via [`dualquat_cast`].
    pub fn from_mat<const C: usize>(m: Mat<T, C, 4>) DualQuat<T> {
        return dualquat_cast(m);
    }
    /// Returns the identity rigid transform (real `1 + 0i + 0j + 0k`, dual `0`).
    pub fn identity() DualQuat<T> {
        return DualQuat::<T> {
            real: Quat::<T>::new(T::one(), T::zero(), T::zero(), T::zero()),
            dual: Quat::<T>::new(T::zero(), T::zero(), T::zero(), T::zero()),
        };
    }
    /// Casts every component of both quaternion parts to float type `U`.
    pub fn cast<U: Float>(self: DualQuat<T>) DualQuat<U> {
        return DualQuat::<U> { real: self.real.cast::<U>(), dual: self.dual.cast::<U>() };
    }
}

extend<T: Float> DualQuat<T> as Len {
    pub const fn len(self: &DualQuat<T>) usize {
        return 2;
    }
}

extend<T: Float> DualQuat<T> as Index<Quat<T>, []Quat<T>> {
    pub fn index(self: &DualQuat<T>, i: usize) &Quat<T> {
        return switch i {
            0 => &self.real,
            1 => &self.dual,
            _ => panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds"),
        };
    }
    pub fn index_range(self: &DualQuat<T>, r: Range<usize>) []Quat<T> {
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        if r.start > hi || hi > 2 {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe Slice::<Quat<T>> { ptr: (&self.real) as *const Quat<T> + r.start, len: hi - r.start };
    }
}

extend<T: Float> DualQuat<T> as IndexMut<Quat<T>, []mut Quat<T>> {
    pub fn index_mut(self: &mut DualQuat<T>, i: usize) &mut Quat<T> {
        return switch i {
            0 => &mut self.real,
            1 => &mut self.dual,
            _ => panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds"),
        };
    }
    pub fn index_range_mut(self: &mut DualQuat<T>, r: Range<usize>) []mut Quat<T> {
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        if r.start > hi || hi > 2 {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe SliceMut::<Quat<T>> { ptr: (&mut self.real) as *mut Quat<T> + r.start, len: hi - r.start };
    }
}

extend<T: Float> DualQuat<T> as Eq {
    spec fn equiv(self: &DualQuat<T>, other: &DualQuat<T>) bool {
        return Quat::<T>::equiv(&self.real, &other.real) && Quat::<T>::equiv(&self.dual, &other.dual);
    }

    pub fn eq(self: &DualQuat<T>, other: &DualQuat<T>) bool {
        return self.real == other.real && self.dual == other.dual;
    }

    lemma equiv_refl(a: &DualQuat<T>) {
        Quat::<T>::equiv_refl(&a.real);
        Quat::<T>::equiv_refl(&a.dual);
    }

    lemma equiv_sym(a: &DualQuat<T>, b: &DualQuat<T>) {
        Quat::<T>::equiv_sym(&a.real, &b.real);
        Quat::<T>::equiv_sym(&a.dual, &b.dual);
    }

    lemma equiv_trans(a: &DualQuat<T>, b: &DualQuat<T>, c: &DualQuat<T>) {
        Quat::<T>::equiv_trans(&a.real, &b.real, &c.real);
        Quat::<T>::equiv_trans(&a.dual, &b.dual, &c.dual);
    }
}

extend<T: Float> DualQuat<T> as Neg {
    type Output = DualQuat<T>;
    @always_inline
    pub fn neg(self: &DualQuat<T>) DualQuat<T> {
        return DualQuat::<T> { real: -self.real, dual: -self.dual };
    }
}

extend<T: Float> DualQuat<T> as Add {
    type Output = DualQuat<T>;
    @always_inline
    pub fn add(self: &DualQuat<T>, p: &DualQuat<T>) DualQuat<T> {
        return DualQuat::<T> { real: self.real + p.real, dual: self.dual + p.dual };
    }
}

extend<T: Float> DualQuat<T> as Mul {
    type Output = DualQuat<T>;
    @always_inline
    pub fn mul(self: &DualQuat<T>, o: &DualQuat<T>) DualQuat<T> {
        return DualQuat::<T> { real: self.real * o.real, dual: self.real * o.dual + self.dual * o.real };
    }
}

extend<T: Float> DualQuat<T> as Mul<Vec<T, 3>> {
    type Output = Vec<T, 3>;
    @always_inline
    pub fn mul(self: &DualQuat<T>, v: &Vec<T, 3>) Vec<T, 3> {
        let rx = self.real.x;
        let ry = self.real.y;
        let rz = self.real.z;
        let rw = self.real.w;
        let dx = self.dual.x;
        let dy = self.dual.y;
        let dz = self.dual.z;
        let dw = self.dual.w;
        let vx = v.e[0];
        let vy = v.e[1];
        let vz = v.e[2];
        let crvx = ry * vz - vy * rz;
        let crvy = rz * vx - vz * rx;
        let crvz = rx * vy - vx * ry;
        let tx = crvx + vx * rw + dx;
        let ty = crvy + vy * rw + dy;
        let tz = crvz + vz * rw + dz;
        let crtx = ry * tz - ty * rz;
        let crty = rz * tx - tz * rx;
        let crtz = rx * ty - tx * ry;
        let two = T::from_i64(2);
        return Vec::<T, 3> {
            e: [
                (crtx + dx * rw - rx * dw) * two + vx,
                (crty + dy * rw - ry * dw) * two + vy,
                (crtz + dz * rw - rz * dw) * two + vz,
            ],
        };
    }
}

extend<T: Float> Vec<T, 3> as Mul<DualQuat<T>> {
    type Output = Vec<T, 3>;
    @always_inline
    pub fn mul(self: &Vec<T, 3>, q: &DualQuat<T>) Vec<T, 3> {
        return q.inverse() * *self;
    }
}

extend<T: Float> DualQuat<T> as Mul<Vec<T, 4>> {
    type Output = Vec<T, 4>;
    @always_inline
    pub fn mul(self: &DualQuat<T>, v: &Vec<T, 4>) Vec<T, 4> {
        let r = *self * Vec::<T, 3> { e: [v.e[0], v.e[1], v.e[2]] };
        return Vec::<T, 4> { e: [r.e[0], r.e[1], r.e[2], v.e[3]] };
    }
}

extend<T: Float> Vec<T, 4> as Mul<DualQuat<T>> {
    type Output = Vec<T, 4>;
    @always_inline
    pub fn mul(self: &Vec<T, 4>, q: &DualQuat<T>) Vec<T, 4> {
        return q.inverse() * *self;
    }
}

extend<T: Float> DualQuat<T> as Mul<T> {
    type Output = DualQuat<T>;
    @always_inline
    pub fn mul(self: &DualQuat<T>, s: &T) DualQuat<T> {
        return DualQuat::<T> { real: self.real * *s, dual: self.dual * *s };
    }
}

extend<T: Float> T as Mul<DualQuat<T>> {
    type Output = DualQuat<T>;
    @always_inline
    pub fn mul(self: &T, q: &DualQuat<T>) DualQuat<T> {
        return *q * *self;
    }
}

extend<T: Float> DualQuat<T> as Div<T> {
    type Output = DualQuat<T>;
    @always_inline
    pub fn div(self: &DualQuat<T>, s: &T) DualQuat<T> {
        return DualQuat::<T> { real: self.real / *s, dual: self.dual / *s };
    }
}

extend<T: Float> DualQuat<T> as Normalize {
    @always_inline
    pub fn normalize(self: DualQuat<T>) DualQuat<T> {
        return self / length(self.real);
    }
}

extend<T: Float> DualQuat<T> as Invertible {
    @always_inline
    pub fn inverse(self: DualQuat<T>) DualQuat<T> {
        let real = conjugate(self.real);
        let dual = conjugate(self.dual);
        return DualQuat::<T> { real: real, dual: dual + real * (T::from_f32(-2.0) * dot(real, dual)) };
    }
}

extend<T: Float> DualQuat<T> as Lerp<T> {
    @always_inline
    pub fn lerp(self: DualQuat<T>, y: DualQuat<T>, a: T) DualQuat<T> {
        assert(a.greater_equal(T::zero()) && a.less_equal(T::one()), "lerp: the interpolant is outside [0, 1]");
        let k = if dot(self.real, y.real).less(T::zero()) {
            -a
        } else {
            a
        };
        return self * (T::one() - a) + y * k;
    }
}
