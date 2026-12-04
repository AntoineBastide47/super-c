// Text and hash of vectors, matrices, quaternions and dual quaternions. `to_string` and the `Format`
// conformances give the type prefix (`d` for f64, `i` for i32, `u8`, `f128`, ..: `Scalar::push_name`), each
// built-in float as C's `%f` of the value as an f64, each built-in integer as C's `%d` of its low 32 bits as
// a signed int (a `u32` above `i32::MAX` or a large 64-bit value prints as that int), an `Int<N>` or
// `UInt<N>` as its decimal value, a float format wider than f64 as its own `to_string`
// (`Scalar::push_value`), and cut the text at 4095 bytes. There are no precision, width, delimiter or
// order options. The `Hash` conformances write each component through its own `Hash`, in order, so values
// equal under `==` hash equally.
import std::math::scalar as *;
import std::spec::seq as *;
import std::math::vec as *;
import std::math::mat as *;
import std::math::quat as *;
import std::math::dual_quat as *;

const TEXT_BYTES_MAX: usize = 4095;

/// The text of a vector, a matrix, a quaternion or a dual quaternion, as its `fmt`
/// gives it (`vec3(1.000000, 2.000000, 3.000000)`, `imat2x2((1, 2), (3, 4))`, `dquat(1.000000, {0.000000,
/// ..})`).
pub fn to_string<G: Format + Copy>(x: G) String {
    return x.fmt();
}

// The components of `v` separated by ", ".
fn push_components<T: Scalar, const N: usize>(s: &mut String, v: &Vec<T, N>) {
    for i in 0..N {
        if i > 0 {
            s.push_str(", ");
        }
        T::push_value(s, unsafe v.e[i]);
    }
}

// A quaternion as `to_string` writes it inside the parentheses: `w, {x, y, z}`.
fn push_quat_parts<T: Float>(s: &mut String, q: &Quat<T>) {
    T::push_value(s, q.w);
    s.push_str(", {");
    T::push_value(s, q.x);
    s.push_str(", ");
    T::push_value(s, q.y);
    s.push_str(", ");
    T::push_value(s, q.z);
    s.push_str("}");
}

extend<T: Scalar, const N: usize> Vec<T, N> as Format {
    /// `<prefix>vecN(x, y, ..)`.
    pub fn fmt(self: &Vec<T, N>) String {
        let mut s = String::new();
        T::push_name(&mut s);
        s.push_str("vec");
        s.push_u64(N as u64);
        s.push_str("(");
        push_components(&mut s, self);
        s.push_str(")");
        return s;
    }
}

extend<T: Elem + Hash, const N: usize> Vec<T, N> as Hash {
    spec fn hash_chunks(self: &Vec<T, N>) Seq<Seq<u8>> {
        return fixed_chunks(Seq::<Seq<u8>>::empty(), &self.e, N as int);
    }

    lemma hash_equiv(a: &Vec<T, N>, b: &Vec<T, N>) {
        fixed_chunks_equiv(Seq::<Seq<u8>>::empty(), &a.e, &b.e, N, N as int);
    }

    /// Every component through its own `hash_into`, x first.
    pub fn hash_into<H: Hasher>(self: &Vec<T, N>, h: &mut H) {
        ghost let h0 = &old(*h);
        for i in 0..N
            invariant *h == after_all(h0, fixed_chunks(Seq::<Seq<u8>>::empty(), &self.e, i as int))
        {
            ghost let m = &*h;
            self.e[i].hash_into(h);
            after_all_concat(h0, m, fixed_chunks(Seq::<Seq<u8>>::empty(), &self.e, i as int), self.e[i].hash_chunks());
        }
    }
}

extend<const N: usize> Vec<bool, N> as Format {
    /// `bvecN(true, false, ..)`.
    pub fn fmt(self: &Vec<bool, N>) String {
        let mut s = String::new();
        s.push_str("bvec");
        s.push_u64(N as u64);
        s.push_str("(");
        for i in 0..N {
            if i > 0 {
                s.push_str(", ");
            }
            s.push_str(
                if unsafe self.e[i] {
                    "true"
                } else {
                    "false"
                },
            );
        }
        s.push_str(")");
        return s;
    }
}

extend<T: Scalar, const C: usize, const R: usize> Mat<T, C, R> as Format {
    /// `<prefix>matCxR((c0r0, c0r1, ..), (c1r0, ..), ..)`, column by column, square matrices included
    /// (`mat2x2`, not `mat2`).
    pub fn fmt(self: &Mat<T, C, R>) String {
        let mut s = String::new();
        T::push_name(&mut s);
        s.push_str("mat");
        s.push_u64(C as u64);
        s.push_str("x");
        s.push_u64(R as u64);
        s.push_str("(");
        for i in 0..C {
            if i > 0 {
                s.push_str(", ");
            }
            s.push_str("(");
            push_components(&mut s, unsafe &self.c[i]);
            s.push_str(")");
        }
        s.push_str(")");
        // Only a `dmat4x4` of huge values reaches the cut.
        s.truncate(TEXT_BYTES_MAX);
        return s;
    }
}

extend<T: Scalar + Hash, const C: usize, const R: usize> Mat<T, C, R> as Hash {
    spec fn hash_chunks(self: &Mat<T, C, R>) Seq<Seq<u8>> {
        return fixed_chunks(Seq::<Seq<u8>>::empty(), &self.c, C as int);
    }

    lemma hash_equiv(a: &Mat<T, C, R>, b: &Mat<T, C, R>) {
        fixed_chunks_equiv(Seq::<Seq<u8>>::empty(), &a.c, &b.c, C, C as int);
    }

    /// Every column, column 0 first.
    pub fn hash_into<H: Hasher>(self: &Mat<T, C, R>, h: &mut H) {
        ghost let h0 = &old(*h);
        for i in 0..C
            invariant *h == after_all(h0, fixed_chunks(Seq::<Seq<u8>>::empty(), &self.c, i as int))
        {
            ghost let m = &*h;
            self.c[i].hash_into(h);
            after_all_concat(h0, m, fixed_chunks(Seq::<Seq<u8>>::empty(), &self.c, i as int), self.c[i].hash_chunks());
        }
    }
}

extend<T: Float> Quat<T> as Format {
    /// `<prefix>quat(w, {x, y, z})`.
    pub fn fmt(self: &Quat<T>) String {
        let mut s = String::new();
        T::push_name(&mut s);
        s.push_str("quat(");
        push_quat_parts(&mut s, self);
        s.push_str(")");
        return s;
    }
}

extend<T: Float + Hash> Quat<T> as Hash {
    spec fn hash_chunks(self: &Quat<T>) Seq<Seq<u8>> {
        return self.x.hash_chunks().concat(self.y.hash_chunks()).concat(self.z.hash_chunks()).concat(
            self.w.hash_chunks(),
        );
    }

    lemma hash_equiv(a: &Quat<T>, b: &Quat<T>) {
        T::hash_equiv(&a.x, &b.x);
        T::hash_equiv(&a.y, &b.y);
        T::hash_equiv(&a.z, &b.z);
        T::hash_equiv(&a.w, &b.w);
    }

    /// The components x, y, z, then w, each through its own `hash_into`.
    pub fn hash_into<H: Hasher>(self: &Quat<T>, h: &mut H) {
        ghost let h0 = &old(*h);
        self.x.hash_into(h);
        ghost let m1 = &*h;
        self.y.hash_into(h);
        after_all_concat(h0, m1, self.x.hash_chunks(), self.y.hash_chunks());
        ghost let m2 = &*h;
        self.z.hash_into(h);
        after_all_concat(h0, m2, self.x.hash_chunks().concat(self.y.hash_chunks()), self.z.hash_chunks());
        ghost let m3 = &*h;
        self.w.hash_into(h);
        after_all_concat(
            h0,
            m3,
            self.x.hash_chunks().concat(self.y.hash_chunks()).concat(self.z.hash_chunks()),
            self.w.hash_chunks(),
        );
    }
}

extend<T: Float> DualQuat<T> as Format {
    /// `<prefix>dualquat((w, {x, y, z}), (w, {x, y, z}))`, the real part first.
    pub fn fmt(self: &DualQuat<T>) String {
        let mut s = String::new();
        T::push_name(&mut s);
        s.push_str("dualquat((");
        push_quat_parts(&mut s, &self.real);
        s.push_str("), (");
        push_quat_parts(&mut s, &self.dual);
        s.push_str("))");
        return s;
    }
}

extend<T: Float + Hash> DualQuat<T> as Hash {
    spec fn hash_chunks(self: &DualQuat<T>) Seq<Seq<u8>> {
        return self.real.hash_chunks().concat(self.dual.hash_chunks());
    }

    lemma hash_equiv(a: &DualQuat<T>, b: &DualQuat<T>) {
        Quat::<T>::hash_equiv(&a.real, &b.real);
        Quat::<T>::hash_equiv(&a.dual, &b.dual);
    }

    /// The real, then the dual quaternion.
    pub fn hash_into<H: Hasher>(self: &DualQuat<T>, h: &mut H) {
        ghost let h0 = &old(*h);
        self.real.hash_into(h);
        ghost let m = &*h;
        self.dual.hash_into(h);
        after_all_concat(h0, m, self.real.hash_chunks(), self.dual.hash_chunks());
    }
}
