// `Format` and `Hash` implementations for vectors, matrices, quaternions, and dual quaternions, plus `to_string`.
// Output uses GLM-style type prefixes (`vec3(...)`, `imat2x2(...)`, `dquat(...)`) truncated at 4095 bytes.
// `Hash` writes components in canonical order via each scalar's `Hash` so values equal under `==` hash identically.

import std::math::scalar as *;
import std::spec::seq as *;
import std::math::vec as *;
import std::math::mat as *;
import std::math::quat as *;
import std::math::dual_quat as *;

const TEXT_BYTES_MAX: usize = 4095;

/// Formats a vector, matrix, quaternion, or dual quaternion using its `Format` implementation.
pub fn to_string<G: Format + Copy>(x: G) String {
    return x.fmt();
}

fn push_components<T: Scalar, const N: usize>(s: &mut String, v: &Vec<T, N>) {
    for i in 0..N {
        if i > 0 {
            s.push_str(", ");
        }
        T::push_value(s, v.e[i]);
    }
}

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
                if self.e[i] {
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
            push_components(&mut s, &self.c[i]);
            s.push_str(")");
        }
        s.push_str(")");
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

    pub fn hash_into<H: Hasher>(self: &DualQuat<T>, h: &mut H) {
        ghost let h0 = &old(*h);
        self.real.hash_into(h);
        ghost let m = &*h;
        self.dual.hash_into(h);
        after_all_concat(h0, m, self.real.hash_chunks(), self.dual.hash_chunks());
    }
}
