// Compile-time reflection derive helpers built over `type_info`, `fields`, `variants`, and `payloads`.
// Provides the default implementations backing `@derive(Format, Hash, Eq, Ord, Clone)` together with
// prover specification models (`reflect_equiv`, `reflect_less`, `reflect_hash_chunks`, `clone_keeps`,
// `cell_free`). Monomorphizes per concrete type with zero runtime metadata traversal.
import std::spec::seq as *;

/// Format a struct, tuple, or union as `"Name { field: value, ... }"` using each field's [`Format`].
pub fn reflect_string<T>(v: &T) String {
    let ti = type_info::<T>();
    let mut s = String::from_str(ti.name);
    s.push_str(" { ");
    inline for f in fields(v) {
        if f.index > 0 {
            s.push_str(", ");
        }
        s.push_str(f.name);
        s.push_str(": ");
        reflect_fmt_field(&mut s, &f.value);
    }
    s.push_str(" }");
    return s;
}

fn reflect_fmt_field<V: Format>(out: &mut String, x: &V) {
    out.push_str(x.fmt().as_str());
}

/// Format an enum's active variant and payloads as `"Variant"` or `"Variant(p0, p1)"`.
pub fn reflect_variant_string<T>(e: &T) String {
    let mut s = String::new();
    inline for v in variants(e) {
        if v.is_active {
            s.push_str(v.name);
            if v.payload > 0 {
                s.push_str("(");
                inline for p in payloads(v) {
                    if p.index > 0 {
                        s.push_str(", ");
                    }
                    reflect_fmt_field(&mut s, &p.value);
                }
                s.push_str(")");
            }
        }
    }
    return s;
}

/// Format any struct, tuple, union, or enum using [`reflect_variant_string`] or [`reflect_string`].
pub fn reflect_any_string<T>(v: &T) String {
    if type_info::<T>().kind == TypeTag::Enum {
        return reflect_variant_string(v);
    }
    return reflect_string(v);
}

/// Feed every field of a struct, tuple, or union into `h` in declaration order via [`Hash::hash_into`].
pub fn reflect_hash_into<T, H: Hasher>(v: &T, h: &mut H) {
    inline for f in fields(v) {
        reflect_hash_into_field(&f.value, h);
    }
}

fn reflect_hash_into_field<V: Hash, H: Hasher>(x: &V, h: &mut H) {
    x.hash_into(h);
}

/// Feed an enum's active discriminant tag and each payload into `h` via [`Hash::hash_into`].
pub fn reflect_variant_hash_into<T, H: Hasher>(e: &T, h: &mut H) {
    inline for v in variants(e) {
        if v.is_active {
            h.write_u64(v.tag as u64);
            inline for p in payloads(v) {
                reflect_hash_into_field(&p.value, h);
            }
        }
    }
}

/// Prover specification of the byte chunks written by [`reflect_any_hash_into`].
@trusted
pub spec fn reflect_hash_chunks<T>(v: &T) Seq<Seq<u8>>;

/// Equivalence-respecting axiom: [`reflect_equiv`] values produce identical [`reflect_hash_chunks`].
@trusted
pub lemma reflect_hash_equiv<T>(a: &T, b: &T)
    requires reflect_equiv(a, b)
    ensures reflect_hash_chunks(a) == reflect_hash_chunks(b);

/// Hash any struct, tuple, or enum into `h` by dispatching to field-wise or variant-wise reflection.
pub fn reflect_any_hash_into<T, H: Hasher>(v: &T, h: &mut H)
    ensures *h == after_all(&old(*h), reflect_hash_chunks(v))
{
    if type_info::<T>().kind == TypeTag::Enum {
        reflect_variant_hash_into(v, h);
        return;
    }
    reflect_hash_into(v, h);
}

/// Prover specification of structural equivalence decided by [`reflect_any_eq`].
@trusted
pub spec fn reflect_equiv<T>(a: &T, b: &T) bool;

/// Prover specification of [`Clone`] preservation: `b` is equivalent to `a` when `T` is cell-free and `Eq`.
@trusted
pub spec fn clone_keeps<T>(a: &T, b: &T) bool;

/// Prover predicate holding when values of `T` contain no [`UnsafeCell`] storage.
@trusted
pub spec fn cell_free<T>() bool;

/// Reflexivity axiom for [`reflect_equiv`].
@trusted
pub lemma reflect_equiv_refl<T>(a: &T)
    ensures reflect_equiv(a, a);

/// Symmetry axiom for [`reflect_equiv`].
@trusted
pub lemma reflect_equiv_sym<T>(a: &T, b: &T)
    requires reflect_equiv(a, b)
    ensures reflect_equiv(b, a);

/// Transitivity axiom for [`reflect_equiv`].
@trusted
pub lemma reflect_equiv_trans<T>(a: &T, b: &T, c: &T)
    requires reflect_equiv(a, b) && reflect_equiv(b, c)
    ensures reflect_equiv(a, c);

/// Prover specification of strict structural ordering decided by [`reflect_any_cmp`].
@trusted
pub spec fn reflect_less<T>(a: &T, b: &T) bool;

/// Irreflexivity axiom for [`reflect_less`].
@trusted
pub lemma reflect_less_irrefl<T>(a: &T)
    ensures !reflect_less(a, a);

/// Transitivity axiom for [`reflect_less`].
@trusted
pub lemma reflect_less_trans<T>(a: &T, b: &T, c: &T)
    requires reflect_less(a, b) && reflect_less(b, c)
    ensures reflect_less(a, c);

/// Totality axiom relating [`reflect_less`] and [`reflect_equiv`].
@trusted
pub lemma reflect_less_total<T>(a: &T, b: &T)
    ensures reflect_less(a, b) || reflect_equiv(a, b) || reflect_less(b, a);

/// Congruence axiom: [`reflect_equiv`] values compare identically under [`reflect_less`].
@trusted
pub lemma reflect_less_equiv<T>(a: &T, b: &T, c: &T)
    requires reflect_equiv(a, b)
    ensures reflect_less(a, c) == reflect_less(b, c) && reflect_less(c, a) == reflect_less(c, b);

/// Compare two structs or tuples field-by-field in declaration order using [`Eq`].
pub fn reflect_eq<T>(a: &T, b: &T) bool {
    inline for f in fields(a, b) {
        if !reflect_eq_field(&f.value, &f.other) {
            return false;
        }
    }
    return true;
}

fn reflect_eq_field<V: Eq>(x: &V, y: &V) bool {
    return x.eq(y);
}

/// Compare two enums by active variant and pairwise payload equality using [`Eq`].
pub fn reflect_variant_eq<T>(a: &T, b: &T) bool {
    let mut r = true;
    inline for v in variants(a, b) {
        if v.is_active {
            if !v.other_active {
                r = false;
            } else {
                inline for p in payloads(v) {
                    if !reflect_eq_field(&p.value, &p.other) {
                        r = false;
                    }
                }
            }
        }
    }
    return r;
}

/// Compare two structs or tuples lexicographically in declaration order using [`Ord`].
pub fn reflect_cmp<T>(a: &T, b: &T) i32 {
    inline for f in fields(a, b) {
        let c = reflect_cmp_field(&f.value, &f.other);
        if c != 0 {
            return c;
        }
    }
    return 0;
}

fn reflect_cmp_field<V: Ord>(x: &V, y: &V) i32 {
    return x.cmp(y);
}

/// Compare two enums by discriminant tag first, then lexicographically across active payloads.
pub fn reflect_variant_cmp<T>(a: &T, b: &T) i32 {
    let mut ta: i32 = 0;
    let mut tb: i32 = 0;
    inline for v in variants(a) {
        if v.is_active {
            ta = v.tag;
        }
    }
    inline for v in variants(b) {
        if v.is_active {
            tb = v.tag;
        }
    }
    if ta != tb {
        if ta < tb {
            return -1;
        }
        return 1;
    }
    let mut c: i32 = 0;
    inline for v in variants(a, b) {
        if v.is_active && v.other_active {
            inline for p in payloads(v) {
                if c == 0 {
                    c = reflect_cmp_field(&p.value, &p.other);
                }
            }
        }
    }
    return c;
}

/// Compare `a` and `b` for structural equality across structs, tuples, and enums.
///
/// Panics: `T` is a union.
pub fn reflect_any_eq<T>(a: &T, b: &T) bool
    ensures |r| r == reflect_equiv(a, b)
{
    if type_info::<T>().kind == TypeTag::Union {
        panic("a derived 'eq' covers structs, tuples, and enums; write it by hand for a union");
    }
    if type_info::<T>().kind == TypeTag::Enum {
        return reflect_variant_eq(a, b);
    }
    return reflect_eq(a, b);
}

/// Compare `a` and `b` lexicographically (returning negative, zero, or positive).
///
/// Panics: `T` is a union.
pub fn reflect_any_cmp<T>(a: &T, b: &T) i32
    ensures |r| r < 0 == reflect_less(a, b) && r > 0 == reflect_less(b, a) && r == 0 == reflect_equiv(a, b)
{
    if type_info::<T>().kind == TypeTag::Union {
        panic("a derived 'cmp' covers structs, tuples, and enums; write it by hand for a union");
    }
    if type_info::<T>().kind == TypeTag::Enum {
        return reflect_variant_cmp(a, b);
    }
    return reflect_cmp(a, b);
}

/// Construct a deep copy of a struct or tuple by cloning each field into uninitialized storage.
///
/// Panics: `T` is an enum or union.
pub fn reflect_clone<T>(v: &T) T
    ensures |r| clone_keeps(v, &r)
{
    if type_info::<T>().kind == TypeTag::Enum || type_info::<T>().kind == TypeTag::Union {
        panic("a derived 'clone' covers structs and tuples; write it by hand for an enum or union");
    }
    let mut out = Uninit::<T> { none: 0 };
    inline for f in fields(&mut unsafe out.value, v) {
        reflect_clone_field(&mut f.value, &f.other);
    }
    return unsafe out.value;
}

// Raw pointer store writes into uninitialized `Uninit` storage without dropping garbage.
fn reflect_clone_field<V: Clone>(dst: &mut V, src: &V) {
    let p = dst as *mut V;
    unsafe *p = src.clone();
}
