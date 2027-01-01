// Core prelude interfaces: RAII (`Free`), concurrency/copy markers (`Send`, `Sync`, `Copy`,
// `Zeroable`, `FnPtr`), SIMD lane bounds, operator overloading, equality/ordering/hashing,
// allocators (`Allocator`, `Global`), I/O (`Reader`, `Writer`), iterators, conversions, and indexing.
// Emits no C struct bodies for interfaces so prelude headers remain cycle-free.
import std::spec::seq as *;

/// Type owning resources that run cleanup automatically at scope exit (or explicitly via `.free()`).
pub interface Free {
    /// Release resources owned by `self`; explicit calls consume the value.
    fn free(self: &mut Self);
}

/// Structural marker indicating ownership of `Self` may safely transfer across threads.
pub interface Send {}

/// Structural marker indicating shared references `&Self` may safely cross thread boundaries.
pub interface Sync {}

/// Unsafe marker asserting all-zero bytes form a valid value of `Self` regardless of private fields.
pub interface Zeroable {}

/// Structural marker indicating values of `Self` duplicate via bitwise copy rather than moving.
pub interface Copy {}

/// Structural marker satisfied only by non-capturing function pointer types (`fn(...) R`).
pub interface FnPtr: Copy {}

/// Marker for valid [`Simd`] lane types (`i8`..`i64`, `u8`..`u64`, `f32`, `f64`).
pub interface SimdElement: Copy {}

/// Marker for integer [`Simd`] lane types (`i8`..`i64`, `u8`..`u64`).
pub interface SimdInt: SimdElement {
    /// Unsigned integer lane type of the same bit width.
    type Unsigned;
}

/// Marker for signed [`Simd`] lane types (`i8`..`i64`, `f32`, `f64`).
pub interface SimdSigned: SimdElement {}

/// Marker for floating-point [`Simd`] lane types (`f32`, `f64`).
pub interface SimdFloat: SimdSigned {
    /// Unsigned integer lane type with the same bit width as the float.
    type Bits;
}

/// Binary `+` operator overloading (`a + b` dispatches to `a.add(&b)`).
pub interface Add<Rhs = Self> {
    /// Result type of `self + other`.
    type Output;
    /// Add `other` to `self`.
    fn add(self: &Self, other: &Rhs) Self::Output;
}
/// Binary `-` operator overloading (`a - b` dispatches to `a.sub(&b)`).
pub interface Sub<Rhs = Self> {
    /// Result type of `self - other`.
    type Output;
    /// Subtract `other` from `self`.
    fn sub(self: &Self, other: &Rhs) Self::Output;
}
/// Binary `*` operator overloading (`a * b` dispatches to `a.mul(&b)`).
pub interface Mul<Rhs = Self> {
    /// Result type of `self * other`.
    type Output;
    /// Multiply `self` by `other`.
    fn mul(self: &Self, other: &Rhs) Self::Output;
}
/// Binary `/` operator overloading (`a / b` dispatches to `a.div(&b)`).
pub interface Div<Rhs = Self> {
    /// Result type of `self / other`.
    type Output;
    /// Divide `self` by `other`.
    fn div(self: &Self, other: &Rhs) Self::Output;
}
/// Binary `%` operator overloading (`a % b` dispatches to `a.rem(&b)`).
pub interface Rem<Rhs = Self> {
    /// Result type of `self % other`.
    type Output;
    /// Compute the remainder of dividing `self` by `other`.
    fn rem(self: &Self, other: &Rhs) Self::Output;
}
/// Unary `-` operator overloading (`-a` dispatches to `a.neg()`).
pub interface Neg {
    /// Result type of `-self`.
    type Output;
    /// Negate `self`.
    fn neg(self: &Self) Self::Output;
}

/// Binary `&` operator overloading (`a & b` dispatches to `a.bit_and(&b)`).
pub interface BitAnd<Rhs = Self> {
    /// Result type of `self & other`.
    type Output;
    /// Compute the bitwise AND of `self` and `other`.
    fn bit_and(self: &Self, other: &Rhs) Self::Output;
}
/// Binary `|` operator overloading (`a | b` dispatches to `a.bit_or(&b)`).
pub interface BitOr<Rhs = Self> {
    /// Result type of `self | other`.
    type Output;
    /// Compute the bitwise OR of `self` and `other`.
    fn bit_or(self: &Self, other: &Rhs) Self::Output;
}
/// Binary `^` operator overloading (`a ^ b` dispatches to `a.bit_xor(&b)`).
pub interface BitXor<Rhs = Self> {
    /// Result type of `self ^ other`.
    type Output;
    /// Compute the bitwise XOR of `self` and `other`.
    fn bit_xor(self: &Self, other: &Rhs) Self::Output;
}
/// Unary `~` operator overloading (`~a` dispatches to `a.bit_not()`).
pub interface BitNot {
    /// Result type of `~self`.
    type Output;
    /// Compute the bitwise NOT of `self`.
    fn bit_not(self: &Self) Self::Output;
}

/// Left-shift `<<` operator overloading (`a << amount` dispatches to `a.shl(amount)`).
pub interface Shl<Rhs = usize> {
    /// Result type of `self << amount`.
    type Output;
    /// Shift `self` left by `amount`.
    fn shl(self: &Self, amount: Rhs) Self::Output;
}
/// Right-shift `>>` operator overloading (`a >> amount` dispatches to `a.shr(amount)`).
pub interface Shr<Rhs = usize> {
    /// Result type of `self >> amount`.
    type Output;
    /// Shift `self` right by `amount`.
    fn shr(self: &Self, amount: Rhs) Self::Output;
}

/// Canonical default value constructible without arguments; defaults to field-wise reflection via [`reflect_default`].
pub interface Default {
    /// Return the default value of `Self`.
    fn default() Self {
        return reflect_default::<Self>();
    }
}

/// Explicit deep duplication; defaults to field-wise reflection via `reflect_clone`.
pub interface Clone {
    /// Return an independent deep copy of `self`.
    fn clone(self: &Self) Self
        ensures |r| clone_keeps(self, &r)
    {
        return reflect_clone(self);
    }
}

/// Shared auto-dereference for smart pointers (chained up to 8 hops; wrapper's own methods take precedence).
pub interface Deref<Target> {
    /// Borrow the underlying `Target` value.
    fn deref(self: &Self) &Target;
}
/// Mutable auto-dereference for smart pointers (`&mut self` method dispatch and `*x`).
pub interface DerefMut<Target> {
    /// Mutably borrow the underlying `Target` value.
    fn deref_mut(self: &mut Self) &mut Target;
}

/// Infallible value conversion from `T` into `Self`; automatically supplies the mirror [`Into`].
pub interface From<T> {
    /// Convert `value` into `Self`.
    fn from(value: T) Self;
}
/// Infallible value conversion from `Self` into `T`; blanket-provided by implementing [`From`].
pub interface Into<T> {
    /// Consume `self` and convert it into `T`.
    fn into(self: Self) T;
}

/// Equivalence relation (`==`, `!=`); defaults to structural reflection via `reflect_any_eq`.
pub interface Eq {
    /// Prover specification of the equivalence relation decided by [`Eq::eq`].
    spec fn equiv(self: &Self, other: &Self) bool {
        return reflect_equiv(self, other);
    }

    /// Return true if `self` and `other` are equivalent.
    fn eq(self: &Self, other: &Self) bool
        ensures |r| r == Self::equiv(self, other)
    {
        return reflect_any_eq(self, other);
    }

    /// Return true if `self` and `other` are not equivalent.
    fn ne(self: &Self, other: &Self) bool
        ensures |r| r == !Self::equiv(self, other)
    {
        return !self.eq(other);
    }

    /// Proof that [`Eq::equiv`] is reflexive.
    lemma equiv_refl(a: &Self)
        ensures Self::equiv(a, a)
    {
        reflect_equiv_refl(a);
    }

    /// Proof that [`Eq::equiv`] is symmetric.
    lemma equiv_sym(a: &Self, b: &Self)
        requires Self::equiv(a, b)
        ensures Self::equiv(b, a)
    {
        reflect_equiv_sym(a, b);
    }

    /// Proof that [`Eq::equiv`] is transitive.
    lemma equiv_trans(a: &Self, b: &Self, c: &Self)
        requires Self::equiv(a, b) && Self::equiv(b, c)
        ensures Self::equiv(a, c)
    {
        reflect_equiv_trans(a, b, c);
    }
}

/// Total strict ordering compatible with [`Eq`]; defaults to lexicographic reflection via `reflect_any_cmp`.
pub interface Ord: Eq {
    /// Prover specification of the strict ordering decided by [`Ord::cmp`].
    spec fn less(self: &Self, other: &Self) bool {
        return reflect_less(self, other);
    }

    /// Compare `self` and `other`, returning negative if less, zero if equivalent, or positive if greater.
    fn cmp(self: &Self, other: &Self) i32
        ensures |r| r < 0 == Self::less(self, other) && r > 0 == Self::less(other, self)
        ensures |r| r == 0 == Self::equiv(self, other)
    {
        return reflect_any_cmp(self, other);
    }

    /// Proof that [`Ord::less`] is irreflexive.
    lemma less_irrefl(a: &Self)
        ensures !Self::less(a, a)
    {
        reflect_less_irrefl(a);
    }

    /// Proof that [`Ord::less`] is transitive.
    lemma less_trans(a: &Self, b: &Self, c: &Self)
        requires Self::less(a, b) && Self::less(b, c)
        ensures Self::less(a, c)
    {
        reflect_less_trans(a, b, c);
    }

    /// Proof of trichotomy between [`Ord::less`] and [`Eq::equiv`].
    lemma less_total(a: &Self, b: &Self)
        ensures Self::less(a, b) || Self::equiv(a, b) || Self::less(b, a)
    {
        reflect_less_total(a, b);
    }

    /// Proof that [`Ord::less`] respects [`Eq::equiv`].
    lemma less_equiv(a: &Self, b: &Self, c: &Self)
        requires Self::equiv(a, b)
        ensures Self::less(a, c) == Self::less(b, c) && Self::less(c, a) == Self::less(c, b)
    {
        reflect_less_equiv(a, b, c);
    }
}

/// Byte-stream sink producing a 64-bit hash digest.
pub interface Hasher {
    /// Prover model of the hasher state after feeding `bytes`.
    spec fn after(self: &Self, bytes: Seq<u8>) Self;

    /// Feed `bytes` into the hash state.
    fn write(self: &mut Self, bytes: []u8)
        ensures *self == old(*self).after(bytes.view());
    /// Finalize and return the 64-bit hash digest without consuming `self`.
    fn finish(self: &Self) u64;

    /// Feed a single byte `v` into the hash state.
    fn write_u8(self: &mut Self, v: u8)
        ensures *self == old(*self).after(Seq::<u8>::empty().push(v))
    {
        let b: [u8; 1] = [v];
        let s: []u8 = b;
        assert s.view() == Seq::<u8>::empty().push(v) by {};
        self.write(s);
    }

    /// Feed `v` in little-endian byte order into the hash state.
    fn write_u64(self: &mut Self, v: u64)
        ensures *self == old(*self).after(le_u64(v))
    {
        let b: [u8; 8] = [
            v as u8,
            (v >> 8) as u8,
            (v >> 16) as u8,
            (v >> 24) as u8,
            (v >> 32) as u8,
            (v >> 40) as u8,
            (v >> 48) as u8,
            (v >> 56) as u8,
        ];
        let s: []u8 = b;
        assert s.view() == le_u64(v) by {};
        self.write(s);
    }
}

/// Prover model of the [`Hasher`] state after writing each chunk in `chunks` in order.
pub spec fn after_all<H: Hasher>(h: &H, chunks: Seq<Seq<u8>>) H
    decreases chunks.len()
{
    return if chunks.len() == 0 {
        *h
    } else {
        after_all(h, chunks.take(chunks.len() - 1)).after(chunks[chunks.len() - 1])
    };
}

/// Lemma: writing chunk sequence `a` followed by `b` equals writing `a.concat(b)`.
pub lemma after_all_concat<H: Hasher>(h: &H, m: &H, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    requires *m == after_all(h, a)
    ensures after_all(m, b) == after_all(h, a.concat(b))
    decreases b.len()
{
    if b.len() != 0 {
        after_all_concat(h, m, a, b.take(b.len() - 1));
        assert a.concat(b).take(a.len() + b.len() - 1) == a.concat(b.take(b.len() - 1)) by {};
        assert a.concat(b)[a.len() + b.len() - 1] == b[b.len() - 1] by {};
    } else {
        assert a.concat(b) == a by {};
    }
}

lemma after_none<H: Hasher>(h: &H)
    ensures after_all(h, Seq::<Seq<u8>>::empty()) == *h
{}

/// Lemma: writing `cs.push(c)` equals feeding `c` after `after_all(h, cs)`.
pub lemma after_push<H: Hasher>(h: &H, cs: Seq<Seq<u8>>, c: Seq<u8>)
    ensures after_all(h, cs.push(c)) == after_all(h, cs).after(c)
{
    assert cs.push(c).take(cs.len()) == cs && cs.push(c)[cs.len()] == c by {};
}

/// Lemma: writing a single chunk `c` equals `h.after(c)`.
pub lemma after_one<H: Hasher>(h: &H, c: Seq<u8>)
    ensures after_all(h, Seq::<Seq<u8>>::empty().push(c)) == h.after(c)
{
    after_none(h);
    assert Seq::<Seq<u8>>::empty().push(c).take(0) == Seq::<Seq<u8>>::empty() && Seq::<Seq<u8>>::empty().push(c)[0] == c by {};
}

/// Single-chunk sequence written by [`Hasher::write_u64`].
pub spec fn chunk_u64(v: u64) Seq<Seq<u8>> {
    return Seq::<Seq<u8>>::empty().push(le_u64(v));
}

/// Single-chunk sequence written by [`Hasher::write_u8`].
pub spec fn chunk_u8(v: u8) Seq<Seq<u8>> {
    return Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(v));
}

/// Lemma: element-wise [`Eq::equiv`] on the first `m` elements of a fixed array is reflexive.
pub lemma fixed_equiv_refl<T: Eq, const N: usize>(a: &[T; N], m: usize)
    requires m <= N
    ensures forall k in 0..m { T::equiv(&a[k], &a[k]) }
{
    let mut i: usize = 0;
    while i < m
        invariant i <= m && forall k in 0..i { T::equiv(&a[k], &a[k]) }
        decreases m - i
    {
        T::equiv_refl(&a[i]);
        i += 1;
    }
}

/// Lemma: element-wise [`Eq::equiv`] on the first `m` elements of fixed arrays is symmetric.
pub lemma fixed_equiv_sym<T: Eq, const N: usize>(a: &[T; N], b: &[T; N], m: usize)
    requires m <= N && forall k in 0..m { T::equiv(&a[k], &b[k]) }
    ensures forall k in 0..m { T::equiv(&b[k], &a[k]) }
{
    let mut i: usize = 0;
    while i < m
        invariant i <= m && forall k in 0..i { T::equiv(&b[k], &a[k]) }
        decreases m - i
    {
        T::equiv_sym(&a[i], &b[i]);
        i += 1;
    }
}

/// Lemma: element-wise [`Eq::equiv`] on the first `m` elements of fixed arrays is transitive.
pub lemma fixed_equiv_trans<T: Eq, const N: usize>(a: &[T; N], b: &[T; N], c: &[T; N], m: usize)
    requires m <= N && forall k in 0..m { T::equiv(&a[k], &b[k]) } && forall k in 0..m { T::equiv(&b[k], &c[k]) }
    ensures forall k in 0..m { T::equiv(&a[k], &c[k]) }
{
    let mut i: usize = 0;
    while i < m
        invariant i <= m && forall k in 0..i { T::equiv(&a[k], &c[k]) }
        decreases m - i
    {
        T::equiv_trans(&a[i], &b[i], &c[i]);
        i += 1;
    }
}

/// Prover model of `acc` followed by the hash chunks of the first `n` elements of fixed array `d`.
pub spec fn fixed_chunks<T: Hash, const N: usize>(acc: Seq<Seq<u8>>, d: &[T; N], n: int) Seq<Seq<u8>>
    requires 0 <= n && n <= N as int
    decreases n
{
    return if n == 0 {
        acc
    } else {
        fixed_chunks(acc, d, n - 1).concat(d[(n - 1) as usize].hash_chunks())
    };
}

/// Lemma: equivalent fixed-array prefixes produce identical [`fixed_chunks`].
pub lemma fixed_chunks_equiv<T: Hash, const N: usize>(acc: Seq<Seq<u8>>, a: &[T; N], b: &[T; N], m: usize, n: int)
    requires 0 <= n && n <= m as int && m <= N && forall k in 0..m { T::equiv(&a[k], &b[k]) }
    ensures fixed_chunks(acc, a, n) == fixed_chunks(acc, b, n)
    decreases n
{
    if n > 0 {
        fixed_chunks_equiv(acc, a, b, m, n - 1);
        T::hash_equiv(&a[(n - 1) as usize], &b[(n - 1) as usize]);
    }
}

/// Prover model of `acc` followed by the hash chunks of the first `n` elements of `s`.
pub spec fn chunks_of<T: Hash>(acc: Seq<Seq<u8>>, s: Seq<T>, n: int) Seq<Seq<u8>>
    requires 0 <= n && n <= s.len()
    decreases n
{
    return if n == 0 {
        acc
    } else {
        chunks_of(acc, s, n - 1).concat(s[n - 1].hash_chunks())
    };
}

/// Lemma: element-wise equivalent sequences produce identical [`chunks_of`].
pub lemma chunks_of_equiv<T: Hash>(acc: Seq<Seq<u8>>, s: Seq<T>, t: Seq<T>, n: int)
    requires seq_equiv(s, t) && 0 <= n && n <= s.len()
    ensures chunks_of(acc, s, n) == chunks_of(acc, t, n)
    decreases n
{
    if n > 0 {
        chunks_of_equiv(acc, s, t, n - 1);
        T::hash_equiv(&s[n - 1], &t[n - 1]);
    }
}

/// Copyable hash strategy mapping any [`Hash`] key to a 64-bit digest (parameterizes [`Map`] and [`Set`]).
pub interface BuildHasher: Copy {
    /// Prover model of the 64-bit hash digest as a pure function of written chunks.
    spec fn hashed(self: &Self, chunks: Seq<Seq<u8>>) u64;

    /// Hash `key` into a 64-bit digest.
    fn hash_one<K: Hash>(self: &Self, key: &K) u64
        ensures |r| r == self.hashed(key.hash_chunks());
}

/// Hashable key compatible with [`Eq`]: equivalent values must feed identical byte chunks to [`Hasher`].
///
/// Defaults to structural reflection; types defining a custom [`Eq::eq`] must also define [`Hash::hash_into`].
/// Types containing [`UnsafeCell`] cannot conform.
pub interface Hash: Eq {
    /// Prover model of the byte chunks written by [`Hash::hash_into`].
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return reflect_hash_chunks(self);
    }

    /// Feed `self`'s hash representation into `h`.
    fn hash_into<H: Hasher>(self: &Self, h: &mut H)
        ensures *h == after_all(&old(*h), self.hash_chunks())
    {
        static_assert(type_info::<Self>().method("eq").is_none(), "a type that defines its own 'eq' must define 'hash_into'");
        reflect_any_hash_into(self, h);
    }

    /// Proof that [`Eq::equiv`] values produce identical [`Hash::hash_chunks`].
    lemma hash_equiv(a: &Self, b: &Self)
        requires Self::equiv(a, b)
        ensures a.hash_chunks() == b.hash_chunks()
    {
        reflect_hash_equiv(a, b);
    }
}

/// Borrowed-key equivalence for heterogeneous lookups (`get_by`, `contains_key_by`, `remove_by`).
///
/// Conformances used in hash tables must produce identical hash streams to matching `K` keys.
pub interface Equivalent<K> {
    /// Return true if borrowed key `self` matches stored key `key`.
    fn equivalent(self: &Self, key: &K) bool;
}

extend<T: Eq> T as Equivalent<T> {
    pub fn equivalent(self: &T, key: &T) bool {
        return self.eq(key);
    }
}

extern "C" {
    @trusted
    fn malloc(size: usize) *mut void
        requires size != 0
        ensures |r| r == null || (r as usize & MALLOC_ALIGN - 1) == 0;
    @trusted
    fn realloc(ptr: *mut void, size: usize) *mut void
        requires size != 0
        ensures |r| r == null || (r as usize & MALLOC_ALIGN - 1) == 0;
    @noreturn
    fn abort() void;
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

/// Layout-aware heap allocator carried by value inside owning containers (`Box`, `Vector`, `Map`, `String`).
///
/// Safety: `realloc` and `dealloc` require the exact `(ptr, size, align)` layout originally obtained from this allocator.
pub interface Allocator: Copy {
    /// Prover predicate stating `ptr` is a live block of `(size, align)` owned by this allocator.
    spec fn owns(ptr: *mut void, size: usize, align: usize) bool;
    /// Allocate a non-null block of `size` bytes aligned to power-of-two `align` (`size <= isize::MAX`), aborting on OOM.
    ///
    /// Safety: `size <= isize::MAX` and `align` is a nonzero power of two.
    unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void
        requires size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        ensures |r| r != null && (r as usize & align - 1) == 0 && Self::owns(r, size, align);
    /// Resize block `ptr` from `old_size` to `new_size` preserving `align`, aborting on OOM.
    ///
    /// Safety: `ptr` is null with `old_size == 0` or was allocated by `self` with `(old_size, align)`; `new_size <= isize::MAX`.
    unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void
        requires new_size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0 && (ptr == null && old_size == 0 || Self::owns(
            ptr,
            old_size,
            align,
        ))
        ensures |r| r != null && (r as usize & align - 1) == 0 && Self::owns(r, new_size, align);
    /// Release block `ptr` of `(size, align)` back to `self` (no-op if `ptr == null && size == 0`).
    ///
    /// Safety: `ptr` is null with `size == 0` or was allocated by `self` with `(size, align)`.
    unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize) void
        requires ptr == null && size == 0 || Self::owns(ptr, size, align);
}

/// Prover predicate asserting entry point `f`'s preconditions hold for argument `x`.
@trusted
pub spec fn pre_of<R>(f: fn(*mut void) R, x: *mut void) bool;

/// Prover predicate asserting entry point `f`'s preconditions hold for any argument.
@trusted
pub spec fn pre_any<R>(f: fn(*mut void) R) bool;

/// Prover linear resource representing `n` units of reference counter `k` on block `p`.
@trusted
pub spec fn rc_share(p: *mut void, k: usize, n: usize) bool;

/// Prover ghost count of units currently held for reference counter `k` on block `p`.
@trusted
pub spec fn rc_units(p: *mut void, k: usize) int;

/// Prover predicate stating `p` is an array of `n` `T` values owned by allocator `A` (or empty/zero-sized).
pub spec fn owns_array<T, A: Allocator>(p: *mut T, n: usize) bool {
    return sizeof(T) == 0 || p == null && n == 0 || n as int <= isize::MAX as int / sizeof(T) as int && A::owns(
        p,
        array_bytes::<T>(n),
        alignof(T),
    );
}

/// Compute `n * sizeof(T)` as a valid allocation byte count.
///
/// Panics: `sizeof(T) != 0` and `n * sizeof(T) > isize::MAX`.
pub const fn array_bytes<T>(n: usize) usize
    panics if sizeof(T) != 0 && n as int > isize::MAX as int / sizeof(T) as int
    ensures |r| r as int == n as int * sizeof(T) as int && r as int <= isize::MAX as int
{
    if sizeof(T) != 0 && n > isize::MAX as usize / sizeof(T) {
        panic("array_bytes: more than isize::MAX bytes");
    }
    return n * sizeof(T);
}

/// Validate `n` as a single allocation byte size not exceeding `isize::MAX`.
///
/// Panics: `n > isize::MAX`.
pub const fn alloc_size(n: usize) usize
    panics if n as int > isize::MAX as int
    ensures |r| r == n && r as int <= isize::MAX as int
{
    if n > isize::MAX as usize {
        panic("alloc_size: more than isize::MAX bytes");
    }
    return n;
}

extern "C" {
    @trusted
    fn sc_lk_malloc_idx(size: usize, idx: usize) *mut void
        requires size != 0 && size <= 1024 && idx == size + 15 >> 4
        ensures |r| r == null || (r as usize & MALLOC_ALIGN - 1) == 0;
    @trusted
    fn sc_lk_aligned_alloc(size: usize, align: usize) *mut void
        requires size != 0 && align >= sizeof(usize) && (align & align - 1) == 0
        ensures |r| r == null || (r as usize & align - 1) == 0;
    fn sc_lk_aligned_free(ptr: *mut void) void;
    fn sc_lk_free_sized(ptr: *mut void, size: usize) void;
    fn sc_lk_trim() void;
    fn sc_lk_decommit_tail(ptr: *mut void, keep_bytes: usize, cap_bytes: usize) void;
}

// Minimum alignment guaranteed by platform `malloc` (16 on 64-bit, 8 on wasm32).
const MALLOC_ALIGN: usize = 2 * sizeof(usize);

// Explicit `@derive(Copy)` is required by the bootstrap compiler for `T: Copy` bound checking.
/// Zero-sized default allocator backed by the runtime/C heap, aborting on out-of-memory.
///
/// Alignments up to `2 * sizeof(usize)` use the fast slab/malloc path; larger alignments use
/// platform aligned allocation and require passing the same `align` to `realloc` and `dealloc`.
@derive(Copy)
pub struct Global {}

extend Global as Allocator {
    pub spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return ptr != null && align != 0 && (ptr as usize & align - 1) == 0;
    }

    @always_inline
    pub unsafe const fn alloc(self: &mut Global, size: usize, align: usize) *mut void {
        // C `malloc(0)` may return null; request 1 byte so `alloc` never returns null.
        let n = if size == 0 {
            1
        } else {
            size
        };
        let p = if align > MALLOC_ALIGN {
            sc_lk_aligned_alloc(n, align)
        } else if n <= 1024 {
            sc_lk_malloc_idx(n, n + 15 >> 4)
        } else {
            malloc(n)
        };
        if p == null {
            abort();
        }
        return p;
    }
    @always_inline
    pub unsafe const fn realloc(self: &mut Global, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        if align > MALLOC_ALIGN {
            // `realloc` does not preserve over-alignment; allocate a fresh aligned block and copy.
            let p = self.alloc(new_size, align);
            if ptr != null {
                let n = if old_size < new_size {
                    old_size
                } else {
                    new_size
                };
                memcpy(p, ptr, n);
                sc_lk_aligned_free(ptr);
            }
            return p;
        }
        // C23 leaves `realloc(p, 0)` undefined; clamp to 1 byte.
        let n = if new_size == 0 {
            1
        } else {
            new_size
        };
        let p = realloc(ptr, n);
        if p == null {
            abort();
        }
        return p;
    }
    @always_inline
    pub unsafe const fn dealloc(self: &mut Global, ptr: *mut void, size: usize, align: usize) {
        if align > MALLOC_ALIGN {
            sc_lk_aligned_free(ptr);
            return;
        }
        sc_lk_free_sized(ptr, size);
    }
}

extend Global {
    /// Release idle allocator slabs (and glibc free pages on Linux) back to the operating system.
    pub fn trim() {
        heap_trim();
    }

    /// Decommit unused physical tail pages `[keep_bytes..cap_bytes)` of a [`Global`] allocation back to the OS.
    ///
    /// Note: no-op for blocks `<= 64 KiB` or when `keep_bytes >= cap_bytes`; tail bytes become undefined until rewritten.
    pub fn decommit_tail(ptr: *mut void, keep_bytes: usize, cap_bytes: usize) {
        unsafe sc_lk_decommit_tail(ptr, keep_bytes, cap_bytes);
    }
}

@platform(linux)
extern "C" "malloc.h" {
    fn malloc_trim(pad: usize) i32;
}

@platform(linux)
fn heap_trim() {
    unsafe sc_lk_trim();
    let _ = unsafe malloc_trim(0);
}

@platform(macos | ios | windows | android)
fn heap_trim() {
    unsafe sc_lk_trim();
}

@platform(wasm)
fn heap_trim() {}

extend Global as Default {
    pub const fn default() Global {
        return Global {};
    }
}

/// Human-readable string formatting; defaults to structural reflection via `reflect_any_string`.
pub interface Format {
    /// Format `self` into an owned [`String`].
    fn fmt(self: &Self) String {
        return reflect_any_string(self);
    }

    /// Append the formatted representation of `self` directly into `out`.
    fn fmt_into(self: &Self, out: &mut String) {
        let r = self.fmt();
        out.push_str(&r);
    }
}

/// Byte sink (files, buffers, sockets); returns `Ok(n)` for a transfer of `n >= 1` bytes, retrying EINTR internally.
pub interface Writer {
    /// Write bytes from `bytes`, returning the number of bytes accepted or an [`IoError`].
    fn write(self: &mut Self, bytes: []u8) Result<usize, IoError>;
}

/// Byte source (files, buffers, sockets); `Ok(0)` indicates EOF or an empty `buf`.
pub interface Reader {
    /// Read bytes into `buf`, returning the number of bytes read or an [`IoError`].
    fn read(self: &mut Self, buf: []mut u8) Result<usize, IoError>;
}

/// Stateful sequence producing values one at a time until [`None`].
pub interface Iterator<T> {
    /// Advance the iterator and return the next element, or [`None`] when exhausted.
    fn next(self: &mut Self) Option<T>;

    /// Return `(lower, upper)` bounds on remaining element count (`upper == None` when unbounded).
    fn size_hint(self: &Self) (usize, Option<usize>) {
        return (0, Option::<usize>::None);
    }

    /// Skip the next `n` elements, returning true if all `n` were skipped or false if exhausted early.
    fn advance_by(self: &mut Self, n: usize) bool {
        let mut k: usize = 0;
        while k < n {
            if self.next().is_none() {
                return false;
            }
            k = k + 1;
        }
        return true;
    }

    /// Reduce all remaining elements left-to-right into a single accumulator starting from `init`.
    fn fold<A, F: fn(A, T) A>(self: &mut Self, init: A, f: F) A {
        let mut acc = init;
        loop {
            switch self.next() {
                Some(x) => {
                    acc = f(acc, x);
                },
                None => {
                    break;
                },
            }
        }
        return acc;
    }

    /// Call `f` on every remaining element in order.
    fn for_each<F: fn(T) void>(self: &mut Self, f: F) {
        loop {
            switch self.next() {
                Some(x) => {
                    f(x);
                },
                None => {
                    break;
                },
            }
        }
    }
}

/// Iterator that can also yield elements from the back until both ends meet.
pub interface DoubleEndedIterator<T>: Iterator<T> {
    /// Advance from the back and return the last remaining element, or [`None`] when exhausted.
    fn next_back(self: &mut Self) Option<T>;

    /// Skip the last `n` elements from the back, returning true if all `n` were skipped or false if exhausted early.
    fn advance_back_by(self: &mut Self, n: usize) bool {
        let mut k: usize = 0;
        while k < n {
            if self.next_back().is_none() {
                return false;
            }
            k = k + 1;
        }
        return true;
    }
}

/// Fallible conversion from `T` into `Self`; automatically supplies the mirror [`TryInto`].
pub interface TryFrom<T> {
    /// Error type returned when conversion fails.
    type Error;
    /// Attempt to convert `value` into `Self`.
    fn try_from(value: T) Result<Self, Self::Error>;
}
/// Fallible conversion from `Self` into `T`; blanket-provided by implementing [`TryFrom`].
pub interface TryInto<T> {
    /// Error type returned when conversion fails.
    type Error;
    /// Attempt to consume `self` and convert it into `T`.
    fn try_into(self: Self) Result<T, Self::Error>;
}

/// Type exposing a contiguous borrowed [`str`] view for implicit `&T -> str` argument coercion.
pub interface AsStr {
    /// Borrow `self` as a [`str`].
    fn as_str(self: &Self) str;
}

/// Type exposing a contiguous read-only `[]T` view for implicit `&T -> []T` argument coercion.
pub interface AsSlice<T> {
    /// Borrow `self` as a read-only slice `[]T`.
    fn as_slice(self: &Self) []T;
}

/// Type exposing a contiguous writable `[]mut T` view for implicit `&mut T -> []mut T` coercion.
pub interface AsSliceMut<T>: AsSlice<T> {
    /// Mutably borrow `self` as a writable slice `[]mut T`.
    fn as_mut_slice(self: &mut Self) []mut T;
}

/// Read-only indexing (`obj[i]`) and range slicing (`obj[lo..hi]`) yielding `&T` and sub-view `S`.
pub interface Index<T, S> {
    /// Borrow the element at index `i`.
    fn index(self: &Self, i: usize) &T;
    /// Return a read-only sub-view covering range `r`.
    fn index_range(self: &Self, r: Range<usize>) S;
}

/// Mutable indexing (`obj[i] = v`) and mutable range slicing (`&mut obj[lo..hi]`) yielding `&mut T` and `S`.
pub interface IndexMut<T, S> {
    /// Mutably borrow the element at index `i`.
    fn index_mut(self: &mut Self, i: usize) &mut T;
    /// Return a writable sub-view covering range `r`.
    fn index_range_mut(self: &mut Self, r: Range<usize>) S;
}

/// Type with a runtime element count.
pub interface Len {
    /// Return the number of elements in `self`.
    fn len(self: &Self) usize;
}

/// Indexed sequence combining [`Index`] and [`Len`] to enable slice pattern matching; blanket-implemented.
pub interface SeqIndex<T, S>: Index<T, S> + Len {}

extend<T, S, C: Index<T, S> + Len> C as SeqIndex<T, S> {}

/// Custom pattern-matching projection evaluated once per `switch`/`if let`/`while let`/`matches`.
pub interface MatchView {
    /// Projected type matched by patterns.
    type View;
    /// Project `self` into a value of `Self::View` for pattern matching.
    fn view(self: &Self) Self::View;
}

/// Construct a struct or tuple with every field initialized via its own [`Default::default`].
///
/// Panics: `T` is an enum or union.
pub fn reflect_default<T>() T {
    if type_info::<T>().kind == TypeTag::Enum || type_info::<T>().kind == TypeTag::Union {
        panic("a derived 'default' covers structs and tuples; write it by hand for an enum or union");
    }
    let mut out = Uninit::<T> { none: 0 };
    inline for f in fields(&mut unsafe out.value) {
        reflect_default_field(&mut f.value);
    }
    return unsafe out.value;
}

// Raw store initializes a field inside `Uninit` without dropping uninitialized bytes.
fn reflect_default_field<V: Default>(dst: &mut V) {
    let p = dst as *mut V;
    unsafe *p = V::default();
}
