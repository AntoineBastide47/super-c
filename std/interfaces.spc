// Every standard interface: RAII (`Free`), the thread markers, the operator overloads, conversion, and the
// type-coupled ones further down (Format, Writer, Iterator, TryFrom/TryInto, Index/IndexMut) whose method
// shapes mention String / Option / Result / Range / slices. Part of the auto-imported prelude, so all these
// names resolve unqualified everywhere.
//
// An interface has no C representation, so this module emits no struct body and no call that needs
// another module's DEFINITIONS: only its names, which arrive as forward declarations. The emitted
// header includes `super_rt.h` and nothing else, whatever a signature here mentions.

import std::spec::seq as *;

/// A type that owns resources and must run cleanup when it goes out of scope. `free` is run automatically
/// at scope exit (move/defer RAII, spec 7.7) for a value that was not moved out; it may also be called
/// explicitly, which consumes the value (a later use is a use-after-free).
pub interface Free {
    fn free(self: &mut Self);
}

/// Marker: a `Send` type may have its OWNERSHIP moved to another thread. Conformance is STRUCTURAL and
/// automatic: a type is `Send` when every part of it is (scalars and `str` are; a raw pointer is not, so
/// nothing transitively holding one is either). Write an explicit `extend T as Send {}` only to override
/// that for a type whose raw pointer is in fact safe to transfer (e.g. `Arc`): an unchecked assertion.
pub interface Send {}

/// Marker: a `Sync` type may be SHARED between threads by reference (`&T` crosses thread boundaries).
/// Structural and automatic on the same rules as `Send`; override with an explicit `extend T as Sync {}`.
pub interface Sync {}

/// Marker: all-zero bytes are a valid, empty value of the type whatever its private fields hold, so a
/// struct literal that omits a field of the type zero-fills it (each field's own type must still be
/// valid as zero). Nothing verifies the claim: it is asserted with `unsafe extend T as Zeroable {}`.
/// std's containers assert it (`str`, `String`, `Vector`, `Array`, `Map`, `Set`, `UnsafeCell`); `Slice` and
/// `SliceMut` need no assertion, their fields are public.
pub interface Zeroable {}

/// Marker: a `Copy` value is duplicated by a plain bitwise copy, so a use of it never moves it. Conformance
/// is STRUCTURAL and automatic: scalars, `str`, raw pointers, shared references, `fn` pointers, and arrays,
/// slices, tuples and non-`Free` aggregates whose members are all `Copy`. An owning value (`Free`, an
/// owning closure, `Box<dyn I>`), a `&mut T` and a `[]mut T` are never `Copy`. Inside a generic body a type parameter
/// is `Copy` only when its bounds say so (`T: Copy`, or a bound whose superinterfaces include `Copy`);
/// otherwise its values move and drop like any owning value. An explicit `extend T as Copy {}` is accepted
/// only where the structural rule already holds.
pub interface Copy {}

/// Marker: a function pointer type (`fn(A) R`). Conformance is STRUCTURAL: a closure or any other type
/// never is. A value of a type parameter `F: FnPtr` casts to `usize` (its address), and `unsafe` back
/// from one (`u as F`), as a `fn(A) R` value does.
pub interface FnPtr: Copy {}

/// A SIMD lane type (`Simd<T, N>`): `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, `f32` or
/// `f64`. Only `std` implements it.
pub interface SimdElement: Copy {}

/// An integer lane type: `i8` to `i64` and `u8` to `u64`. Only `std` implements it.
pub interface SimdInt: SimdElement {
    /// The unsigned lane type of the same width.
    type Unsigned;
}

/// A lane type with a sign: `i8` to `i64`, `f32` and `f64`. Only `std` implements it.
pub interface SimdSigned: SimdElement {}

/// A float lane type: `f32` or `f64`. Only `std` implements it.
pub interface SimdFloat: SimdSigned {
    /// The unsigned integer lane type of the same width: the type of the bits.
    type Bits;
}

/// Arithmetic operator overloading: `a + b` dispatches to `a.add(&b)`, and likewise `-`/`*`/`/`/`%` to
/// sub/mul/div/rem. A type need not name these interfaces: a bare method of the right name is enough;
/// but conforming documents the intent and is what a generic bound can require.
///
/// Neither side is pinned to Self. `Rhs` defaults to Self, which is the common case, so `as Add` means
/// `as Add<Self>`. `Output` is ASSOCIATED rather than a second parameter, because a type has one result
/// for a given right operand: that is what makes `a * b` unambiguous. So a matrix multiplies a vector
/// into a vector, and says so: `extend Mat as Mul<Vec3> { type Output = Vec3; .. }`.
pub interface Add<Rhs = Self> {
    type Output;
    fn add(self: &Self, other: &Rhs) Self::Output;
}
/// `a - b`.
pub interface Sub<Rhs = Self> {
    type Output;
    fn sub(self: &Self, other: &Rhs) Self::Output;
}
/// `a * b`.
pub interface Mul<Rhs = Self> {
    type Output;
    fn mul(self: &Self, other: &Rhs) Self::Output;
}
/// `a / b`.
pub interface Div<Rhs = Self> {
    type Output;
    fn div(self: &Self, other: &Rhs) Self::Output;
}
/// `a % b`.
pub interface Rem<Rhs = Self> {
    type Output;
    fn rem(self: &Self, other: &Rhs) Self::Output;
}
/// `-a` dispatches to `a.neg()`.
pub interface Neg {
    type Output;
    fn neg(self: &Self) Self::Output;
}

/// Bitwise operator overloading, on the same rule as the arithmetic ones: `a & b` dispatches to
/// `a.bit_and(&b)`, `|`/`^` to bit_or/bit_xor, and unary `~a` to `a.bit_not()`.
pub interface BitAnd<Rhs = Self> {
    type Output;
    fn bit_and(self: &Self, other: &Rhs) Self::Output;
}
/// `a | b`.
pub interface BitOr<Rhs = Self> {
    type Output;
    fn bit_or(self: &Self, other: &Rhs) Self::Output;
}
/// `a ^ b`.
pub interface BitXor<Rhs = Self> {
    type Output;
    fn bit_xor(self: &Self, other: &Rhs) Self::Output;
}
/// `~a`.
pub interface BitNot {
    type Output;
    fn bit_not(self: &Self) Self::Output;
}

/// Shifts: `a << n` dispatches to `a.shl(n)` and `a >> n` to `a.shr(n)`. `Rhs` defaults to a COUNT rather
/// than to Self: shifting by a value of the shifted type is meaningless once the type is wider than a
/// machine word, and the built-in integers take a count too. It is still a parameter, so a type that
/// wants to be shifted by something else may say so.
pub interface Shl<Rhs = usize> {
    type Output;
    fn shl(self: &Self, amount: Rhs) Self::Output;
}
/// `a >> amount`.
pub interface Shr<Rhs = usize> {
    type Output;
    fn shr(self: &Self, amount: Rhs) Self::Output;
}

/// A canonical "zero" / empty value, constructible without arguments. `default` DEFAULTS to a value
/// with every field defaulted through its own `Default`, so a bare `extend T as Default {}` derives
/// it for a struct or tuple (an enum or union must implement it by hand); implement to override.
pub interface Default {
    fn default() Self {
        return reflect_default::<Self>();
    }
}

/// An explicit deep copy. (Plain assignment is a shallow, bitwise copy; `clone` is for types that own a
/// heap allocation and need a fresh one.) `clone` DEFAULTS to a field-by-field deep copy through each
/// field's own `Clone`, so a bare `extend T as Clone {}` derives it for a struct or tuple (an enum or
/// union must implement it by hand); implement to override.
pub interface Clone {
    /// A copy equivalent to `self` where the type has `Eq` (`clone_keeps`).
    fn clone(self: &Self) Self
        ensures |r| clone_keeps(self, &r)
    {
        return reflect_clone(self);
    }
}

/// Smart-pointer dereference: a wrapper that transparently exposes its pointee. A method not found on the
/// wrapper itself is looked up through `deref` (up to 8 hops, cycle-checked; the wrapper's own methods
/// always win); calling a `&mut self` method through the chain instead goes through `deref_mut` at every
/// hop, which also requires the original binding to be `mut`. Field access never derefs: go through the
/// wrapper's accessors explicitly.
pub interface Deref<Target> {
    fn deref(self: &Self) &Target;
}
/// Mutable auto-deref: `*x` and `x.field` on a `&mut` smart pointer.
pub interface DerefMut<Target> {
    fn deref_mut(self: &mut Self) &mut Target;
}

/// Infallible value conversion. `From` is the one a type implements; `Into` is its compiler-provided mirror
/// (`x.into()` -> `Target::from(x)`), so implementing `From` gives `.into()` for free. (The fallible pair is
/// `TryFrom`/`TryInto`, further down.)
pub interface From<T> {
    fn from(value: T) Self;
}
/// Infallible conversion by value; blanket-provided from `From`.
pub interface Into<T> {
    fn into(self: Self) T;
}

/// Equality: `eq` decides `equiv`, an equivalence (reflexive, symmetric and transitive: the lemmas
/// `equiv_refl`, `equiv_sym` and `equiv_trans`, which each conformance proves). Both DEFAULT to the
/// derived equality, field-wise (or the active variant and its payloads), a built-in value's identity
/// (`reflect_equiv`), so a bare `extend T as Eq {}` derives it. A conformance that writes its own `eq`
/// with another meaning defines `equiv` too, and then the lemmas.
pub interface Eq {
    /// The equivalence `eq` decides.
    spec fn equiv(self: &Self, other: &Self) bool {
        return reflect_equiv(self, other);
    }

    fn eq(self: &Self, other: &Self) bool
        ensures |r| r == Self::equiv(self, other)
    {
        return reflect_any_eq(self, other);
    }

    fn ne(self: &Self, other: &Self) bool
        ensures |r| r == !Self::equiv(self, other)
    {
        return !self.eq(other);
    }

    lemma equiv_refl(a: &Self)
        ensures Self::equiv(a, a)
    {
        reflect_equiv_refl(a);
    }

    lemma equiv_sym(a: &Self, b: &Self)
        requires Self::equiv(a, b)
        ensures Self::equiv(b, a)
    {
        reflect_equiv_sym(a, b);
    }

    lemma equiv_trans(a: &Self, b: &Self, c: &Self)
        requires Self::equiv(a, b) && Self::equiv(b, c)
        ensures Self::equiv(a, c)
    {
        reflect_equiv_trans(a, b, c);
    }
}

/// Total ordering: `cmp` decides `less`, a strict order whose incomparable values are the `Eq`
/// equivalent ones. `cmp` returns a negative value when `self` is less than `other`, zero when they are
/// equivalent, positive when `other` is less: the lemmas `less_irrefl`, `less_trans`, `less_total` and
/// `less_equiv`, which each conformance proves, make it one. Both DEFAULT to the derived order,
/// lexicographic over the fields (or the active variant's index, then its payloads), a built-in value's
/// numeric order (`reflect_less`), so a bare `extend T as Ord {}` derives it. A conformance that writes
/// its own `cmp` with another meaning defines `less` too, and then the lemmas.
pub interface Ord: Eq {
    /// The strict order `cmp` decides.
    spec fn less(self: &Self, other: &Self) bool {
        return reflect_less(self, other);
    }

    fn cmp(self: &Self, other: &Self) i32
        ensures |r| r < 0 == Self::less(self, other) && r > 0 == Self::less(other, self)
        ensures |r| r == 0 == Self::equiv(self, other)
    {
        return reflect_any_cmp(self, other);
    }

    lemma less_irrefl(a: &Self)
        ensures !Self::less(a, a)
    {
        reflect_less_irrefl(a);
    }

    lemma less_trans(a: &Self, b: &Self, c: &Self)
        requires Self::less(a, b) && Self::less(b, c)
        ensures Self::less(a, c)
    {
        reflect_less_trans(a, b, c);
    }

    lemma less_total(a: &Self, b: &Self)
        ensures Self::less(a, b) || Self::equiv(a, b) || Self::less(b, a)
    {
        reflect_less_total(a, b);
    }

    lemma less_equiv(a: &Self, b: &Self, c: &Self)
        requires Self::equiv(a, b)
        ensures Self::less(a, c) == Self::less(b, c) && Self::less(c, a) == Self::less(c, b)
    {
        reflect_less_equiv(a, b, c);
    }
}

/// A sink that reduces a byte stream to a 64-bit digest: what a keyed hash builder feeds a key into
/// (`Hash::hash_into`). `write_u8` and `write_u64` are `write` of the value's little-endian bytes; a
/// hasher may override them with a faster path that keeps that meaning.
///
/// The proofs read a hasher's state as a value: `after` is the state `write` leaves, so equal states fed
/// equal chunks reach equal states and `finish` alike. Whether a write in two chunks equals one in their
/// concatenation is the hasher's own matter: a value's hash is the sequence of chunks it writes
/// (`Hash::hash_chunks`, `after_all`).
pub interface Hasher {
    /// The state `write(bytes)` leaves from this one.
    spec fn after(self: &Self, bytes: Seq<u8>) Self;

    fn write(self: &mut Self, bytes: []u8)
        ensures *self == old(*self).after(bytes.view());
    fn finish(self: &Self) u64;

    fn write_u8(self: &mut Self, v: u8)
        ensures *self == old(*self).after(Seq::<u8>::empty().push(v))
    {
        let b: [u8; 1] = [v];
        let s: []u8 = b;
        assert s.view() == Seq::<u8>::empty().push(v) by {};
        self.write(s);
    }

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

/// The state writing each of `chunks` in order leaves from `h`.
pub spec fn after_all<H: Hasher>(h: &H, chunks: Seq<Seq<u8>>) H
    decreases chunks.len()
{
    return if chunks.len() == 0 {
        *h
    } else {
        after_all(h, chunks.take(chunks.len() - 1)).after(chunks[chunks.len() - 1])
    };
}

/// Writing the chunks `a`, then `b`, is writing their concatenation: `m` is the state after `a`.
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

// Writing no chunk leaves the state.
lemma after_none<H: Hasher>(h: &H)
    ensures after_all(h, Seq::<Seq<u8>>::empty()) == *h
{}

/// Writing the chunks `cs`, then `c`, is `after` of `c` from the state after `cs`.
pub lemma after_push<H: Hasher>(h: &H, cs: Seq<Seq<u8>>, c: Seq<u8>)
    ensures after_all(h, cs.push(c)) == after_all(h, cs).after(c)
{
    assert cs.push(c).take(cs.len()) == cs && cs.push(c)[cs.len()] == c by {};
}

/// Writing one chunk is `after` of it.
pub lemma after_one<H: Hasher>(h: &H, c: Seq<u8>)
    ensures after_all(h, Seq::<Seq<u8>>::empty().push(c)) == h.after(c)
{
    after_none(h);
    assert Seq::<Seq<u8>>::empty().push(c).take(0) == Seq::<Seq<u8>>::empty() && Seq::<Seq<u8>>::empty().push(c)[0] == c by {};
}

/// The single chunk that `Hasher::write_u64` writes.
pub spec fn chunk_u64(v: u64) Seq<Seq<u8>> {
    return Seq::<Seq<u8>>::empty().push(le_u64(v));
}

/// The single chunk that `Hasher::write_u8` writes.
pub spec fn chunk_u8(v: u8) Seq<Seq<u8>> {
    return Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(v));
}

/// Element-wise equivalence of the first `m` elements of a fixed array is reflexive.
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

/// Element-wise equivalence of the first `m` elements of fixed arrays is symmetric.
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

/// Element-wise equivalence of the first `m` elements of fixed arrays is transitive.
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

/// The chunks `acc`, then each of the first `n` elements of fixed array `d` writes, in order.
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

/// Fixed arrays equivalent below `m` write equal chunks below `n` after equal ones.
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

/// The chunks `acc`, then each of the first `n` values of `s` writes, in order: what a container's
/// `hash_into` writes after its header.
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

/// Equivalent sequences (`seq_equiv`) write equal chunks after equal ones.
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

/// How a hash table turns a key into the 64-bit hash it indexes by: `Map` and `Set` take one as their
/// last type parameter. `Copy`, as an allocator is: a table's clone copies it. The prelude's
/// `DefaultHash` is unkeyed and deterministic; `std::hash::keyed` has a keyed one for keys that come from
/// untrusted input.
pub interface BuildHasher: Copy {
    /// The hash of a key whose `hash_into` writes `chunks`: a function of the chunks alone, so equivalent keys
    /// (`Hash::hash_equiv`) hash alike.
    spec fn hashed(self: &Self, chunks: Seq<Seq<u8>>) u64;

    fn hash_one<K: Hash>(self: &Self, key: &K) u64
        ensures |r| r == self.hashed(key.hash_chunks());
}

/// A value a hash table can key by: `hash_into` feeds it into a `Hasher`, so the hasher sees the input
/// itself (a keyed hasher keeps its protection). `hash_chunks` is what it writes, in order, and
/// equivalent values (per `Eq`) write equal chunks (`hash_equiv`, which each conformance proves).
/// `hash_chunks`, `hash_into` and `hash_equiv` DEFAULT to the fields' (or the active variant's tag and
/// payloads') own, in declaration order, so a bare `extend T as Hash {}` derives them (see `@derive`).
/// The default is consistent only with the default (field-wise) `Eq`: a type that writes its own `eq`
/// must write `hash_chunks`, `hash_into` and `hash_equiv` too, and a build that hashes such a type through
/// the default stops with a static assertion. A type that may hold an `UnsafeCell` (`Cell`, `RefCell`,
/// atomics, locks) cannot conform: a key that changes in place loses its slot. `hash(&v)` is the
/// prelude's 64-bit hash of a value.
pub interface Hash: Eq {
    /// The chunks `hash_into` writes, in order.
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return reflect_hash_chunks(self);
    }

    fn hash_into<H: Hasher>(self: &Self, h: &mut H)
        ensures *h == after_all(&old(*h), self.hash_chunks())
    {
        static_assert(type_info::<Self>().method("eq").is_none(), "a type that defines its own 'eq' must define 'hash_into'");
        reflect_any_hash_into(self, h);
    }

    /// Equivalent values write equal chunks.
    lemma hash_equiv(a: &Self, b: &Self)
        requires Self::equiv(a, b)
        ensures a.hash_chunks() == b.hash_chunks()
    {
        reflect_hash_equiv(a, b);
    }
}

/// Borrowed-key equivalence for `Map`, `Set`, and `SmallMap` lookups (`get_by`, `contains_key_by`,
/// `remove_by`, etc.): allows querying with a borrowed key `Q` (such as `str` for `String` or `[]T`
/// for `Vector<T>`) without allocating an owned `K`. Every conformance used with `Hash` tables must
/// guarantee that whenever `q.equivalent(k)` holds, `q` and `k` produce identical hash streams and
/// `q.equivalent(a) && a == b` implies `q.equivalent(b)`.
pub interface Equivalent<K> {
    /// True when `self` matches stored key `key`.
    fn equivalent(self: &Self, key: &K) bool;
}

extend<T: Eq> T as Equivalent<T> {
    pub fn equivalent(self: &T, key: &T) bool {
        return self.eq(key);
    }
}

// The C library's promises, which no proof checks: `malloc` and `realloc` give null or a block of
// `size` bytes (C17 7.22.3), aligned for any fundamental type (at least `MALLOC_ALIGN`); a size of 0 may
// give null.
extern "C" {
    @trusted
    fn malloc(size: usize) *mut void
        requires size != 0
        ensures |r| r == null || (r as usize & MALLOC_ALIGN - 1) == 0;
    @trusted
    fn realloc(ptr: *mut void, size: usize) *mut void
        requires size != 0
        ensures |r| r == null || (r as usize & MALLOC_ALIGN - 1) == 0;
    fn free(ptr: *mut void) void;
    @noreturn
    fn abort() void;
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

/// The memory source a heap container allocates through. Carried as a type parameter (`Box<T, A = Global>`,
/// `Vector<T, A = Global>`, ...) so allocator identity is part of the type: a Global-allocated value cannot
/// be released through a different allocator. The allocator is a VALUE stored inside the container (by `&mut
/// self` so a stateful arena/pool can mutate its bump cursor); a zero-sized allocator (`Global`) costs no
/// space, so `Box<T>` is still `{ ptr }`. Every operation is layout-aware: it is told the block's
/// `size` and `align` (and `realloc` the `old_size`), which a bump/arena allocator needs and which a
/// `malloc`-backed one may ignore. `alloc`/`realloc` return a usable, suitably-aligned block (never null:
/// they handle OOM themselves). Allocators own nothing themselves (the memory they hand out is owned by the
/// container), so an allocator is `Copy`: a container's clone or `map` copies its handle.
/// Every method is `unsafe`, and the bookkeeping arguments are why. `dealloc` and `realloc` are TOLD the
/// block's `size` and `align`, and an allocator that trusts them (a bump or arena one must) corrupts its
/// own free list when they are wrong. Nothing checks that the numbers describe the block `ptr` came from, or
/// that `ptr` came from this allocator at all, so the caller says so.
/// No block is larger than `isize::MAX` bytes, and `align` is a power of two (`requires`); a result is
/// never null and is a multiple of `align` (`ensures`): an allocator that cannot serve a request aborts or
/// panics. `owns` states what the allocator knows of a block it gave for a size and an alignment (a
/// pool: its size class's alignment); `alloc` and `realloc` ensure it of their result, `realloc` and
/// `dealloc` require it of the block they take back (or null with size 0: no block), so a container keeps
/// it of each block it holds.
pub interface Allocator: Copy {
    spec fn owns(ptr: *mut void, size: usize, align: usize) bool;
    unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void
        requires size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        ensures |r| r != null && (r as usize & align - 1) == 0 && Self::owns(r, size, align);
    unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void
        requires new_size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0 && (ptr == null && old_size == 0 || Self::owns(
            ptr,
            old_size,
            align,
        ))
        ensures |r| r != null && (r as usize & align - 1) == 0 && Self::owns(r, new_size, align);
    unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize) void
        requires ptr == null && size == 0 || Self::owns(ptr, size, align);
}

/// Whether entry `f`'s `requires` hold of argument `x`: a function that stores an entry and its argument
/// for a later call (a thread's start, a task's) states it of them, so that its caller proves it where it
/// hands them over, and the entry assumes it. The blocks the clauses name are the callee's from there.
@trusted
pub spec fn pre_of<R>(f: fn(*mut void) R, x: *mut void) bool;

/// Whether entry `f`'s `requires` hold of every argument: for an entry called with storage of the
/// callee's own (`pre_of` where the caller cannot name the argument).
@trusted
pub spec fn pre_any<R>(f: fn(*mut void) R) bool;

/// `n` units of reference counter `k` of block `p`: a counter counts the units that exist, so the holder
/// of the last one holds what the counter guards. A unit is linear, as a block is: a call takes the units
/// its clauses name and gives those its `ensures` name. Counter k is the k-th `@counter("guard")` field of
/// the block's struct; the prover gives and takes units at each step of the field (an add, sub or
/// compare-and-swap by one, the store that starts it), and the guard spec function names what the live
/// counter holds (std/parallel/arc.spc).
@trusted
pub spec fn rc_share(p: *mut void, k: usize, n: usize) bool;

/// The units of reference counter `k` of block `p` the code holds now (`rc_share`).
@trusted
pub spec fn rc_units(p: *mut void, k: usize) int;

/// Whether `p` is an array of `n` values of `T` that `A` gave, or none (null, 0 values); any pointer for
/// zero-sized values. A container states it of each array it holds, so that it may give the array back.
pub spec fn owns_array<T, A: Allocator>(p: *mut T, n: usize) bool {
    return sizeof(T) == 0 || p == null && n == 0 || n as int <= isize::MAX as int / sizeof(T) as int && A::owns(
        p,
        array_bytes::<T>(n),
        alignof(T),
    );
}

/// The bytes of `n` values of `T`, `n * sizeof(T)`. Panics when they are more than `isize::MAX`, the
/// largest block.
pub const fn array_bytes<T>(n: usize) usize
    panics if sizeof(T) != 0 && n as int > isize::MAX as int / sizeof(T) as int
    ensures |r| r as int == n as int * sizeof(T) as int && r as int <= isize::MAX as int
{
    if sizeof(T) != 0 && n > isize::MAX as usize / sizeof(T) {
        panic("array_bytes: more than isize::MAX bytes");
    }
    return n * sizeof(T);
}

/// `n`, the byte size of one block. Panics when it is more than `isize::MAX`, the largest block.
pub const fn alloc_size(n: usize) usize
    panics if n as int > isize::MAX as int
    ensures |r| r == n && r as int <= isize::MAX as int
{
    if n > isize::MAX as usize {
        panic("alloc_size: more than isize::MAX bytes");
    }
    return n;
}

// Over-aligned blocks: the runtime's leak tracker allocates them with the target's call (`aligned_alloc`,
// or `_aligned_malloc` on Windows), records them, and releases them with the matching call.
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
    // A `malloc` block of `size` bytes freed into the runtime allocator (std/rt/base.spc).
    fn sc_lk_free_sized(ptr: *mut void, size: usize) void;
    // Decommit warm idle slabs back to the OS (`Global::trim`).
    fn sc_lk_trim() void;
    // Decommit unused tail pages `[keep_bytes .. cap_bytes)` of a large allocation without freeing it.
    fn sc_lk_decommit_tail(ptr: *mut void, keep_bytes: usize, cap_bytes: usize) void;
}

// The alignment every `malloc` result has on the supported targets: 16 bytes on 64-bit ones. On wasm32 it
// is 8, below wasi-libc's 16, so a 16-aligned type there takes the over-aligned path, which is also correct.
const MALLOC_ALIGN: usize = 2 * sizeof(usize);

// `@derive(Copy)` restates the derivation for the bootstrap compiler, which checks a `Copy` bound against
// written conformances only.
/// The default allocator: the C heap, aborting on out-of-memory. A zero-sized tag: it stores nothing, so
/// `Box<T>` is `{ ptr }` with no space overhead. An `align` up to what `malloc` guarantees takes
/// `malloc`/`realloc`/`free`; a larger one takes the platform's aligned allocation (`aligned_alloc`, or
/// `_aligned_malloc` on Windows), and the same `align` must be passed back to `realloc` and `dealloc`.
/// The bookkeeping `size`s move an over-aligned block, and `dealloc`'s keeps a freed block for reuse by the
/// thread's next allocation of at most its size (the runtime's `sc_lk_free_sized`).
@derive(Copy)
pub struct Global {}

// Each method inlines into its caller, so the leak tracker records the allocation at the container code
// that asked for the block, in every profile.
extend Global as Allocator {
    // A block of the C heap: not null, aligned as asked.
    pub spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return ptr != null && align != 0 && (ptr as usize & align - 1) == 0;
    }

    // A request of 0 bytes takes 1: the C library's `malloc(0)` may give null.
    @always_inline
    pub unsafe const fn alloc(self: &mut Global, size: usize, align: usize) *mut void {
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
            // `realloc` keeps only malloc's alignment, so the block moves to a fresh aligned one.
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
        // A size of 0 takes 1, as in `alloc` (C23 leaves `realloc(p, 0)` undefined).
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
    /// Give the C heap's free pages back to the system after the process frees much: glibc's `malloc_trim`.
    /// A glibc thread allocates from its own arena, which never takes another thread's free pages, so they
    /// stay resident otherwise. Nothing with the other C libraries: Apple's allocator reuses a free page in
    /// any thread, and giving its pages back (`malloc_zone_pressure_relief`) only costs the faults that
    /// take them again.
    pub fn trim() {
        heap_trim();
    }

    /// Release physical pages in the unused tail `[keep_bytes .. cap_bytes)` of a `Global`-allocated
    /// buffer back to the OS without freeing its virtual memory. Safe no-op for blocks `<= 64 KiB`
    /// or when `keep_bytes >= cap_bytes`. Caller must not read bytes in `[keep_bytes .. cap_bytes)`
    /// until overwritten.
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

// `Global` is constructible from nothing, so containers' no-argument constructors (`Vector::new()`, ...)
// can synthesize one. A stored `Global` is zero bytes.
extend Global as Default {
    pub const fn default() Global {
        return Global {};
    }
}

/// A human-readable rendering of the value. `fmt` DEFAULTS to the reflected form: `"Name { a: 1 }"`
/// for a struct/union whose fields are all `Format`, `"Case(payload, ..)"` for an enum, so a bare
/// `extend T as Format {}` derives it (see `@derive`); implement `fmt` to override.
pub interface Format {
    fn fmt(self: &Self) String {
        return reflect_any_string(self);
    }
}

/// A sink of bytes (files, buffers, sockets). A call that accepts at least one byte returns `Ok(n)`; a fault
/// after a partial transfer appears on the next call. An interrupted call is retried, never returned.
pub interface Writer {
    fn write(self: &mut Self, bytes: []u8) Result<usize, IoError>;
}

/// A source of bytes. A call that moves at least one byte returns `Ok(n)`; a fault after a partial transfer
/// appears on the next call. `Ok(0)` means the end of the stream, or an empty `buf`.
pub interface Reader {
    fn read(self: &mut Self, buf: []mut u8) Result<usize, IoError>;
}

/// A source of values produced one at a time; `next` yields `None` when exhausted.
pub interface Iterator<T> {
    fn next(self: &mut Self) Option<T>;

    /// Bounds on the number of values left: at least the first, at most the second (`None` when
    /// unknown). Equal bounds are an exact size. A wrong hint is a defect of the iterator, never a
    /// memory error: consumers use it only to reserve.
    fn size_hint(self: &Self) (usize, Option<usize>) {
        return (0, Option::<usize>::None);
    }

    /// Drops the next `n` values; false when it ends first. One `next` per value, unless the iterator
    /// steps over them at once (a range moves its start).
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
}

/// An iterator that also yields from its far end. `next` and `next_back` take values from one
/// sequence and meet in the middle: after the last value either side returns `None`.
pub interface DoubleEndedIterator<T>: Iterator<T> {
    fn next_back(self: &mut Self) Option<T>;
}

/// Fallible value conversion. `TryFrom` is the one a type implements; `TryInto` is its compiler-provided
/// mirror (`x.try_into()` -> `U::try_from(x)`), so implementing `TryFrom` gives `.try_into()` for free.
pub interface TryFrom<T> {
    /// What a failed conversion returns.
    type Error;
    fn try_from(value: T) Result<Self, Self::Error>;
}
/// Fallible conversion by value; blanket-provided from `TryFrom`, with the target's `Error`.
pub interface TryInto<T> {
    type Error;
    fn try_into(self: Self) Result<T, Self::Error>;
}

/// A type that owns contiguous text: a call argument `&x` passes as the `str` view `as_str` gives.
pub interface AsStr {
    fn as_str(self: &Self) str;
}

/// A type that owns contiguous elements: a call argument `&x` passes as the `[]T` view `as_slice`
/// gives.
pub interface AsSlice<T> {
    fn as_slice(self: &Self) []T;
}

/// A type that owns contiguous writable elements: a call argument `&mut x` passes as the `[]mut T` view
/// `as_mut_slice` gives.
pub interface AsSliceMut<T>: AsSlice<T> {
    fn as_mut_slice(self: &mut Self) []mut T;
}

/// Index operator overloading. `T` is the element yielded by `obj[i]`; `S` is the sub-view yielded by
/// `obj[lo..hi]` (`[]T` for containers, `str` for string types). `obj[i]` dispatches to `index`, and a
/// reference-returning `index` makes `obj[i]` the element PLACE itself (the compiler inserts the deref),
/// so containers hand out borrowed elements, never copies. `obj[lo..hi]`: any range form: `lo..hi`,
/// `lo..=hi`, `lo..`, `..hi`, `..=hi`: dispatches to `index_range` with the written bounds packed into
/// a `Range<usize>` exactly as spelled (an inclusive `..=` arrives with `r.inclusive` set); a missing
/// start is 0, and a missing end is the value's `len()`, so open-ended forms additionally require a
/// `len` method on the type.
pub interface Index<T, S> {
    fn index(self: &Self, i: usize) &T;
    fn index_range(self: &Self, r: Range<usize>) S;
}

/// The writable counterpart. `obj[i] = v` stores through the `&mut T` that `index_mut` returns (a
/// compound `obj[i] += v` reads and writes through it; a plain `=` over a `Free` element frees the
/// replaced value first, like a binding reassignment). `S` is the writable sub-view (`[]mut T`):
/// `&mut obj[lo..hi]`, and `obj[lo..hi]` where a `[]mut T` is expected or as the receiver of a method
/// only `[]mut T` has, take `index_range_mut`'s view (an `S`); every other `obj[lo..hi]` and
/// `&obj[lo..hi]` the read-only `index_range`.
pub interface IndexMut<T, S> {
    fn index_mut(self: &mut Self, i: usize) &mut T;
    fn index_range_mut(self: &mut Self, r: Range<usize>) S;
}

/// A value with a runtime element count.
pub interface Len {
    fn len(self: &Self) usize;
}

/// An indexed sequence with a known length: combines `Index<T, S>` and `Len` so slice patterns
/// (`[]`, `[x]`, `[first, ..mid, last]`) work uniformly over slices, vectors, strings, deques, and
/// user types. Every type implementing both `Index<T, S>` and `Len` satisfies `SeqIndex<T, S>`
/// automatically via the blanket conformance below.
pub interface SeqIndex<T, S>: Index<T, S> + Len {}

extend<T, S, C: Index<T, S> + Len> C as SeqIndex<T, S> {}

/// Custom pattern-matching view. When a `switch`, `if let`, `while let`, or `matches` scrutinizes
/// a value of `Self` against patterns of `Self::View`, the compiler calls `view(&self)` once and
/// matches (with full exhaustiveness checking) against the returned `Self::View`.
pub interface MatchView {
    type View;
    fn view(self: &Self) Self::View;
}

/// A value with every field defaulted through its own `Default`, written into an empty `Uninit` like
/// `reflect_clone`. Enums and unions refuse for the same reasons. Lives HERE rather than in
/// `reflect`: `Default`'s default body must name it in `::<Self>` position, which resolves only
/// same-module (the prelude still exposes it unqualified everywhere).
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

// Write the default into field `dst`, which holds no value yet: a raw store frees nothing.
fn reflect_default_field<V: Default>(dst: &mut V) {
    let p = dst as *mut V;
    unsafe *p = V::default();
}
