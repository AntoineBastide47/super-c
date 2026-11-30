# Vectors and Masks

`std/simd.spc` declares the portable vector type `Simd<T, N>` and the lane mask `Mask<N>`. They
are compiler types: the declarations give them names, documentation and methods, and the
compiler checks, lays out and spells them. Both are in the prelude.

## Types

| Type | Rule |
|------|------|
| `Simd<T, N>` | `T: SimdElement` (`i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, `f32`, `f64`); `N` a power of two from 2 to 64; `sizeof(T) * N <= 64` bytes (512 bits) |
| `Mask<N>` | `N` a power of two from 2 to 64; lane `i` is bit `i` |

The rules apply when the type is concrete: in a signature, or per instance of a generic item
that names `Simd<T, N>` over its own parameters. An invalid type reports in user code, not again
in the std instances it reaches. `N` must be a constant: a run-time value is "const generic
argument must be a constant integer". Only `std` implements `SimdElement` (declared in
`std/interfaces.spc`, its conformances in `std/core.spc`, so every module sees them).

Diagnostics:

```text
error: `Simd<f64, 16>` is 1024 bits wide; the limit is 512 bits
  = note: use `Simd<f64, 8>`
error: `Simd<f32, 3>` needs a power-of-two lane count (2, 4, 8, 16, 32, or 64)
error: `usize` cannot be a SIMD lane type; use `u32` or `u64`
error: `bool` cannot be a SIMD lane type; use `Mask<N>`
```

Aliases name the same types: `f32x4 f32x8 f32x16 f64x2 f64x4 f64x8 i8x16 i8x32 i8x64 u8x16
u8x32 u8x64 i16x8 i16x16 i16x32 u16x8 u16x16 u16x32 i32x4 i32x8 i32x16 u32x4 u32x8 u32x16
i64x2 i64x4 i64x8 u64x2 u64x4 u64x8`, and `mask2` to `mask64`.

## Layout

| Type | Size | Alignment | C storage |
|------|------|-----------|-----------|
| `Simd<T, N>` | `sizeof(T) * N` | `max(alignof(T), min(size, 16))` | `struct __sc_v<N>_<lane> { _Alignas(A) T l[N]; }` |
| `Mask<N>` | `max(1, N / 8)` | its size | `uint8_t` to `uint64_t` |

In a build that plans backend entries, a vector of 2 to 16 bytes whose alignment is its size holds
`T l __attribute__((vector_size(S)))` instead, with the same size and alignment: the C ABI passes it
in one vector register, not lane by lane. A wider one holds a C vector too where the build's own
features hold a register that wide (32 bytes with AVX, 64 with AVX-512F: every function of the build
has them, so caller and callee agree on the ABI), of the type
`typedef T __sc_g<N>_<lane> __attribute__((vector_size(S), aligned(16)))`; another wider one of
16-byte chunks also names them in a union with `l`.

A vector or mask is `Copy`, `Send` and `Sync`. Neither has a C ABI: an `extern "C"` or
`@export` signature that names one is an error; pass `[T; N]` (`from_array`/`to_array`) or
`u64` (`from_bits`/`to_bits`).

## Vector operations

```text
let v: f32x4 = [1.0, 2.0, 3.0, 4.0];   // an array literal or [x; N] with an expected vector type
Simd::<T, N>::splat(value) Simd<T, N>   // or `f32x4::splat`; `T` and `N` also infer
Simd::from_array(a: [T; N]) Simd<T, N>
v.to_array() [T; N]
v[i]                                  // a place: read, write, borrow
v.get(i) T        v.set(i, value)
v.extract::<I>() T                    // I < N checked per instance by static_assert
v.replace::<I>(value) Simd<T, N>
Simd::<T, N>::LANES                   // N
```

A literal's length must equal `N` ("array literal has 3 elements but the vector has 4 lanes").
A constant index past the lanes is a compile error ("index 4 is out of bounds for a vector of 4
lanes"); any other index is checked at run time and traps with "index out of bounds: the index is
I but the length is N", in a constant and at run time alike. A vector has no fields and no `==` or
ordering ("does not implement `Eq`; compare lanes"): `equal` and the other comparisons give a mask.

## Lane operations

Every lane operation applies the scalar rule of its lane type (operations.md) to each lane, as a
constant and at run time alike. Without a usable backend entry (Target features below) the
emitted C is a lane loop with a constant trip count over the storage arrays (one loop for a load or
lane operation and the loop that alone reads it), or `memmove` for a bitcast and a raw pointer;
it never depends on the C compiler vectorizing it, and a build without entries uses no target
intrinsic and no C vector extension.

The lane interfaces bound the operations: `SimdInt` (`i8` to `u64`), `SimdSigned` (`i8` to `i64`,
`f32`, `f64`) and `SimdFloat` (`f32`, `f64`). Only `std` implements them; a call on other lanes is
"cannot call ..: unsatisfied interface bounds".

| Operators | Lanes | Rule |
|-----------|-------|------|
| `+ - *` | all | integers: checked trap (overflow traps where the build checks overflow, else wraps); floats: IEEE |
| `/` | all | integers: traps on a zero divisor and on signed `MIN / -1` |
| `%` | integers | traps as `/` |
| unary `-` | `SimdSigned` | integers: checked trap at `MIN` |
| `& \| ^ ~` | integers | bitwise |
| `<< >>` | integers | the count is the same vector type, or a scalar of the lane type for every lane; traps when a count is below 0 or at least the width; `>>` is arithmetic on signed lanes |

The right operand of a binary operator is the left's vector type, or a scalar of its lane type that
stands for that scalar in every lane (`v * 3.0`, `v * a`, `v ^ (3 | 4)`: an unsuffixed literal or
literal-only arithmetic takes the lane type), and the compound forms (`+=`, `<<= 2`) follow the same
rules. A right operand of another type is "mismatched types" with the note "the right operand is
the vector type or its lane type". A lane scalar on the left is the scalar in every lane too (`3.0 * v`, `1u8 << w`, `a * x` in code
generic over the lanes); a left operand of another type is "operator requires numeric operands" with
the note "the left operand is the vector type or its lane type". The operators are the conformances
`Add`, `Sub`, `Mul`, `Div`, `Rem`, `BitAnd`, `BitOr`, `BitXor`, `BitNot`, `Shl` and `Shr`, each
also as `<T>` for a lane scalar, and the generic conformances `extend<T: SimdElement, const N:
usize> T as Mul<Simd<T, N>>` (and the others) for a scalar left operand, so a generic bound reaches
them.

```text
// SimdInt lanes
v.wrapping_add(w) v.wrapping_sub(w) v.wrapping_mul(w) v.wrapping_neg()
v.wrapping_shl(n) v.wrapping_shr(n)     // n: Self, the count modulo the width
v.checked_add(w) (Simd<T, N>, Mask<N>)  // the wrapped value, the lanes that overflowed (sub, mul too)
v.saturating_add(w) v.saturating_sub(w) // clamped to [MIN, MAX]
v.min(w) v.max(w)
v.leading_zeros() v.trailing_zeros() v.count_ones()   // per lane, as T; a zero lane gives the width
v.rotate_left(n) v.rotate_right(n)      // n: Self, modulo the width
v.reverse_bits() v.swap_bytes()
v.abs_diff(w) Simd<T::Unsigned, N>      // |v - w| exact, in the unsigned lane type of the width
// SimdSigned lanes
v.abs()                                 // an integer MIN lane traps (as -MIN); a float lane drops its sign bit
// signed integer lanes
v.wrapping_abs()                        // MIN stays MIN
// SimdFloat lanes
v.copysign(sign) v.sqrt() v.ceil() v.floor() v.trunc() v.round_even()
v.fma(b, c)                             // v * b + c, one rounding
v.min_num(w) v.max_num(w) v.minimum(w) v.maximum(w)
v.is_nan() v.is_infinite() v.is_finite() v.is_normal() v.is_subnormal() v.is_sign_negative()  // Mask<N>
v.to_bits() Simd<T::Bits, N>            Simd::<T, N>::from_bits(b)   // T::Bits: u32 for f32, u64 for f64
// every lane type
v.equal(w) v.not_equal(w) v.less_than(w) v.less_equal(w) v.greater_than(w) v.greater_equal(w)  // Mask<N>
v.clamp(lo, hi)                         // max(lo, min(v, hi)), min_num/max_num on floats
m.choose(when_true, when_false)         simd::choose(m, when_true, when_false)
simd::iota::<T, N>()                    // lanes 0, 1, .., N - 1
```

| Operation | A NaN operand | Zeros of both signs |
|-----------|---------------|---------------------|
| `min_num(a, b)` | the other operand; `a` with its quiet bit set when both are NaN | `-0.0` |
| `max_num(a, b)` | the other operand; `a` with its quiet bit set when both are NaN | `+0.0` |
| `minimum(a, b)` | NaN | `-0.0` |
| `maximum(a, b)` | NaN | `+0.0` |

The four are IEEE 754-2019 minimumNumber, maximumNumber, minimum and maximum; the C spells them as
compare sequences, never `fmin`/`fmax`, whose zero rule C leaves open. A comparison with a NaN lane
is false, except `not_equal`. A signaling NaN is treated as quiet. The NaN payload of an arithmetic
result is not specified; `-`, `abs`, `copysign`, `to_bits`, `from_bits`, `bitcast`, `choose`, the
halves, `concat`, and the loads and stores keep every bit, at compile time too. `round_even` rounds
to nearest, ties to even (`nearbyint`: no program changes the rounding mode). `clamp` panics with
"Simd::clamp: a lane has lo > hi or a NaN bound" when `lo <= hi` is false in a lane.

```text
v.cast::<U>()               // each lane by `as` (operations.md)
v.cast_checked::<U>()       // (Simd<U, N>, Mask<N>): the lanes whose value changed or held a NaN
v.widen::<U>()              // U wider, the same kind (signed, unsigned or float): exact
v.narrow::<U>()             // U a narrower integer: a lane U cannot hold traps
v.narrow_saturating::<U>()  // clamped to U's range
v.narrow_wrapping::<U>()    // the low bits
v.bitcast::<U, M>()         // sizeof(T) * N == sizeof(U) * M: the only conversion that reinterprets bits
v.low_half() v.high_half()  // Simd<T, N / 2>, N >= 4
simd::concat(a, b)          // Simd<T, 2 * N>, which must be a valid vector
```

`widen`, `narrow*`, `bitcast` and the halves check their types per instance with a `static_assert`
that names the operation ("widen: U must be a wider lane type of the same kind as T"). `iota`
needs no check: every lane count fits every lane type.

```text
simd::load::<T, N>(s: []T, start: usize) Simd<T, N>
simd::store(s: []mut T, start: usize, v: Simd<T, N>)
unsafe simd::load_unaligned::<T, N>(p: *const T)       unsafe simd::store_unaligned(p: *mut T, v)
unsafe simd::load_aligned::<T, N, A>(p: *const T)      unsafe simd::store_aligned::<T, N, A>(p: *mut T, v)
```

A slice access checks its lanes once, overflow-free: it traps unless `start <= len` and
`N <= len - start`, with "index out of bounds: N lanes from START but the length is LEN". In a loop
over `len - len % N` that steps by `N`, bounds-check elimination proves the check and removes it
when `N` is a constant (not in a body generic over `N`); `len` may be the slice's length or the
value a `Slice { ptr, len }` literal stored.
The raw forms need `unsafe`; the caller guarantees `N` valid elements and, for the aligned forms, an
`A`-byte alignment (`A` a power of two of at least `alignof(T)`). A load borrows its slice shared and
a store mutably, as a call taking the view does: a store while a reference into the slice or its
array is live is a borrow error. A `[]mut T` is a `[]T` for a load (`simd::load(y, i)` then
`simd::store(y, i, ..)` updates in place).

A trapping lane operation traps once, at its lowest failing lane, with `lane <i>: <the scalar
message>` ("lane 2: attempt to add with overflow", "lane 0: attempt to narrow a lane that does not
fit"), as a constant and at run time.

The named operations are signatures with `@intrinsic("simd.<name>")` and no body, in `std` only
(else "'@intrinsic' is reserved for the standard library"; an unknown name is "unknown intrinsic", except in a `--bootstrap-tags` build, super-c-binary).
A call lowers to the operation itself; a bound call or a function value runs a body the compiler
builds from the same operation.

Every named operation above has a free form: `simd::f(a, ..)` is `a.f(..)` (`simd::min(a, b)`,
`simd::checked_add(a, b)`, `simd::to_bits(v)`, `simd::from_bits::<f32, 4>(b)`). The conversions are
methods only; `choose`, `iota`, `concat` and the loads and stores are free functions. A free form
is visible unqualified too (std's `simd` is a prelude module); a module's own function of the same
name hides it. The qualified `simd::f` path needs `import std::simd;`. `SimdInt::Unsigned` and `SimdFloat::Bits` are the lane interfaces' associated types.

The std compositions (`widen`, `narrow*`, `bitcast`, the halves, `clamp`, `checked_*`,
`cast_checked`, `splat`) inline at their calls: no call remains in a loop, in every profile.

## Rearrangement

```text
simd::swizzle(v, idx: [usize; M]) Simd<T, M>            // lane i: v[idx[i]]
simd::shuffle(a, b, idx: [usize; M]) Simd<T, M>         // lane i: idx[i] < N ? a[idx[i]] : b[idx[i] - N]
simd::swizzle_or_zero(v, idx: Simd<U, M>) Simd<T, M>    // U unsigned; lane i: idx[i] < N ? v[idx[i]] : 0
simd::swizzle_checked(v, idx) (Simd<T, M>, Mask<M>)     // and the lanes whose index is N or more
simd::reverse(v)                                        // lane i: v[N - 1 - i]
simd::rotate_lanes_left::<K>(v)                         // lane i: v[(i + K) % N]
simd::rotate_lanes_right::<K>(v)                        // lane i: v[(i + N - K % N) % N]
simd::interleave_low(a, b)      simd::interleave_high(a, b)    // a[N/2*h + i/2] for an even i, else b[..]
simd::deinterleave_even(a, b)   simd::deinterleave_odd(a, b)   // lane i: (a ++ b)[2i] or [2i + 1]
simd::zip(a, b)    // (interleave_low, interleave_high)
simd::unzip(a, b)  // (deinterleave_even, deinterleave_odd)
unsafe simd::interleave_rows4(dst: *mut u32, src: *const u8, stride, rows, cols)
    // word j of dst: byte j of each of 1..4 rows (stride bytes apart), row r in bits 8r.., zero past rows;
    // the 4-byte dot-product operand layout (VPDPBUSD, AMX, SDOT, SME); 16 columns a step, the last overlapping
simd::compress(m, v, fill)    // active lanes of v at 0..count-1 in lane order, fill[i] from count
simd::expand(m, packed, fill) // active lane i: packed[k], k the active lanes below i; inactive: fill[i]
```

An index list is a constant `[usize; M]` expression; `M` is the result's lane count, and
`Simd<T, M>` must be a valid vector. The checker evaluates it at the call: "the index list of
`swizzle` must be a compile-time constant", and an index past the operands' lanes names its value
and position ("names lane 4 at position 1, past the 4 lanes of its operands"). A list or lane count
over the enclosing generic's parameters is checked per instance, where the error names the
bindings as a failed per-instance `static_assert` does. `swizzle` and `shuffle` have no function
value. The other rearrangements are std functions over `swizzle` and `shuffle` with lists from a
`const fn`: their body re-lowers per instance, and the inliner re-lowers it under each call's
bindings, so they inline at their calls like the other compositions.

## Reductions

| Operation | Lanes | Rule |
|-----------|-------|------|
| `reduce_add`, `reduce_mul` | integer | modulo 2^W: the result does not depend on the order |
| `reduce_add_checked`, `reduce_mul_checked` | integer | `Option<T>`: None when the exact sum or product does not fit `T` |
| `reduce_add_ordered` | float | `((-0.0 + v[0]) + v[1]) + ... + v[N - 1]` |
| `reduce_mul_ordered` | float | `((1.0 * v[0]) * v[1]) * ... * v[N - 1]` |
| `reduce_add_tree`, `reduce_mul_tree` | float | `r[i] = v[i] op v[i + N/2]` over the lower half, repeated until one lane |
| `reduce_min`, `reduce_max` | integer | the extreme lane |
| `reduce_min_num`, `reduce_max_num`, `reduce_minimum`, `reduce_maximum` | float | the lane operation of the name: `_num` ignores NaN lanes, `minimum`/`maximum` return NaN for one |
| `reduce_and`, `reduce_or`, `reduce_xor` | integer | bitwise |
| `arg_min`, `arg_max` | integer | `usize`: the lowest lane of the extreme value |
| `arg_min_num`, `arg_max_num` | float | `Option<usize>`: the lowest lane of the extreme non-NaN value (`-0.0` below `+0.0`); None when every lane is NaN |
| `simd::dot::<A>(a, b)` | any | integer `A`: the sum of `(a[i] as A) * (b[i] as A)` modulo 2^W; float `A`: `reduce_add_ordered` of the products, each rounded to `A` |

The float sum starts at `-0.0`, so lanes of `-0.0` sum to `-0.0`. A float reduction names its order
and no lowering reorders it; none is named `sum`. `A` has the kind of `T` (integer or float) and at
least its width ("dot: A must be a type of the same kind as T, at least as wide").

## Masked and partial memory

```text
simd::load_or(s: []T, start, fallback) Simd<T, N>
simd::load_masked(s: []T, start, m: Mask<N>, fallback) Simd<T, N>
simd::store_masked(s: []mut T, start, m, v)
simd::gather(s: []T, idx: Simd<I, N>, m, fallback) Simd<T, N>     // I is u32 or u64
simd::scatter(s: []mut T, idx: Simd<I, N>, m, v)
simd::compress_store(s: []mut T, start, m, v) usize
unsafe simd::gather_unchecked(s: []T, idx: Simd<I, N>, m, fallback) Simd<T, N>
unsafe simd::gather_ptr(p: [*const T; N], m, fallback)    unsafe simd::scatter_ptr(p: [*mut T; N], m, v)
unsafe simd::load_masked_ptr(p: *const T, m, fallback)    unsafe simd::store_masked_ptr(p: *mut T, m, v)
```

| Operation | Active lane `i` | Inactive lane `i` | Trap |
|-----------|-----------------|-------------------|------|
| `load_or` | `s[start + i]` where it exists | `fallback[i]` | never |
| `load_masked` | `s[start + i]` | `fallback[i]`, no access | an active lane past `s` |
| `store_masked` | writes `s[start + i]` | no access | an active lane past `s`, before any write |
| `gather` | `s[idx[i]]` | `fallback[i]`, no access | an active index past `s` |
| `scatter` | writes `s[idx[i]]` in lane order | no access | an active index past `s`, before any write |
| `compress_store` | writes the active lanes at `start..start + count`, returns `count` | its value may land after the stored ones, before `s[start + N]` | `start + count` past `s`, before any write |

An inactive lane never reads, writes or checks its element (`compress_store` has its own rule,
below); every active lane is checked before the
first access, and the lowest failing one traps: "lane 3: index out of bounds: the index is 9 + 3
but the length is 12" (from a start), "lane 1: index out of bounds: the index is 6 but the length
is 6" (an index), and for `compress_store` the slice access text ("3 lanes from 10 but the length is
12"). `start + i` never overflows: the check is `start <= len` and then `i < len - start`. Of
active scatter lanes with one index, the highest writes last and wins (Rust's `scatter` and AVX-512
order). `compress_store` stores the active lanes at `s[start..start + count]`; the elements of `s`
after them and before `s[start + N]` may be overwritten with unspecified values (a whole vector is
stored where `s` has `N` elements from `start`, since the slice is borrowed alone), no other element
changes, and nothing outside `s` is written: a caller that needs those elements keeps them itself or
stores the lanes with `compress` and `store_masked`. No masked store reads and writes
back the whole vector: another thread may own an inactive element. A store borrows its slice
mutably, a load shared; the raw forms and `gather_unchecked` (its own operation, which takes the
`Gather` entry where one exists) are `unsafe` and check nothing: the
caller guarantees each active lane's element (every active index below `s.len()`), for input it
trusts or after its own check.

## Mask operations

```text
Mask::<N>::splat(b)   Mask::<N>::from_array(a: [bool; N])   m.to_array() [bool; N]
m.get(i) bool         m.set(i, b)                           // panic past the lanes
m & n   m | n   m ^ n   !m   ~m   m == n   m != n
m.any() m.all() m.none() m.count() usize
m.first_set() Option<usize>   m.last_set() Option<usize>
m.to_bits() u64
Mask::<N>::from_bits_truncate(b: u64)          // drops bits >= N
Mask::<N>::from_bits(b: u64) Option<Mask<N>>   // None when a bit >= N is set
```

The bits from `N` up are always zero; `!m` and `~m` (both `BitNot`) keep them zero. `get` and
`set` past the lanes panic with "Mask::get: index out of bounds" (`set` alike). `m[i]` is no
place ("use `get` or `set`"), and a mask is no condition ("use `.any()` or `.all()`").

## Reasons

- Power-of-two lane counts: every hardware vector width and every split of a wide vector is a
  power of two, and any other count needs masked tail lanes in every operation. Rust accepts any
  `N` from 1 to 64; this is a deliberate difference.
- The 16-byte alignment cap keeps aggregate layout equal on every target and feature set: a
  32-byte `vector_size` type aligns to 32 in GCC and Clang, so register types never appear in
  storage.
- A mask keeps lane `i` in bit `i` of the smallest unsigned integer that holds `N` bits, so `any`,
  `all`, `count`, `first_set` and `to_bits` are single integer operations. The storage is not
  part of the contract; `to_bits` is.
- No `Eq` for vectors: float lanes are not reflexive, and a lane comparison gives a mask, not a
  `bool`.
- No C ABI: native vector calling conventions differ by platform, compiler, feature set and
  width.
- One lane rule per operation, chosen by the lane type, like the scalar operators: `abs` and
  `min`/`max` have one Core IR code each, so a generic body lowers once for every lane type.
- Lane interfaces instead of per-instance checks for the lane kind: a misuse is a type error at the
  call, in generic code too.

## Casts and evaluation

`as` between `[T; N]` and `Simd<T, N>`, and between `Mask<N>` and `u64`, is legal only in
`std`. The compile-time evaluator holds a vector as its array of lanes and a mask as an
integer; a vector constant is static data. `type_info` reports `TypeTag::Simd` (element and
length as for an array) and `TypeTag::Mask` (element `Bool`, length `N`).

## Vector math

Elementary functions over `Simd<T, N>` for `f32` and `f64` lanes (`T: Lane`, `std/simd/math/lane.spc`)
and every lane count, in three accuracy classes. Each function is generic, branch-free in its lanes
and written over portable operations only, so a result has the same bits on every target, lowering
(the scalar one included) and at compile time, a NaN's sign and payload aside (the hardware's default
NaN differs); a lane's result never depends on the other lanes.

| Class | Module | Bound | Special values | Subnormals |
|-------|--------|-------|----------------|------------|
| `precise` | `std::simd::math` | 1.0 ULP | C Annex F | in and out |
| `balanced` | `std::simd::math::balanced` | 3.5 ULP | C Annex F | in and out |
| `fast` | `std::simd::math::fast` | relative 2^-11 (f32), 2^-22 (f64) | NaN in gives NaN out, infinities, signed zeros | a result below 2^emin may be 0 (any value of at most 2^emin); `log`, `log2`, `log10` take a subnormal argument as 0 |

Functions (every class): `exp exp2 exp10 expm1 log log2 log10 log1p pow powi cbrt hypot sin cos tan
sincos asin acos atan atan2 sinh cosh tanh asinh acosh atanh`; `erf` in `precise` only and `erfc` in
`precise` and `balanced` (a balanced erf would cost what the precise one does: both spend their time
in the same table). `powi(x, n)` takes `n: Simd<i32, N>`; `sincos(x)` returns `(sin x, cos x)`; `atan2(y, x)`
is the angle of (x, y). Every function takes every lane count its lane type has (2 to 16 lanes of `f32`, 2 to 8 of `f64`; the `f32` bit reduction of large arguments runs in `f64` over runs of at most 8 lanes). Free functions everywhere (`simd::math::exp(v)`, `balanced::exp(v)`); methods
(`v.exp()`) for `precise` only, so a class other than the default is visible at the call.

Choice: use `precise` unless a measured kernel needs more speed; then `balanced`, then `fast`
inside its documented ranges.

`fast` ranges: `sin`, `cos`, `tan`, `sincos` for |x| up to 2^13 (f32) or 2^24 (f64), unspecified past
it; `exp`, `exp2`, `exp10`, `expm1`, `sinh`, `cosh` give inf from the first x whose reduced result
reaches 2^(emax + 1), at most an ULP of x below the true threshold; `hypot` overflows past 2^(emax/2)
and flushes below 2^(emin/2) (no scaling); an `atan2` quotient below 2^emin rounds as a subnormal;
`cos(0)` is within the bound of 1, not exactly 1.

Speed, measured by `simd-math-bench` (ns per element at the native lane count; aarch64 Neon: 4 f32,
2 f64 lanes; x86_64 AVX2 at `x86-64-v3`: 8 f32, 4 f64 lanes):

- Apple M: `balanced` is 1.05 to 2.31 times as fast as `precise` (exp, log, sin, cos: 1.30 to 1.61)
  and `fast` 1.08 to 2.92 times as fast as `balanced` (exp, log, sin, cos: 1.41 to 2.22), every class
  gate met. `precise` is slower than the scalar C library loop (Apple libm) for: in f32 `asinh` 0.98,
  `atanh` 0.91, `erf` 0.92, `pow` 0.58, `powi` 0.59, `tanh` 0.96; in f64 `cbrt` 0.85, `cosh` 0.78,
  `expm1` 0.98, `log2` 0.95, `powi` 0.80, `sinh` 0.72, `tan` 0.96, `tanh` 1.00 (its double-word steps
  cost more than that library's table-driven kernels); faster for the rest (up to 3.22 times).
- x86_64 (GitHub runners: AMD EPYC 7763, Intel Xeon 8370C and 6973P): `precise` built by clang is at
  most 1.04 times as slow as SLEEF's 1-ULP vector functions (f32 `tan`, `atanh`, `erf`) and up to 2.45
  times as fast; built by gcc, up to 1.17 times as slow (f32 `log1p`; f64 `erf` 1.23). glibc's libmvec
  (4 ULP) stays faster (up to 7 times) except for f64 `exp` and f32 `erfc`. The class gates depend on the
  CPU: on the EPYC 7763, `balanced` f64 `log`, `asinh` and `acosh` (one table step shared with
  `precise`) and, built by gcc, `fast` f32 `exp` and `exp2` miss them; on the Xeon 8370C every gate is
  met.

Each class module starts with its measured table (`tools/simd_math`, super-c-testing: the largest
error per function and lane type) and states its reductions and approximations. The coefficients
(`std/simd/math/coeffs_f32.spc`, `coeffs_f64.spc`) are generated; never edit them by hand.

## Matrix products

```text
matrix::mul_f32(c: []mut f32, a: []f32, b: []f32, m, k, n)   // c = a * b, row-major: a m x k, b k x n, c m x n
matrix::mul_f64(c: []mut f64, a: []f64, b: []f64, m, k, n)
matrix::mul_i8(c: []mut i32, a: []i8, b: []i8, m, k, n)      // each element the i32 sum of the products modulo 2^32
matrix::mul_f16(c: []mut f32, a: []f16, b: []f16, m, k, n)   // a and b widened exactly to f32, then mul_f32
matrix::mul_bf16(c: []mut f32, a: []bf16, b: []bf16, m, k, n)
matrix::mul_add_f32(c: []mut f32, a: []f32, b: []f32, m, k, n) // c += a * b: each chain starts from c[i][j]
matrix::mul_i16(c: []mut i32, a: []i16, b: []i16, m, k, n)    // the i32 sum of the products modulo 2^32
matrix::mul_u8i8(c: []mut i32, a: []u8, b: []i8, m, k, n)    // unsigned a, signed b: the i32 sum modulo 2^32
matrix::transpose_f32(dst: []mut f32, src: []f32, m, n)        // dst (n x m) = src (m x n) transposed, bits moved
```

`std::simd::matrix` (import it). Element (i, j) of `c` is `fma(a[i][k-1], b[k-1][j], .. fma(a[i][0],
b[0][j], +0.0))`, one rounding per step, in p order: the same bits on every machine and kernel (NaN
payloads aside). A slice whose length is not its matrix's element count panics ("matrix::mul_f32: a
slice's length is not its matrix's element count"). The portable kernel runs `Simd` lanes over each
row of `b` (16 f32, 8 f64 or 16 i8 lanes, `fma`; a lane `fma` without a vector entry is one `fmaf`
per lane: x86_64 below FMA, wasm32); on x86_64 the run-time copies (`--simd-dispatch`) run it with
256-bit vectors and FMA where the CPU has them, whatever the build's level; on
aarch64, `detect::dispatch` selects the SME kernels of `ffi/sc_sme.spc` where the CPU has
`sme2` (f32, f16, bf16, i8) or `sme-f64f64` (f64), on macOS, iOS, Linux and Android (`sc_sme_built()`); on x86_64
Linux, `mul_i8` and `mul_u8i8` run the AMX kernel of `ffi/sc_amx.spc` where the CPU has `amx-int8` and Linux
grants the tile state (`detect::request(cpu::Feature::AmxInt8)`; refused, the lanes kernel runs): a 32 x 32 block of `c` on four tiles per step of 64 bytes of the inner dimension
(`tdpbssd`, `tdpbusd`), `b` packed in groups of four rows (`simd::interleave_rows4`), `a` read and `c` written
in place for every shape: an edge block loads a tile configuration of its own extents, and the inner
dimension's last step reads `a` in place unless it would pass `a`'s end (then a 2 KB zero-padded copy of
those rows' last bytes). Under Intel SDE (Sapphire Rapids) it equals the sums and takes about 35 thousand
instructions per call for 256 x 256 x 256 (37 thousand for 255 x 255 x 255) against 176 million for the
lanes kernel; no machine here has AMX, so no time is measured. The SME kernels pack `b` with
`interleave_rows4` too. The SME kernels are
module-level `asm` (Clang or GCC with binutils 2.40 or later, for the `sme2` mnemonics). The f16 and bf16 kernels widen both
matrices to f32 first (a 16-bit `Float` holds its
encoding in the low 16 bits of one u64), then run the f32 kernel: the widening FMOPA and BFMOPA round
each pair of products once (BFMOPA with FPCR.EBF set; with it clear, Arm's non-IEEE BFloat16 rules), so
they cannot give the f32 chain's bits, and on an M5 Pro they run no faster than the f32 FMOPA (2142,
2187 and 1693 GFLOP/s, four tiles). An i8 product is exact modulo 2^32 in any order; its kernel packs `a` and `b` in groups of four (SMOPA sums four products per
element) before it enters streaming mode. Each kernel enters streaming
mode itself (SMSTART, after it commits a caller's dormant ZA state as `__arm_tpidr2_save` does): `a` is packed into column-major panels
through a ZA tile, each block of `b`'s columns into a contiguous panel, and each block of `c` takes one
outer product (FMOPA, a fused add from the zeroed tile: the chain above) per tile per p. f32 blocks are
1 VL x 4 VL on the four 32-bit tiles (MpGEMM's shape, arXiv 2512.21473) with SME2 four-vector loads;
f64 blocks 2 VL x 4 VL on the eight 64-bit tiles. A B row of at most 1 KiB is read in place (the panel
copy costs more there). One thread: an SME unit serves a CPU cluster, macOS has no way to place a thread
on a cluster, and 2 to 6 threads splitting the rows of one product ran no faster than one on an M5
Pro.

`mul_add_f32` enters the f32 kernel with the tiles loaded from `c` (no zeroing), `mul_i16` the i8
kernel's second inner loop (SME2 two-way SMOPA over halfword pairs), `transpose_f32` moves rows into a
ZA tile horizontally and out vertically; elsewhere a lanes kernel, and a 16 x 16 blocked transpose. On an
M5 Pro (n = 64 / 256 / 1024): `mul_add_f32` 267 / 763 / 826 GFLOP/s against 27 / 37 / 38, `mul_i16`
126 / 496 / 990 GOP/s against 4.2; `transpose_f32` 208 / 86 / 30 GB/s at n = 64 / 512 / 2048 against 35
/ 23 / 6. `mul_u8i8` runs the i8 kernel on `a - 128` (the top bit flipped while packing) and adds 128
times each column sum of `b`: 128 / 698 / 1303 GOP/s at n = 64 / 256 / 512 against 4.

Speed on one Apple M5 Pro core (user-interactive QoS; GFLOP/s or GOP/s, n x n): f32 1480 to 1990 from
n = 128 to 2048 (the unit's peak is about 2000), f64 430 to 520 (peak about 500), i8 1240 to 3980
(peak about 4000; the packing is O(n^2)), f16 and bf16 1550 to 1800 from n = 1024 to 2048 (default
QoS; the widening is O(n^2)), against 41, 21 and 26 for the portable kernels.

## Target features and backends

A CPU feature (`--target-feature`, build.toml `target-features`, see super-c-binary) only
selects instructions: every vector operation gives the same lanes and the same traps with and
without it. Three attributes, each with constant-expression arguments checked by type, connect
the features to code:

| Attribute | Where | Meaning |
|-----------|-------|---------|
| `@target_feature([cpu::Feature::X, ..])` or `@target_feature(cpu::X86_64_V3)` | a function whose `@arch` gate (or its extend's) holds every feature's instruction set (checked at the parse for a list of `cpu::Feature` values, so on every target alike); not a method of a conformance, which a bound or `dyn` calls unnamed | the function needs the features, and its effective set is the build's and its own, closed under `implies` (on wasm32 the build's alone: features are per build there). A call or a function value of it is safe where the caller's effective set holds them; else, on x86_64 and aarch64, it needs `unsafe` after a run-time check (`std::cpu::detect::has`; "`f` needs `+avx2,..`: use it in a function whose `@target_feature` enables it, or inside `unsafe` after a run-time check"), and on wasm32, or for an extern binding or a `@always_inline` function (inlined into a C caller that lacks them), it is an error ("`f` needs `+relaxed-simd` (`--target-feature=+relaxed-simd`)"). It is no value of a closure bound `F: fn(..)` ("pass a function pointer `fn(..)` instead"); `main`, `@test` and `@bench` functions need the features in the build ("..; it is called from outside the program"), and a `@export` function cannot have any. Its code may use the features beyond the build's (under `--emit-c` its C definition carries their C target attribute), the release inliner never inlines it into a caller whose set lacks them, and the planner serves its vector code from its own set. When its set holds vector entries the build's does not, its calls of functions with vector code and no features of their own run copies of them compiled with its set, and so do those copies' calls: a kernel written once runs at each level a `@target_feature` wrapper names (`fn k_v3(..) { k(..) }` under `cpu::X86_64_V3` runs a copy of `k` built for it). On x86_64 the build makes such copies of every function with vector code by itself, chosen at run time (`--simd-dispatch`, below). A function without vector code, a closure, an interface call and a function value keep their one copy. A function the build cannot call emits nothing; the compile-time evaluator has no value for it ("`f` has no compile-time value"). An `unsafe` whose only reason is such a use is unnecessary where the caller's set holds the features (a lint) |
| `@simd_impl(simd::Op::X, [cpu::Feature::Y, ..])` | a function of `std` (else "'@simd_impl' is reserved for the standard library") | a backend entry: an implementation of operation `X` for the lane type and count of its signature, under the features. Never `RelaxedSimd` |
| `@value(size, align)` | an opaque type (`type T;`) of an `extern "C"` block | a C register type (`v128_t`) with that layout, which a `_Static_assert` beside the header include checks: `Copy`, `sizeof`/`alignof` read it; a local, a parameter or a result only, never a field, variant payload, element, static, pointer or reference target, capture or generic argument, written or inferred (`[x, x]`, `(x, 1)`, `&x`, `\|\| x`, `id(x)`): "`v128_t` is a register type; store it through `Simd<T, N>`" |

A misspelled variant is an error at the argument ("no variant, method, or constant 'Neonn'"),
a value of another enum a type error. `std::cpu::Feature` follows the compiler's feature table
and `std::simd::Op` its operation table, name and discriminant (`tests/simd/target_feature_test.spc`
asserts both at compile time).

### Backend files

`std/simd/backend/<x86_64|aarch64|wasm>.spc`, the file of the build's instruction set, loads with
the prelude when it exists, the build has a feature, and a module of the program names a vector
(`Simd<`, `Mask<`, `simd::`, a lane or mask alias; std's `simd.spc` aside) (`wasm.spc`, header
`<wasm_simd128.h>`, bindings in `ffi/wasm_simd128.spc`; `aarch64.spc`, header `<arm_neon.h>`,
bindings in `ffi/arm_neon.spc`, which every aarch64 build may load since `neon` is its baseline;
`x86_64.spc`, header `<immintrin.h>`, bindings in `ffi/immintrin.spc`, `sse2` its baseline);
an entry's definition header is written only when a unit calls it, and the file emits no unit
of its own, so a program without vectors emits the same C with and without the features. Each entry is a plain
function with `@arch` and `@simd_impl`; the file's helpers `reg` and `vec` move a vector into a
register and back (`wasm_v128_load`, `wasm_v128_store`), and the compiler splices them into
every entry:

```superc
@arch(wasm32)
@simd_impl(simd::Op::Add, [cpu::Feature::Simd128])
fn add_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_add(reg(a), reg(b)));
}
```

The signature must have the operation's shape ("a '@simd_impl(simd::Op::Add, ..)' entry has
the signature `fn(Simd<T, N>, Simd<T, N>) Simd<T, N>`"). The lane-mask forms take and give
`Simd<U, N>`, `U` the unsigned type of the lane width, all ones for a true lane: `CmpEqLanes`
to `CmpGeLanes`, `ChooseLanes`, `LanesToMask`, `MaskToLanes`, `AnyLanes`, `AllLanes`; a
constant index list (`swizzle`, `shuffle`) has no entry: under the planner it is the C
compiler's shuffle of the lanes (`__builtin_shufflevector`), one `i8x16.shuffle` per 16 result
bytes; `LoadMasked` and
`StoreMasked` take the elements' address, the mask and the fallback or stored vector, and touch
an inactive lane's element never. A trapping operator has no entry of its own: its
`OverflowAdd`, `OverflowSub` or `OverflowMul` entry names the failing lanes (a shift by a scalar
count checks the count once), then its wrapping twin's entry computes the lanes. One entry per
operation, lane type, lane count and feature set (closed under `implies`): two are an error
naming both. An entry may
call bindings, and functions of its file that inline (one that does not fails the build); it
must give the operation's exact result for
every input, NaN payloads aside (`tests/simd/simd_entry_test.spc` compares every entry with the lane
loop on boundary inputs, in the wasm conformance lane and on an aarch64 or x86_64 host; with
`SC_SIMD_FEATURES` it requires the entries the run's features reach and the baseline does not).

The aarch64 file, the second worked example, has one register type per lane type and width
(`int8x16_t` .. `float64x2_t`, `@value(16, 16)`; `int8x8_t` .. `float32x2_t`, `@value(8,
8)`), so its helpers are one pair per type: `q_s8` loads a 128-bit vector with `vld1q_s8`, `v_s8`
stores a register back with `vst1q_s8`, and `d_s8`/`w_s8` do the same for a 64-bit vector
(`Simd<i8, 8>`) with `vld1_s8`/`vst1_s8`. A 64-bit vector has the lane-wise entries in `d` form
and the conversions to and from 128 bits (`vmovl`, `vmovn`, `vqmovn`, `vcvt`). Its entries cover
the 128-bit lane-wise arithmetic (signed wrapping `+ - *` and negation on the
unsigned forms: GCC spells the signed ones as C arithmetic, whose overflow is undefined),
saturating, min, max, bits (`count_ones`, `leading_zeros`, `trailing_zeros`, `reverse_bits`,
`swap_bytes`, rotations), shifts (a scalar count after its check, a vector count wrapped),
float rounding, `fma`, `min_num`/`max_num` (`bsl(y == y, fminnm(fmax(x, x), y), fmax(x, x))`: `fmax`
quiets a signaling NaN, for which `fminnm` gives NaN, and the C compilers fold `x * 1.0` away; a NaN
`y` selects `x` quieted, since the C compilers may swap `fminnm`'s operands), the lane-mask
forms (`LanesToMask` sums each lane's power of two: `addv`, or three `addp` for byte lanes),
overflow masks, conversions, saturating narrowing, loads, stores, masked accesses, run-time
byte indexes (`tbl`, 16 to 64 bytes), `compress` and `expand` of up to 8 lanes (`tbl` and `tbx`
with byte indexes from a constant table indexed by the mask, 4 KiB at most) and reductions. A float
tree reduction adds the upper half
onto the lower half (`vadd_f32` of the halves): never adjacent pairs (`faddp` over four lanes,
`vaddvq_f32`), whose order differs. `dot::<i32>` of byte lanes has two entries: `sdot`/`udot`
under `[Neon, Dotprod]`, and the widened products added pairwise under `[Neon]`; the planner
takes the one with more features the build holds.

The x86_64 file has one entry per operation, lane shape and feature level whose instructions
differ: SSE2 to SSE4.2 on 128 bits, AVX and AVX2 on 256 bits (FMA, F16C, BMI where an entry uses
them), AVX-512 with the comparisons into mask bits (`CmpEq` .. `CmpGe`: the mask register is the
result), the choice by mask bits (`Choose`), masked memory, `Compress` (a `compress_store` is a
`Compress` and a masked store of the first `count` lanes), `Gather` and `Scatter` (index lanes
widened to 64 bits: a `u32` index from 2^31 is no negative offset), on 128 to 512 bits with
AVX512VL. Its helpers move a vector through unaligned loads and stores (`_mm_loadu_si128` ..
`_mm512_storeu_si512`); a GCC register type without its feature may have a lower alignment, so
the layout check of `@value` is a lower bound there. `scripts/x86gen/gen.py` generates it and `ffi/immintrin.spc` from GCC's
prototypes (`protos.py`): change the generator, not the files, and run both scripts and `fmt` (the
command is in the script's header). An intrinsic with an
immediate operand is an unsafe binding (the operand must be a constant); `std::simd::x86` takes
such operands as const parameters with a range check.

To add a backend: write the file with entries for the operations whose instructions match
the lane rule exactly, and a binding module for the header; an operation without an entry
keeps its lane loop. A backend for another architecture follows the acceptance rules and work
order of super-c-compiler-internals `references/simd-backends.md` (New instruction sets).

### Lowering planner

`src/emit/simd_plan.spc` decides each vector statement from the backend table and the effective
features of the function that holds it (the build's, with its `@target_feature`'s), and the
preferred width (`--simd-width`: 256 bits unless 512; a wider operation splits, and one that
cannot split takes the wider entry): `Native` (an entry for the lanes), `Split` (the widest entry for a power-of-two
fraction of the lanes, applied to each chunk in lane order; a reduction combines its chunks
with the lane-wise entry its definition names), or `Scalar` (the lane loop). Among usable
entries the one with the largest feature set wins (the table orders entries by it); a comparison
or choice prefers the mask-bit form (`CmpEq`, `Choose`) where the set has one. A comparison read only by one `choose` keeps its
lanes in lane-mask temporaries; one read only by `any`, `none`, `all` or `!all` (through copies
and a cast to `u64`) reduces its lane masks with `AnyLanes` or `AllLanes`; otherwise it packs
its lanes into the mask with `LanesToMask`. A choice of a stored mask unpacks it with
`MaskToLanes`. A split reads every operand before it writes a chunk, so a pointer may alias a
vector operand or the result. Entries render as `static inline` C functions, always inlined. A
build under a memory checker never plans an entry that calls a `@lane_access` binding.

### CPU detection

`std::cpu::CpuFeatures { bits: [u64; 2] }` is a set of features (bit `i`: the variant of
discriminant `i`) with `has(f)` and `contains(other)`. `std::cpu::detect` (a separate module, so
a program that does not ask links no detector) reads the machine: `features()`, `has(f)`,
`static_features()`, the set the build enables (the build constant `TARGET_FEATURES`: the
platform's baseline, the build's features and what they imply), which `features()`
always contains, `detected()`, a new OS query without the build's set, and `request(f)`: `has(f)`, and
for a feature whose register state the OS hands out on request (Linux x86_64's AMX tile data,
`arch_prctl(ARCH_REQ_XCOMP_PERM)`, once per process) whether it was granted. Detection runs
once, before `main` (an init-array entry) or at the first query, allocates nothing and takes no
lock: `sysctlbyname` of `hw.optional.arm.FEAT_*` on macOS and iOS, `getauxval(AT_HWCAP)` and
`AT_HWCAP2` on Linux and Android, `IsProcessorFeaturePresent` on Windows; a failing query means
absent. On x86_64 it reads CPUID: AVX and its successors only with OSXSAVE and the XCR0 SSE and
AVX state bits, AVX-512 also with the opmask and ZMM state bits, which macOS enables per thread
on first use, so there `sysctl hw.optional.avx512f` answers for them; AVX10 by its version leaf.
`has_level(cpu::Level::V3)` holds when every feature of the level does (`cpu::X86_64_V2` ..
`cpu::X86_64_V4`, `Level::features`). `SC_CPU_OFF=<mask>` (a test switch) reports the mask's
detected features absent; `sc_cpu_query_count()` counts the OS queries. On wasm32 `features()` equals `static_features()`: an engine rejects a
module whose features it lacks. Detection selects code only: no result of the language depends on
it, and the compile-time evaluator never reads it.

On x86_64 the build itself chooses code at run time: each function with vector code and no
features of its own gets a copy per level of `--simd-dispatch` (default `x86-64-v3` in `release`
and other profiles at opt-level 2 or more, none in `debug`, `test` and a script built without
`--profile`; `off` for none, levels the build's features hold skipped) and opens with one check per
level, the highest first: when the CPU has the level's features it calls that copy. A copy calls copies, so the check runs
once where code without the features enters vector code (a `detect::dispatch` call cost 0.3 ns more
than a direct one on an EPYC 7763), and
the copies give the same results (every `Simd` operation does on every entry). A function without
vector code, a closure and a function with closures keep one copy. The code of every function with
vector code is emitted once more per level. `SC_SIMD_LEVEL=<k>` (a test switch) sets the level the
checks read; `SC_CPU_OFF` masks what they see. `detect::dispatch` below chooses between functions a
program writes per level.

`detect::dispatch(d, table, fallback)` returns the first function of `table` (`[(cpu::Feature,
F); K]`, `F: FnPtr`) whose feature the machine has, else `fallback`, chosen once per
`detect::Dispatch` object (`static mut D: detect::Dispatch = detect::Dispatch::new();`): the
first call detects and publishes the choice with a release store, every later one is one acquire
load and the indirect call, inlined into the caller (the first call copies the table and calls the
outlined `dispatch_first`; a toolchain whose default stack protector guards that copy adds its check). Two first callers
store the same address. It is `unsafe`: the table's `@target_feature` functions coerce to `F` under
it, valid because the call checks the row's feature first, so that feature must imply every feature
its function needs (a level's function keyed by `Avx2` also needs `Fma`: key it by a feature only that
level's machines have, or check `has_level` first; a lint reports a `(feature, f)` row that misses
some); one object
serves one entry point and its one table. Each instruction set gets its own `@arch`-gated entry
point, so a table names only functions that exist there:

```superc
static mut SUM: detect::Dispatch = detect::Dispatch::new();

@arch(x86_64)
pub fn sum(data: []f32) f32 {
    let f = unsafe detect::dispatch::<fn([]f32) f32, 2>(&mut unsafe SUM, [
        (cpu::Feature::Avx512f, sum_avx512),
        (cpu::Feature::Avx2, sum_avx2),
    ], sum_sse2);
    return f(data);
}
```

### The aarch64 module

`std::simd::aarch64` holds the Arm operations with no portable meaning, over the portable
types, each needing its feature: `vdot_i32`, `vdot_u32` (`Dotprod`); `vmmla_i32`, `vmmla_u32`,
`vusmmla_i32` (`I8mm`: the 2x2 product of 2x8 byte matrices); `vqrdmlah_*`, `vqrdmlsh_*` for
`i16`, `i32` (`Rdm`); `aese`, `aesd`, `aesmc`, `aesimc` (`Aes`); `sha256h`, `sha256h2`,
`sha256su0`, `sha256su1` (`Sha2`); `eor3`, `rax1`, `xar::<N>`, `bcax` (`Sha3`); `crc32b` ..
`crc32x` and `crc32cb` .. `crc32cx` (`Crc`, from `<arm_acle.h>`); `table_lookup` over 16, 32,
48 (`[u8; 48]`) and 64 bytes (`Neon`). They have no memory effect; each calls a C intrinsic,
so the compile-time evaluator has no value for them.

### The x86_64 module

`std::simd::x86` holds the x86 operations with no portable meaning, over the portable types,
each needing its features: `madd` (`pmaddwd`, Sse2), `maddubs` (Ssse3), `sad_u8` (Sse2),
`clmul::<IMM>` (Pclmulqdq), `aesenc`, `aesenclast`, `aesdec`, `aesdeclast` (Aesni) and their
two- and four-block forms (`aesenc_x2`, `aesenc_x4`, `aesdec_x2`, `aesdec_x4`: Vaes, Avx512f),
`gf2p8affine::<B>`, `gf2p8mul` (Gfni), `dpbusd`, `dpwssd` (Avx512vnni), `permutex2var_i32`
(Avx512f), `_i16` (Avx512bw), `_u8` (Avx512vbmi), `ternarylogic::<IMM>` (Avx512f), `conflict_u32`,
`conflict_u64` (Avx512cd). They have no memory effect; each calls a C intrinsic, so the
compile-time evaluator has no value for them.

### The wasm32 module

`std::simd::wasm` holds the WebAssembly operations with no portable meaning, over the portable
types: `relaxed_madd`, `relaxed_nmadd`, `relaxed_min`, `relaxed_max` (`_f32x4`, `_f64x2`),
`relaxed_swizzle`, `relaxed_trunc`, `relaxed_dot_i8x16_i7x16_add` (each needs `RelaxedSimd`:
the result can differ between engines), and `pmin`/`pmax` (`_f32x4`, `_f64x2`), `q15mulr_sat`,
`dot_i16x8` (`Simd128`). A relaxed instruction appears only there: no portable operation
uses one.
