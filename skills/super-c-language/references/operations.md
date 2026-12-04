# Operation Semantics

This table is normative. Every scalar, pointer, atomic, and control operation has one of these
results:

| Result | Meaning |
|--------|---------|
| wraps | The result is the exact value modulo 2^N of the result type. |
| traps | The program prints a message, flushes every output stream and aborts, in every profile. |
| checked trap | Traps in a profile with overflow checks; wraps in a profile without them. |
| defined | A defined value, given in the row. |
| undefined | The program has no defined behavior. A checking mode can report it; the compiler does not. |

Compile-time evaluation (CTFE) and the compiled program give the same value or the same trap for
every operation in this file. Where the program traps, a constant evaluation is a compile error
("arithmetic overflow", "division by zero", "shift out of range"). The emitted C has no C undefined
behavior for an integer, float, or pointer-comparison operation.

An integer operation that traps on every execution is an error at the operation, in every body
(a closure and a generic body included) and every initializer: an operation over closed operands
(literals, constants, builtin limits, enum variants, `sizeof`, but no call and no build constant)
that traps, a division or remainder by a closed zero, and a shift by a closed count out of range,
whatever the other operand ("this operation is undefined behavior when executed: division by
zero"). In a `const` or `static mut` initializer the message names the item ("static 'S' cannot be
evaluated at compile time: arithmetic overflow"), used or not, and a static_assert, an enum
discriminant or an array length keeps its own message; a trap reached through a call is reported at
the item's name. A generic body is checked once, over the operations whose operands do not depend
on a type parameter, with the note that every instantiation traps. A test function, a branch a
closed condition makes dead (`if false`, `if sizeof(usize) == 4`, the right operand of
`Z != 0 && 10 / Z > 1` with `Z` zero), and code the platform filter removed are not checked; a
branch under `PROFILE` is.

## Profiles

`debug` and `test` check overflow; `release` and `bench` wrap. A
custom profile checks at `opt-level` 0 or 1 (or no `opt-level`) and wraps at 2, 3, `"s"`, and
`"z"`; `overflow-checks = true/false` overrides that (super-c-binary, "Built-in profiles").

## Integers

The rules apply to every built-in integer (`i8` to `i64`, `isize`, `u8` to `u64`, `usize`) at its
own width, and to std's `Int<N>` and `UInt<N>` where the row says so. `usize` and `isize` have the
target's pointer width (32 bits on wasm32), in compile-time evaluation too.

| Operation | Result |
|-----------|--------|
| `+ - *`, compound forms (`+=`), a loop step, `pow()` and `+ - *` of `Int<N>`/`UInt<N>` | checked trap: "attempt to add with overflow", "attempt to subtract with overflow", "attempt to multiply with overflow" |
| unary `-` of a signed MIN, `abs()` of MIN (also `Int<N>`) | checked trap: "attempt to negate with overflow" |
| unary `-` of an unsigned type | compile error ("cannot apply unary operator '-' to type 'u32'"), `-0` too |
| `/` and `%` by zero | traps: "attempt to divide by zero", "attempt to calculate the remainder with a divisor of zero" |
| signed `MIN / -1`, `MIN % -1` | traps: "attempt to divide with overflow", "attempt to calculate the remainder with overflow" (also `Int<N>`) |
| `<<`, `>>` by a negative count or by the width or more | traps: "attempt to shift left with overflow", "attempt to shift right with overflow" |
| signed `<<` in range | defined: shifts the two's complement bits; bits shifted out are lost (`-1 << 1` is -2) |
| signed `>>` in range | defined: arithmetic shift |
| bitwise `& \| ^ ~` | defined |
| comparison | defined |
| mixed widths (`u8 + u64`, `u32 + i64`) | the checker widens the operand; the operation computes at the result type |
| shift | computes at the left operand's type |

### Explicit overflow methods

Every built-in integer has these methods. They never trap and give the same result in every
profile. They are plain std source (`std/core.spc`) over the runtime's `sc_w*64` and `sc_mulo_*64`
helpers and evaluate at compile time, also inside a `const fn`.

| Methods | Result |
|---------|--------|
| `wrapping_add/sub/mul(rhs)`, `wrapping_neg()` | wraps (`u8::MAX.wrapping_add(1)` is 0, `i8::MIN.wrapping_neg()` is MIN) |
| `wrapping_shl/shr(n: u32)` | the count modulo the width (`1u8.wrapping_shl(9)` is 2); `shr` is arithmetic on signed types |
| `overflowing_add/sub/mul(rhs)` | the wrapped value and whether it overflowed: `let (r, o) = a.overflowing_add(b);` |
| `checked_add/sub/mul/div/rem(rhs)`, `checked_neg()`, `checked_shl/shr(n: u32)` | `Option`: `None` on overflow, a zero divisor, MIN / -1, a count of the width or more, or an unsigned negation of a nonzero value |
| `saturating_add/sub/mul/div(rhs)`, `saturating_neg/abs()`, `saturating_pow(e)` | clamped to `MIN` or `MAX` |
| `wrapping_/overflowing_/checked_` forms of `pow`, `div`, `rem`, `div_euclid`, `rem_euclid`, `abs`, `neg`, `shl`, `shr` | as the rows above for the same flavor |
| unsigned `wrapping_/overflowing_/checked_/saturating_add_signed(rhs)` | the unsigned value plus a signed one, in the same flavors |

Use them for every intentional wraparound: hashes, random number generators, checksums, and two's
complement bit tricks (`x & x.wrapping_neg()`).

`trailing_zeros()`, `leading_zeros()`, `trailing_ones()`, `leading_ones()`, `count_ones()` and
`count_zeros()` return `usize`; a zero input gives the bit width, and a signed value counts its two's
complement pattern. `rotate_left/right(n: u32)` take the count modulo the width; `swap_bytes`,
`reverse_bits`, `to_be/to_le/from_be/from_le` and the `to_*_bytes`/`from_*_bytes` arrays follow `ENDIAN`.

Plain `pow(e)`, `next_power_of_two()` and `next_multiple_of(m)` overflow as `*` does (trap with
overflow checks, wrap without); `div_euclid` and `rem_euclid` trap as `/` and `%` do. `ilog2`, `ilog10`
and `ilog(base)` panic on a value below 1 ("argument of integer logarithm must be positive") or a base
below 2, and a signed `isqrt` on a negative value; their `checked_` forms return `None`. `isqrt`,
`abs_diff`, `unsigned_abs`, `midpoint`, `div_ceil` and `is_multiple_of` never trap.

Floats: `to_bits`/`from_bits`, `classify` (`FpClass`), `next_up`/`next_down`, `midpoint`,
`div_euclid`/`rem_euclid`, and `maximum`/`minimum` (IEEE 754-2019: a NaN propagates, -0.0 is below
+0.0), beside `max`/`min`, which return the other operand when one is NaN.

## Conversions

| Conversion | Result |
|------------|--------|
| integer to integer `as` | wraps to the target width (sign-extends a signed source, zero-extends an unsigned one, then truncates) |
| float to integer `as` | defined: truncates toward zero and saturates; a value past either end is that end; NaN is 0 (`1e20 as i32` is 2147483647) |
| `x.to_int_unchecked::<I>()` (`f32`, `f64`; `I` an `i8` to `i64` or `u8` to `u64`; `unsafe`) | truncates toward zero in one C cast, without the saturation of `as`; NaN or a truncation outside `I` is undefined, an error in a constant, and a proof obligation in a body the prover checks |
| integer to float `as` | defined: round to nearest, ties to even |
| float to float `as` | defined: round to nearest, ties to even |
| `char` | 1 byte, unsigned (0 to 255) on every target |
| an enum or tagged-union value whose discriminant is not declared | undefined |
| a `bool` whose byte is not 0 or 1 | undefined |
| a union member read through another member of the same size, both integer or float scalars | defined: the bits reinterpreted (`f32_bits`), NaN payloads included; a constant evaluates it bit for bit |

## Valid values

A value of these types holds one of its valid bit patterns. The optimizer assumes it: a load of
such a value carries the fact (an enum's tag is at most its greatest discriminant, a `bool` is 0
or 1), and so does a call's `bool` result, an `extern "C"` function's too (the C function must
return a C `bool`), so a comparison the fact decides folds, a `switch` over every variant needs no test of
its default, and a table indexed by the tag needs no bound test. A value that breaks it is
undefined. Only `unsafe` code, `std::mem::ptr::cast_mut` and values from C can make one. An
integer cast to a plain enum (`n as Color`) checks the value outside `unsafe`: a value that is no
discriminant fails with "assertion failed" (a range test for consecutive discriminants, else one
test per variant); inside `unsafe` the cast is unchecked. A union member read as a `bool`, an
enum, a reference, a slice view or a struct with an `invariant` (or an aggregate holding one) needs
`unsafe`.

| Type | Valid values |
|------|--------------|
| `bool` | 0 and 1 |
| an enum, payload-less or tagged | its declared discriminants (an enum with a negative discriminant carries no fact); a C enum (`extern "C"`) takes every value of its C type |
| `char` | every byte: 0 to 255 (no invalid value) |
| a slice view (`[]T`, `[]mut T`) | a `ptr` that is not `null` where `len` is above 0 (only `unsafe` code can build one: a literal of the view, a union read) |
| a struct with an `invariant` | the values its invariant holds for (its methods keep it; a union read needs `unsafe`) |
| `&T`, `&mut T` | non-null, aligned to `T`, addressing a live `T` |

## Floating point

| Rule | Decision |
|------|----------|
| format | IEEE 754 binary32 (`f32`) and binary64 (`f64`) |
| rounding | round to nearest, ties to even |
| literal | rounds once from its decimal or hex text to its type (the context's type, `f32` without one); never through the other width |
| contraction | none: `a * b + c` rounds twice; only an explicit `fma` fuses, unless the build allows it (`-ffp-contract=fast`, `-ffast-math`) |
| float rewrites | none: the optimizer keeps every float operation as written, unless the build allows a rewrite (`-fassociative-math`, `-freciprocal-math`, `-ffinite-math-only`, `-fno-signed-zeros`, all of them under `-ffast-math`; super-c-binary, "Optimization levels and code-generation flags"), which may change the result's bits. `@associative_math` on a function with a body allows reassociation inside it alone (its closures too): its float sums and products may vectorize; the native build keeps it from inlining a function without it into one with it, and the C output keeps its operations as written |
| libm calls | run as written: no build folds, merges (`sincos`) or rewrites (`pow(2, x)` to `exp2(x)`) a call of a transcendental function, so every profile gives the same bits, and constant evaluation gives them where the compiler and the program use one libm. `--emit-c` writes `-fno-builtin-<f>` for the `f64` and `f32` names of the transcendental functions (`sin` .. `hypot`, `LIBM_AS_WRITTEN` in `src/build_system/build.spc`) and `-ffp-contract=off` into `__cflags`, so a C compiler keeps them too |
| `%` | the C `fmod` remainder: the sign of the dividend (`-7.5 % 2.0` is -1.5) |
| NaN sign and payload of an arithmetic result | not specified: a NaN made from operands that hold no NaN (`inf - inf`, `0.0 / 0.0`) is negative on x86-64 and positive on arm64 |
| `==`, `<` operators | IEEE: NaN is unordered, `-0.0 == 0.0` |
| `Eq`, `Ord`, `Hash` | the IEEE 754 total order (`total_key` / `total_cmp`): NaN equals itself, `-0.0` differs from `0.0`. Generic comparisons (`T: Eq`/`Ord`) and `std::math` `Vec`/`Mat`/`Quat`/`DualQuat` `==` use this order; `std::math`'s `.equal(...)` compares IEEE |

## Pointers

| Rule | Decision |
|------|----------|
| creation outside `[base, one-past]` of an object | undefined (Rust's `offset` rule, LLVM's `inbounds`): every address arithmetic stays inside its object, so the optimizer compares two addresses of one base as their offsets (`p + i < p + n` is `i < n`, the index times the element size never overflowing) and holds that addresses of different objects (two allocations, two locals, a local and a static) never alias |
| an object larger than `isize::MAX` bytes | undefined: no allocation, local or static is that large |
| a write through the result of `std::mem::ptr::cast_mut` or `from_addr_mut` while a shared borrow (`&T`, `[]T`, `str`) of those bytes is live | undefined: the optimizer keeps a shared borrow's loads across every write |
| a container's buffer (`Vector.ptr`, `Box.ptr`, `@owned` fields) reached by another path while a reference to the container is live | undefined: under a `&mut` the buffer is exclusive, under a `&` read-only, one level deep |
| a union member or `bit_cast` read that makes a value no valid bit pattern of its type gives (Valid values) | undefined; a union read of a `bool`, an enum, a reference, a slice view or a struct with an `invariant` needs `unsafe` |
| a local after its scope ends, or a value after it moved out or was dropped | dead: an access through a pointer to it is undefined. Its storage may hold another value: the optimizer gives locals whose scopes never overlap one stack slot, and drops a store into a local that nothing reads before its scope ends (a call or a panic before the end may read it while unwinding, so a store before one stays) |
| one-past pointer | can be made, compared, and subtracted; not dereferenced |
| subtraction | both pointers in one object, the distance an exact multiple of `sizeof(T)`; a zero-sized `T` traps ("pointer distance on a zero-sized element type") |
| ordered comparison (`< <= > >=`) | defined: compares addresses, across objects too (emitted as a `uintptr_t` comparison) |
| equality | defined: compares addresses |
| exposure and round trips | `p as usize` exposes the object; `n as *T` is valid for access only inside an exposed live object; a round trip in one data flow keeps the object ([Rust `with_exposed_provenance`](https://doc.rust-lang.org/std/ptr/fn.with_exposed_provenance.html)) |
| a reference from a number | an error ("a reference never comes from a number"): cast to a raw pointer, then dereference inside `unsafe`; a generic cast whose instance makes a reference from anything but a reference fails at that instance |
| zero-sized types | `p + n` is `p`; a zero-byte access touches nothing |
| dereference | the pointer is non-null, aligned, and addresses `sizeof(T)` bytes of one live object with the access permission; otherwise undefined |
| a view of another type | only a pointer casts to a pointer of another pointee type; a reference casts to a pointer to its own referent first (`(&x as *const T) as *const U`). A pointer cast from an aggregate to another element type (bytes across a nested array or a vector's lanes) is valid inside the object; the compile-time evaluator follows only a cast to the element type of an array or vector, and has no value for any other view, so it never reports one as a fault |
| strict aliasing | under `-fstrict-aliasing` (on at opt-level 2, 3, `"s"` and `"z"`, as in GCC; C's rule): an access of a scalar object through a pointer of another scalar type is undefined, a byte type (`u8`, `i8`, `bool`, `char`) excepted; scalar types of one width and kind are one type (`i32` and `u32`; `i64`, `u64`, `isize` and `usize`), a pointer is its own type, and a vector accesses its lanes' type. A union member's access may view another member (the row in Conversions). Read another type's bits through a union (`std::float::f64_bits`), a copy (`memcpy` into a local), or bytes; `-fno-strict-aliasing` makes every view defined |

## Atomics

Memory-order codes: `Relaxed` 0, `Acquire` 1, `Release` 2, `AcqRel` 3, `SeqCst` 4.

| Operation | Valid orders |
|-----------|--------------|
| load, compare-exchange failure | `Relaxed`, `Acquire`, `SeqCst` |
| store | `Relaxed`, `Release`, `SeqCst` |
| read-modify-write, compare-exchange success, fence | all five |

An order that the operation cannot take traps ("invalid memory order"). A compare-exchange
failure order stronger than its success order strengthens the success order. A constant valid
order costs nothing at run time.

## Control

| Rule | Decision |
|------|----------|
| control reaches a point the compiler marks unreachable | traps (`abort()`) |
| a `switch` on a value that is not a declared discriminant | undefined |

## Calls, allocation, and values

| Rule | Decision |
|------|----------|
| an indirect call through a value of the wrong signature | undefined |
| a call through an invalid dispatch table | undefined |
| a variadic argument of the wrong kind | undefined |
| an invalid alignment value | undefined |
| an invalid allocator alignment | undefined |
| an allocator size above `isize::MAX` | a proof error: the `requires` of `Allocator::alloc` and `realloc` |
| element count times element size above `isize::MAX` in a std container | traps ("Vector: capacity overflow", "String: capacity overflow", "Map: capacity overflow", "array_bytes: more than isize::MAX bytes") |
| a program's own `n * sizeof(T)` | follows the integer rules above |

## Traps and exit status

A runtime trap prints `super-c: <message>`; a `panic` prints `panic: <message>`. Inside a task,
`[task <id>] ` precedes the message. Then the process calls `abort()`. `SC_LEAK_CHECK=fatal` exits
with status 23 after a leak report (super-c-testing).
