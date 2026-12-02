# Super-C Type System Reference

## Scalar Types

| Type | Size | Description |
|------|------|-------------|
| `bool` | 1 byte | `true` / `false` |
| `char` | 1 byte | C `char`, unsigned (0 to 255) on every target (`'x'` is a `char` literal; `b'x'` is a `u8` byte literal) |
| `i8` `i16` `i32` `i64` `isize` | 1/2/4/8/ptr | Signed integers |
| `u8` `u16` `u32` `u64` `usize` | 1/2/4/8/ptr | Unsigned integers |
| `f32` `f64` | 4/8 | IEEE-754 floats |
| `c32` `c64` | 8/16 | C `_Complex` floats |
| `void` | 0 | Unit type |
| `never` | 0 | Bottom type (`@noreturn` calls): converts to any type; an operator operand of it takes the other operand's type; no method applies to it |

Every integer and float type has the associated constants `MIN` and `MAX` (Rust's values; a
float's are its most negative and largest finite values; `isize`/`usize` follow the target's
pointer width). They are usable in constants, `static_assert`, const generic arguments (`U<u64::MAX>`
as `U<{u64::MAX}>`), array lengths and patterns, and literal-only arithmetic and patterns read them as
the literal of their value: `let i = i32::MAX + 1;` is the `i64` 2147483648, `let i: i32 = i32::MAX +
1;` is an error, and `0..=i64::MAX` against a `u64` is a `u64` range.

Every segment of a path in a type position (a let, a parameter, a return, a field, a cast, a sizeof,
a type argument) names a type: `let x: u64::MAX` is "expected a type, found constant 'u64::MAX'",
`u64::FOO` and `m::Foo::U` are "no type 'FOO' in 'u64'" and "no type 'U' in 'm::Foo'", and a variant
is "expected a type, found variant 'E::A'". Only a struct literal names a variant after its enum
(`E::A { x: 1 }`).

Builtin types are **nominal**: `i32` is not an alias for anything. `int` is not a
builtin; there is no implicit integer type. `str` is a prelude struct (a borrowed
`(ptr, len)` view), not a builtin.

## Numeric Literals

```superc
42              // i32 (default integer; i64, then u64, when the value does not fit)
42u8            // u8 suffix
1.0             // f32 (default float; f64 when the value is past the f32 range)
1.0f32          // f32 suffix
0xFF            // hex
0b1010          // binary
0o77            // octal
0x1.8p3         // hex float
b"hello"        // []u8 (byte string)
```

Lossless widening is implicit (`i32 → i64`, `f32 → f64`). Explicit `as` for narrowing or
cross-kind casts.

Literal-only arithmetic (unsuffixed literals under `+ - * / %`, the integer-only `& | ^ << >>`,
unary `-` and parentheses) is computed in one type, at compile time and at run time alike:

- With an expected builtin type (a declared binding, a parameter, a return type, the other operand)
  every operand takes it: `let z: i64 = 2000000000 * 2;` is 4000000000, `let b: u8 = 2 + 3;` is a
  `u8`. A literal outside that type is an error (`let x: i32 = 0x80000000;`: "integer literal is out
  of range for 'i32'"); an overflowing step is the error of any integer overflow (`let i: i32 =
  2147483647 + 1;` and `let x: u32 = 0 - 231;`: "this operation is undefined behavior when executed:
  arithmetic overflow"), and a negation typed unsigned is rejected (`let x: u32 = -1;`: "cannot apply
  unary operator '-' to type 'u32'"). A suffix pins its literal the same way (`2000000000i32 * 2` is an
  error).
- Without one the type is the first of `i32`, `i64` and `u64` in which no step overflows
  (`2000000000 * 2` and `2147483647 + 1` are `i64`, `9223372036854775807 + 1` is `u64`, `1 << 40` is
  `i64`, `1 << 31` stays the `i32` -2147483648); a value none holds is an error ("integer constant
  expression does not fit in 'i32', 'i64' or 'u64'"). `-9223372036854775807 - 1` and
  `-9223372036854775808` are the `i64` minimum, `-2147483648` the `i32` one; a negated suffixed
  literal reaches its type's minimum too (`-128i8`, `-9223372036854775808i64`). Library integers (`Int<N>`, `UInt<N>`) are never
  selected; a declared one converts the builtin result.
- A float expression is `f32`, or `f64` when a step passes the f32 range (`1e39`, `1e30 * 1e10`), at
  either end: a nonzero value that rounds to 0 in f32 is past it too (`1e-50`, `0x1p-1030`,
  `1e-30 * 1e-30`); past the f64 range, or past a declared or suffixed type's (`let x: f32 = 1e-50;`,
  `1e-50f32`), it is an error ("float literal is out of
  range for 'f32'", "float constant expression is out of range for 'f32'", "float literal does not
  fit in its suffixed type").
- An integer literal never becomes a float and a float literal never an integer (Rust's rule):
  `1 + 2.0`, `(1 / 2) * 2.0`, `1.5 * 2`, `y * 2` with `y: f64`, and `let f: f32 = 1;` are
  "mismatched types" errors; write `2.0`.

## Matchertext Literals

`M"(..)"`, `M"[..]"` and `M"{..}"` are raw string literals: the content between the outer
matchers is verbatim (no escapes, quotes allowed), and its ASCII matchers `()`, `[]`, `{}` must
match ("mismatched matchers in matchertext literal"). Without holes the literal is a `str`
(`M"(a<b)" == "a<b"`).

A delimiter chain of nested matcher pairs between `M` and `"` turns on interpolation: the
chain's openers start a hole and its closers end it (`M{}"(n={n})"`, `M[]"(a{b} [x])"`,
`M{{}}"(..{{x}}..)"`). Pick a chain the verbatim text does not contain. The literal becomes a
`String`, built as `format()` builds one. A hole whose value can carry matcher bytes (strings,
chars, `Format` values) goes through `sugar_mt_splice` (std/string.spc), which panics when the
value's ASCII matchers do not match, so no value can break the literal's structure. The check
is a byte scan with no UTF-8 validation. `format()` and `print` arguments are not checked.

## Arithmetic Semantics

[operations.md](operations.md) is the normative table of every scalar, conversion, float, pointer,
atomic and control operation: whether it wraps, traps, gives a defined value, or is undefined, and
the explicit `wrapping_*`, `checked_*`, `overflowing_*` and `saturating_*` methods.

## Struct Layout

C layout rules (not auto-rounded to power-of-2), with the fields in layout order: by alignment,
largest first, stable (equal alignments keep their declared order). Every size is a multiple of its
alignment, so no padding falls between fields: the size is the field sizes' sum rounded up to the
largest alignment. The order is computed per generic instance, after substitution. Tuples (prelude
`Tuple2`..`Tuple8`) and the payload fields of each enum variant follow the same rule. Zero-sized
fields take no storage. The emitted C struct lists its members in layout order.

These keep the declared order (C layout):

- unions;
- `@packed` structs (use them for wire formats);
- header types (a `struct` or `union` of an `extern "C"` block): it lists every member of the C
  type, Super-C computes its layout by the same rules, and the build checks it against the
  header (see `super-c-ffi`, Header Types);
- every struct and enum that an `extern` function signature or an `@export` function reaches by
  value or through a pointer, reference, slice, array, function type, tuple or generic argument, with
  the types of their fields and payloads;
- every struct and enum an `extern "C"` call's argument points to when the parameter is `*void` or
  the argument is a C variadic one, with the types of their fields and payloads. A pointer stored
  in a variable or passed through a Super-C function first is not followed (see `super-c-ffi`,
  Field Order). A type of a module the std prelude loads keeps the layout the prelude gives it: user
  code does not change it;
- `@ordered` structs.

`@ordered` on a field keeps it in the first positions, in declared order with C padding; the other
fields follow by alignment, with no gap filling after the `@ordered` fields. A field may be
`@ordered` only if every field before it is ("field 'c' is '@ordered', but field 'b' before it is not:
ordered fields are a prefix of the struct"). Tag the first field when code casts a pointer to the
struct into a pointer to that field (a header embedded first). `@ordered` where the order is kept
already (on a union, a header type or a `@packed` struct, or on a field of one, or of an `@ordered`
struct) is an error. Named payload fields of an enum variant take the same field rule; a variant takes
no tag.

```superc
struct S { a: u8, b: u64, c: u16 }       // b @0, c @8, a @10: 16 bytes (C order: 24)
@ordered
struct P { tag: u8, value: u64 }         // tag @0, value @8: declared order
struct Node { @ordered hdr: Header, more: u64, tag: u8 }  // hdr @0, then by alignment
```

Declared order still drives struct literals, diagnostics, reflection field lists (`f.offset` gives the
real offset) and the derived `Ord`, `Hash` and `Format`. Use `@align(N)` for cache-line alignment.
Verify sizes with `static_assert(sizeof(T) == N, "...")`.

No type may exceed the target's `isize::MAX` bytes ("the type '..' is too large for the target"),
nor an array `u32::MAX` elements ("array length N exceeds the maximum of 4294967295").

## Pointers and References

| Syntax | Meaning |
|--------|---------|
| `*const T` | Immutable raw pointer |
| `*mut T` | Mutable raw pointer |
| `*T` | The same type as `*const T` |
| `&T` | Shared reference (borrow-checked) |
| `&mut T` | Exclusive reference (borrow-checked) |
| `sizeof(T)` | Byte size |
| `alignof(T)` | Alignment |

Raw-pointer operations require `unsafe`. Reference operations are safe. `&T` and `*const T`
lower to `const T*` in C; `&mut T` and `*mut T` lower to `T*`, and a `&mut T` parameter to `T *restrict`: the
C compiler assumes nothing else reaches the referent during the call. A parameter the body writes
(a `mut` one, or one a self tail call stores into) is a plain `T*`: C leaves a store of one
`restrict` parameter's value into another undefined. Unsafe code that
reaches a live `&mut` referent through another path (a raw pointer, a second reference)
while the call runs is undefined behavior. A by-value `[]mut T` parameter is exclusive the same
way: function `f` is defined as `f__r`, which takes it as `T *restrict` and a `size_t` length,
and every direct call passes `s.ptr, s.len`. `f` itself keeps the struct ABI (`SliceMut__T`) and
calls `f__r`: function values, vtables, `@export` and a call whose view argument is a call
result reach `f`. `&T` and `[]T` parameters take no `restrict`: unsafe code may write their
referent through a const-cast `&Self` or another raw pointer (the compiler writes `Ast` through
`module_ast_const(m) as *mut Ast`), and a measured `restrict` on them gained nothing. `&&T` and `&&x` are two references (`& &T`,
`&(&x)`). Indexing a reference to an array (`r[i]` for `r: &[T; N]`) indexes the array, with
the array's rules; it assigns only through `&mut`.

## Generics, Closures, Interfaces, and `dyn`

Moved to [generics-and-interfaces.md](generics-and-interfaces.md).

## Enums

Payload-less enums lower to C `enum`. Payload-bearing enums lower to tagged unions.

A niche enum keeps its discriminant in its payload and has no tag: an enum of exactly two
variants without explicit discriminants, one without payload and one with a single payload
that is a reference (`&T`, `&mut T`) or a std `Box` of a value that is not `dyn`, neither of
which is ever null. A null pointer in the payload is the variant without payload, so
`Option<&T>` and `Option<Box<T>>` are the size of a pointer, and the all-zero value is that
variant. A function pointer is no niche: C may pass a null one. A payload of an integer pattern type
with a value outside its range is a niche too: that value is `none` (0, else the one above the
range, else the one below), so `Option<u32 is 1..>` is 4 bytes and `Option<u8 is 0..=254>` 1. A
payload of a variant pattern type is one too: its tag is always the variant's, so another variant's
tag is `none`, and a niche enum's word always or never holds its own `none`
(`Option<Shape is Rect { .. }>` and `Option<Option<u32 is 1..> is Some(_)>` are their payload's size).
A payload-less variant may take an explicit discriminant, a constant expression that may
name constants and other enums' variants; a variant without one takes the previous
discriminant plus one. The discriminant is the tag in memory and in the C tag enum, and
matches, reflection (`VariantInfo.tag`) and the derived `Ord` use it. Two variants of one
enum with the same discriminant, or a discriminant outside the i32 range, are errors
(an `extern "C"` enum is C's and is exempt).

```superc
enum Result<T, E> {
    Ok(T),
    Err(E),
}
```

## Pattern Types

A pattern type is a base type with a pattern every value of it matches: a built-in integer with a
range (`u32 is 1..`, `usize is 0..N`, `i8 is -5..=5`; each bound a literal, a constant or a const
parameter), or an enum with one variant whose payload is only wildcards (`Option<T> is Some(_)`,
`Shape is Rect { .. }`, `Shape is Circle(..)`). It has the base's representation. A value of it
converts to the base implicitly, and an operation gives the base (`x + 1` is `u32`). Into it: the
same pattern type or a narrower constant range, a constant that matches (checked at once: "this
value does not match"), or any other value of the base, which the prover must show matches on its
path ("cannot prove that this value matches its pattern type", with an input that breaks it); an arm
or an `if` that tests the value is such a path. `x op= y` into one is checked the same way. A local
keeps its type at every point: no flow narrowing.

`x as? T` is `Option<T>`: `Some` when `x` matches pattern type `T`. A value of a variant pattern type
reads its payload without a `switch`: `c.0`, `r.w`. A parameter, a result, a field or a read through
a reference of a pattern type is a fact for the proofs and for the optimizer, and an index of type
`usize is 0..N` into `[T; N]` needs no bounds check. A pattern type is a type argument too
(`Vector<usize is 0..N>`, `Option<Shape is Rect { .. }>`); the base holds no reference. A proved
`requires` that compares a parameter with a constant gives the optimizer the parameter's range.
`-fno-prove` and `-fcontract-checks` check each conversion the checker does not decide at run time.

```superc
fn get<const N: usize>(a: &[u32; N], i: usize is 0..N) u32 {
    return a[i];   // no bounds check
}
```

## Tuples

First-class values, 2 to 8 elements ("a tuple has at most 8 elements: use a struct"). Lower to the
prelude `Tuple2`..`Tuple8`, which the compiler builds (the module `__std::tuple`; `std/tuple.spc`
only places it), and which conform to `Eq`, `Ord` (lexicographic), `Hash`,
`Clone`, `Default` and `Format` when every element does, field by field, so a tuple is a map key and
sorts. Diagnostics write a tuple type as `(A, B)`.

```superc
let t = ((1, true), 2);
let a = t.1;          // access by index
let b = (t.0).1;      // nested access needs parens
let c = switch t {    // tuple patterns: nested patterns, literals, `_`, `mut` bindings
    ((1, true), n) => n,
    ((_, _), _) => 0,
};
```

A tuple pattern `(p0, p1, ..)` also works in `if let` and `while let`; the element count must
match the tuple's arity.

`t.0.1` lexes `0.1` as a float ("nested tuple access needs parentheses: write '(t.0).1'"). This
is deliberate: do not add dot-number lexing. A return list `(A, B)` returns the tuple `(A, B)`.

## Unions

Untagged, C-compatible.

```superc
union Value { pub i: i64, pub f: f64 }
```

Owning unions without an explicit `Free` impl are a compile error.

## Type Aliases

```superc
type CharClass = Array<u8, 256>;
```

Alias-extends are **nominal**: `extend CharClass { .. }` adds methods to the alias as a
distinct type.

A generic alias expands with its arguments substituted, at any nesting depth and across
modules; defaults, const parameters and lifetimes apply as on a struct:

```superc
type Q1<T> = Pair<T, T>;
type Q2<T> = Q1<Q1<T>>;        // Q2<i32> is Pair<Pair<i32, i32>, Pair<i32, i32>>
type Arr3<T> = Array<T, 3>;
```

The argument count must match the alias's parameters (after defaults): "'Q' takes 1 generic argument
but 2 were supplied", as for a struct or an enum. A generic alias
cannot be an `extend` target; extend the aliased type. A cyclic alias is an error.
