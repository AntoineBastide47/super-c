# Type Inference Rules

Normative local inference rules (`tests/frontend/infer_test.spc` locks behavior and known gaps).

## Scope

Inferred only inside one function, method, const initializer, or closure body:
- Local types, expression types, unsuffixed numeric literals, generic call/struct/enum args,
  untyped closure params/returns (from expected fn type), and exact linear const-generic lengths.
- **Signature barrier (never inferred):** function/method params and returns, item/global types,
  generic parameter lists and bounds.

## Literal Defaults

- Unsuffixed integers default to `i32` (else `i64`, then `u64` if larger). Unsuffixed floats
  default to `f32` (deliberate, never change to `f64`; uses `f64` only past `f32` range).
- Literal-only arithmetic (`+ - * / % & | ^ << >>` and unary `-`) types as one unit against
  expected builtin type, else smallest of `i32`/`i64`/`u64` (or `f32`/`f64`) without overflow.
  Integer and float literals never mix.
- Suffix (`5u64`, `1.5f64`) pins type; base prefix (`0xFF`) and `-` do not. Negated literals
  never take unsigned types and accept signed minimums (`-128i8`, `-2147483648`).
- Context wins before defaults: typed operands, `&`/`&mut` pointees (`map.get(&1)`), value
  `if`/`switch`/blocks beside typed operands, nested array literals, range peers (`0u8..15`), and
  generic calls fixed only by literals. Literals > 64 bits require a wide context or suffix.

## Safe Conversions (Ranked Best to Worst)

Recorded once as typed facts; never remove `const`, add mutability, widen lifetimes, change
ownership, or make raw pointers from safe refs (nested type positions require exact equality
unless variance permits):

1. Exact type equality.
2. Reference adjustment (`&mut T` -> `&T`, auto-deref via `deref`/`deref_mut`).
3. Builtin scalar widening (`bt_widens`: same-sign widening, unsigned -> wider signed, `f32` ->
   `f64`; never int -> float).
4. Unsized coercions (array -> slice, `&x`/`&mut x` via `AsStr`/`AsSlice`/`AsSliceMut`, `&T` ->
   `*const T`, ptr -> `*void`, concrete -> `dyn`, `Box<T>` -> `Box<dyn I>`).
5. Literal adaptation.
6. Explicit `From`/`widen` conformances.

Widening and pointer coercion matrices are pinned in `tests/frontend/typechecker_test.spc`; do
not change them without asking.

## Branch Joins

- With expected type: each `if`/`switch`/`break value` branch coerces independently.
- Without expected type: branches must agree after `Never` absorption, unsuffixed-literal
  adoption, and `null` adoption. No implicit LUB (`if c { 1i32 } else { 2i64 }` is an error).

## Generic, Struct/Enum, Const, and Closure Inference

- **Evidence order (all must agree; conflicts error; order-independent):**
  1. Explicit turbofish (leading params; lifetimes bind none).
  2. Receiver instance arguments.
  3. Value argument types (including top-level array->slice, ref->ptr, callback `fn` bounds).
  4. Expected result type.
  5. Declared interface bounds (`T: I<A>` with known `T`, including blanket conformances).
  6. Declared defaults, then literal defaults (unsuffixed literals do not bind params early; if a
     literal's default fails a bound, picks the sole fitting numeric type of its class).
- **Generic structs/enums/arrays:** infer from expected type (expanding aliases first), payload/
  field values, then defaults. Array literals push expected element type into constructors,
  closures, nested arrays, numeric expressions, and generic fn values.
- **Const generics:** bind bare params (`[T; N]`, `&[[u8; C]; R]`) and single-variable exact
  linear forms; multi-variable or non-linear forms require explicit args.
- **Closures:** untyped params/return come from expected fn type (checked once after generic
  params resolve); standalone untyped closures error.

## Overloads and Ambiguity

Viable candidates (matching turbofish count, arity, receiver/extend bounds; operators restrict to
their prelude interface conformance when present) rank lexicographically:
1. Fewer safe conversions (rank above)
2. Fewer ref/deref adjustments
3. Fewer literal defaults
4. Fewer generic defaults
5. More exact parameter matches
6. More specific receiver/interface relation

Ties break by expected result type, then a sole plain-`extend` (inherent) candidate over
conformances; source order never breaks ties. Remaining ties are ambiguity errors.

## Error Types, Deferred Locals, and Limits

- **Error type (`TYPE_ERROR`):** compatible with every type and bound, suppresses cascade errors.
- **Deferred locals:** unannotated `let` with open generic holes (`Vector::new()`, `None`, `_`)
  binds holes from later body uses, then re-checks the body once with solved annotations. `_` is
  valid only in `let` annotations and call type args.
- **Limits:** max 8 generic type parameters per item, max 8 tuple elements, max 32 overload
  candidates (`TC_MAX_CANDIDATES`).

## Current Engine Deviations (`tests/frontend/infer_test.spc`)

- Unmodeled conversions fall back to first-use binding (order-sensitive); nested invariant
  conflicts keep first binding for the compatibility pass to report.
- Candidate scoring currently uses arity, ref-adjustment, and exact-match components (literal/
  generic default counts not yet scored).
- Method candidates first score unchecked argument types, re-checking non-contextual arguments
  once on a tie before applying expected-result and inherent tie-breakers.
- No spill storage above 8 generic type parameters.
