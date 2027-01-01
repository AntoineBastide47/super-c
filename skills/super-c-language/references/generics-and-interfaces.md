# Generics, Closures, Interfaces, and Trait Objects

## Generics and Const Generics

Monomorphized (`fn id<T>(x: T) T`, `struct Pair<A, B>`, `Array<T, const N>`, turbofish
`Pair::<i32, bool>`, method turbofish `x.m::<u8>(3)`).

- **Ownership of `T`:** unbounded `T` owns (moves on use, drops on exit/return/`?`/cancellation;
  `T: Copy` copies; `F: fn(..)` copies; `F: fn move(..)` owns; scalar instances emit zero drops).
- **Const generic rules:** const args keep their parameter's full type range (`u64`, `usize`,
  enum). Braced expressions (`{N - 1}`) evaluate step by step; overflow, bit-losing shift, or
  negative inexact division fails at instantiation (including through type aliases). Narrower
  const params widen into wider ones, never reverse. Qualified constants (`F<u64::MAX>`,
  `F<Foo::K>`, `F<D::Y>`, `F<W::<u8>::K>`, `F<m::B>`) work bare or braced. Symbolic array lengths
  (`[T; N]`) fold at instantiation.
- **Generic and keyed extends:**
  - Extend params must appear in the target or interface args (`extend<const N: usize> f32 as Mul<V<N>>`).
  - Blanket conformances (`extend<T: Lane> T as Twice`) apply to conforming types (conformances
    only, never `Free`, no overlapping conformances whose args and bounds meet).
  - Target args solve bare params, exact concrete args, or invertible single-param const forms
    without division (`F<{N + 3}>`, `F<{2 * N}>`). Nested param patterns (`W<Vector<T>>`),
    multi-param forms, or repeated params are errors. `Free` must list params in order.
  - Plain extends cannot define duplicate item names for any overlapping instance; conformances
    may share names with plain extends (plain wins on equal tie-break for concrete calls; bound/
    `dyn` calls use the conformance).
  - Associated constants on generic extends require explicit instance args (`W::<u8>::K`) unless
    disjoint extends disambiguate by expected type.
- **Bounds, operators, and associated types:**
  - Bounds check exact interface args (`T: I<bool>`, `T: Add<i32, Output = T>`), `where` clauses,
    and superinterfaces.
  - Operators (`+ - * / % & | ^ << >>`, unary `- ~`, `op=`, `==`/`!=` via `Eq::eq -> bool`,
    `<`..`>=` via `Ord::cmp -> i32`, indexing via `Index`/`IndexMut`, range slicing via
    `index_range`/`index_range_mut`, slice patterns via `SeqIndex<T, S>: Index<T, S> + Len`,
    custom pattern views via `MatchView::view -> Self::View`) dispatch through conformances on
    aggregates, builtins with custom RHS (`extend f32 as Mul<V>`), and bounded type params.
  - Interface methods may be generic (`fn conv<U: Num>(self: &Self) U`); they are dyn-compatible
    unless a method bound or `where` clause mentions `Self`.
  - `Self::` names the implementing type (or implementor in defaults).

## Closures and Function Types

| Form | Meaning |
|---|---|
| `\|x: i32\| x * 2` / `fn(x: i32) i32 { .. }` | Closure / anonymous function |
| `fn(i32) i32` / `for<'a> fn(&'a i32)` | Function pointer type (no captures, structural) |
| `F: fn(i32) i32` / `F: fn move(i32) i32` | Generic callable bound (borrows vs owns captures) |
| `dyn fn(i32) i32` / `Box<dyn fn(i32) i32>` | Structural dyn callable |

- Function pointers are structural (`fn(i32)` == `fn(i32) void`), substitute across generics,
  support tuple/fixed-array returns, and cast to/from `usize` (from `usize` requires `unsafe`;
  `FnPtr` marker admits function pointers only). Naming an `unsafe fn` or non-`safe` extern needs
  `unsafe`.
- **Function-type lifetimes:** elided inputs get fresh call lifetimes; `for<'a>` ties positions;
  enclosing lifetimes fix them; elided result copies the sole input (max 126 call-bound / 127
  outer lifetimes). Function conversions follow Rust lifetime subtyping and variance (covariant
  `&'a`, contravariant `fn(&'a)`, invariant `&mut`/`*mut`/interface args).
- **Captures:** read copies by value (arrays copy whole); mutated non-`Free` captures implicitly
  take `&mut` (not `Sync`); `Free` captures move into owned closures or borrow (`&`/`&mut`) under
  plain `F: fn(..)` bounds.

## Interfaces and `@derive`

```superc
interface Shape {
    fn area(self: &Self) i32;
    fn tag(self: &Self) i32 { return 0; }
}
extend Circle as Shape {
    pub fn area(self: &Circle) i32 { return 3 * self.r * self.r; }
}
```

- `sealed interface` (e.g. `pub sealed interface I { .. }`) restricts `extend T as I` conformances to
  the defining file; other files may still use `I` in bounds and `dyn I`.
- Conformance blocks define only that interface's members (put superinterface methods in their
  own conformance block and helpers in a plain `extend`).
- `@derive(I, J)` on structs/enums expands to empty conformances carrying generic/lifetime bounds
  and `@platform`/`@arch`/`@when` gates (invalid on unions). Always use `@derive` instead of
  empty `extend T as I {}`.
- Prelude defaults (`Clone`, `Default`, `Eq`, `Ord`, `Format`, `Hash`) walk fields/variants
  (enums define `clone`/`default`; unions also `eq`/`cmp`; custom `eq` requires custom `hash_into`).
  `Format` also provides a defaulted `fmt_into(self: &Self, out: &mut String)` streaming method
  used by `format`/`format_into`/`println` to format directly into output buffers without
  allocating temporary strings.

## Trait Objects (`dyn`)

2-word fat pair `{data, vtable}` in three spellings: `&dyn I`, `&mut dyn I`, `Box<dyn I>`
(deep-frees via `__free` in vtable).

- `&'a dyn I` follows `&'a T` lifetime rules (covariant in `'a`, invariant in interface args);
  owned `Box<dyn I>` holds only `'static` borrows.
- Generic interfaces erase with exact arguments (`&dyn I<bool>`). Vtables include superinterface
  methods and support implicit or `as` upcasts to superinterfaces with matching arguments.
  `&Box<dyn I>` dispatches directly and borrows as `&dyn I`.
- **Dyn-compatibility:**
  - By-value `self: Self` methods are allowed and callable on owned `Box<dyn I>` (consuming the
    box and freeing its allocation without double-dropping `Self`); calling them through `&dyn I`,
    `&mut dyn I`, or `&Box<dyn I>` is rejected.
  - Generic methods (`fn foo<U>(...)`) are allowed via closed-world whole-program vtable slots
    when no method generic bound or `where` clause mentions `Self`.
  - `Self` in return types is allowed in erasable positions: `Self` (implicitly boxes to
    `Box<dyn I>`, tied to receiver lifetime), `&Self`/`&mut Self` (`&dyn I`/`&mut dyn I`),
    `Box<Self>` (`Box<Self, A>` where `A: Default`), and recursively inside `Option`, `Result`,
    tuples, and multi-returns. Tuple and fixed-array returns are allowed.
  - Rejected: `Self` in non-receiver parameters, `Self` in generic method bounds/`where` clauses,
    non-erasable `Self` return containers (`*const Self`, `[Self; N]`, `&&Self`, `Vector<Self>`,
    user structs), conflicting/`Self`-mentioning superinterface args, and duplicate method names
    across the hierarchy. Static methods (no receiver) stay static-only and are omitted from
    vtables.
