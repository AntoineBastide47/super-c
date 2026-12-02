# Contracts, Ghost Code, Specifications, and Struct Invariants

## Contracts

Clauses follow a signature before the body (`requires C`, `ensures C` / `ensures |r| C`,
`decreases E`, `panics if C`) or a `while`/`loop`/inline-range `for` header (`invariant C`,
`decreases E`). Clauses must be pure (only `const fn`, no writes, no drops; error 537).

- **Static checking (error 538):** proved on every build unless `-fno-prove` (counterexamples
  printed when found). Proves callee `requires`, return `ensures`, loop invariants, termination
  `decreases` (>= 0 and strictly decreasing across recursive cycles/loops), and absence of traps/
  panics/overflows outside `panics if`. Without `-fcontract-checks`, contracts emit zero code.
- **Interfaces and `@trusted`:** interface methods may declare `requires`/`ensures` (conformances
  weaken `requires`, strengthen `ensures`, and imply interface `panics if`). Functions with
  `requires` cannot be used as function values. `@trusted` allows unchecked `ensures` on externs,
  bodiless spec/lemma axioms, or intrinsic wrappers (body obligations still check).
- **`@prove_exhaustive`:** proves a non-generic body (<= 65,536 inputs of `bool`/int/unit-enum/
  ref, max call depth 48, 2^26 steps total) by CTFE over all inputs satisfying `requires`. Rejects
  target-dependent ops (NaN bits, non-exact libm, fast-math, pointer identity, `int` > 64-bit).
- **Clause design:** state the exact precondition the body needs (never arbitrary constants); if
  unbounded, propagate as `panics if` or omit clauses. Std containers keep full `view()` specs on
  core methods and length-only specs on complex methods (sorts, dedups, `retain`).
- **Prover model:** exact integers up to 512 bits (`u128`/`i128`/`UInt<N>`/`Int<N>`), bit-level
  SAT refutation for bitops/shifts/wrapping/rotates, IEEE-754 circuits for `f32`/`f64`/`Float<E,F>`
  (honoring `-fassociative-math`/`-freciprocal-math`/`-ffp-contract=fast`/`-fno-signed-zeros`/
  `-ffinite-math-only`; `to_int_unchecked` generates a proof obligation), struct fields, constant
  arrays/views, non-null pointer arithmetic, and congruence closure.

## Ghost Code

Ghost code (`spec fn`, `lemma`, clauses, `assert P by { B };`, lemma call statements, `ghost`
statements) is proved and never emitted (even under `-fcontract-checks`).

- `int` and `nat` (`>= 0`) are arbitrary-precision ghost-only integers (`+ - * / %`, comparisons,
  truncating `/` and `%`; `nat < 0` is an overflow obligation).
- `spec fn` is a terminating mathematical function (no loops, unfolds once per call). `lemma` has
  no return type; recursion with `decreases` is induction, `if`/`switch` is case split.
- In ghost code, every check/index/div/panic is an obligation; calls to terminating `const fn`s
  unfold their bodies (loops up to 2048 blocks), and `==`/`!=` work structurally on any type
  without `Eq`. Interfaces may declare bodiless `spec fn`s implemented per conformance.

## Specifications

Valid only in ghost code (error 551):
- `a ==> b` (right-associative implication, weakest precedence).
- `forall i in a..b { E }` / `exists i in a..=b { E }`: bounded integer ranges; instantiated via
  body triggers or explicit `std::spec::quant::trigger(e)`. `-fcontract-checks` executes loops.
- `old(e)`: entry-state value in `ensures`/invariants/ghost code (must be `Copy` under
  `-fcontract-checks`).
- `ghost let mut x: T = ...;` / `ghost x = ...;`: ghost-only `Copy` locals (erased from codegen).
- `std::spec::seq::Seq<T>`: functional finite sequence (`empty`, `len`, `s[i]`, `push`, `update`,
  `subrange`, `concat`, `take`, `skip`, `utf8`). `view()` maps `Vector`, `String`, `str`, `[]T`,
  and `[]mut T` to `Seq`; core mutating methods and `xs[i] = x` update the model automatically.
- `std::spec::arith`: proved nonlinear lemmas (`mul_*`, `pow2*`, `div_mod`, `mod_*`).

## Struct Invariants and `@owned` Blocks

- `invariant E` clauses sit between a struct header and `{ ... }`, reading only private
  non-`UnsafeCell` fields. Compiled as spec method `invariant(self: &S) bool`.
- Assumed outside the defining file and on entry/call results inside it; proved at returns, calls,
  drops, panic points, cancellation safepoints, and pointer writes (except `Free::free`).
- `std::spec::seq::block(p)` models the allocation behind an `@owned` raw-pointer field `p` as a
  `Seq` (bounds-checked on `self.ptr[i]`, sized by `alloc`/`realloc`/`null`).
- For proved heap ownership (`owns`), reference counts (`@counter`), and `static mut` invariants,
  see [heap-proofs.md](heap-proofs.md).
