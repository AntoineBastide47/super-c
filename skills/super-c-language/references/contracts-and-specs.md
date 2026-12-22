# Contracts, Ghost Code, Specifications, and Struct Invariants

## Contracts

Clauses follow a signature before the body (`requires C`, `ensures C` / `ensures |r| C`, `r.0` for
several results,
`decreases E`, `panics if C`) or a `while`/`loop`/inline-range `for` header (`invariant C`,
`decreases E`). Clauses must be pure (only `const fn`, no writes, no drops; error 537).

- **Static checking (error 538):** proved on every build unless `-fno-prove` (counterexamples
  printed when found). Proves callee `requires`, return `ensures`, loop invariants, termination
  `decreases` (>= 0 and strictly decreasing across recursive cycles/loops), and absence of traps/
  panics/overflows outside `panics if`. Without `-fcontract-checks`, contracts emit zero code.
- **Interfaces and `@trusted`:** interface methods may declare `requires`/`ensures` (conformances
  weaken `requires`, strengthen `ensures`, and imply interface `panics if`; a call at a concrete type
  assumes its conformance's `ensures`). `Ord::cmp` may write statics (not heap/parameter memory);
  a generic `cmp` call preserves heap/parameter memory and drops invariant-bearing statics. Functions
  with `requires` cannot be used as function values. `@trusted` allows unchecked `ensures` on externs,
  bodiless spec/lemma axioms, or intrinsic wrappers (body obligations still check).
- **`@prove_exhaustive`:** proves a non-generic body (<= 65,536 inputs of `bool`/int/unit-enum/
  ref, max call depth 48, 2^26 steps total) by CTFE over all inputs satisfying `requires`. Rejects
  target-dependent ops (NaN bits, non-exact libm, fast-math, pointer identity, `int` > 64-bit).
- **`@refines(target)`:** binds a non-ghost function with a body (e.g. `@arch`, `@target_feature`,
  portable `Simd<T, N>`, or branchless scalar variants) to one canonical contracted `fn` or
  `spec fn` with a body of matching signature, generics, and bounds (error 582 on self, lemmas,
  interface/conformance items, generic `extend` blocks, cycles, or uncontracted non-spec targets).
  Refining a `spec fn` checks that the return value equals the `spec fn` call (lane-by-lane for
  `Simd`/`Mask`) and exposes that equivalence to callers; refining a contracted `fn` inherits its
  `requires`/`ensures`/`panics if` when omitted (or checks weakening/strengthening) and forwards
  the target's proved entry facts to LIR.
- **Clause design:** state the exact precondition the body needs (never arbitrary constants); if
  unbounded, propagate as `panics if` or omit clauses. Std containers keep full `view()`/`entries()`
  specs on core methods (`SliceMut`, `Vector`, `Deque`, `Map`, `Set`, `BTreeMap`, `BTreeSet`, and
  `BinaryHeap` sorts, heap operations, selection, and `partition_dedup` carry `seq_perm`/`seq_sorted`/
  `seq_stable`/`seq_heap` contracts), bit-level `words_view()`/`has()` contracts on `BitSet` and
  `BitVec`, length/capacity/iterator specs on `Hive` and `PackedEnums`, byte/bounds/exactness specs
  on `str::is_valid_utf8`, `std::text::utf16`, `std::mem::volatile`, `std::mem::endian::write_le`/
  `write_be`, `i32::pow_int`, `u32`/`i32::sqrt_int`, and all built-in `isqrt`/`checked_isqrt`
  widths (`u8`–`u64`, `usize`, `i8`–`i64`, `isize`), proved SIMD sort/partition/select paths in
  `std::slice`, bounds/`panics if`/lane-equivalence/transpose contracts in `std::simd` and
  `std::simd::matrix`, `const fn` interface/domain/range/algebraic contracts in `std::math`
  (transcendental ULP approximations stay on differential tests), and
  length-only specs on remaining complex methods (`retain`, predicate dedups).
- **Prover model:** exact integers up to 512 bits (`u128`/`i128`/`UInt<N>`/`Int<N>`), bit-level
  SAT refutation for bitops/shifts/wrapping/rotates, IEEE-754 circuits and cross-operation laws for
  `f32`/`f64`/`Float<E,F>` (honoring `-fassociative-math`/`-freciprocal-math`/`-ffp-contract=fast`/
  `-fno-signed-zeros`/`-ffinite-math-only`; `to_int_unchecked` generates a proof obligation; pure
  `f32`/`f64` intrinsics count as terminating and read-only in ghost code; `sqrt` exponent/normal
  preservation, `sqrt`–square duality, 1-ULP `sqrt(b)^2` round-trip, `mul`/`div` sign and `a / a`,
  and exact integer–float `itof`/`ftoi`/product/sum bridges), `Simd<T, N>` and `Mask<N>` per-lane
  terms for integer and float lanes at concrete and symbolic `N` (lane ops, `splat`, slice
  `load`/`store`/`gather`, `load_unaligned`/`store_unaligned`, comparisons, `choose`,
  `min`/`max`/`min_num`/`max_num`, `abs`/`sqrt`/`fma`/`copysign`/rounding, `bitcast`, constant
  shuffles, `swizzle_or_zero`, `swizzle2_or_zero`, widening/pairwise integer ops, interleaved
  loads/stores, contract-gated `min_finite`/`max_finite`/`cast_in_range`/`narrow_in_range`,
  conditional postconditions on `std::simd::approx` deterministic subdomains (`min`/`max`/`clamp`,
  `trunc_to_*`, `swizzle`), bit-to-lane `Mask` ops, and `type_info` type-identity reasoning
  (proved vector `requires` facts also forward to LIR to erase redundant NaN/saturation/OOB guards;
  unmodeled trapping lane ops fail in contracted bodies), blanket generic `spec fn` dispatch and
  local-only `&mut self` `const fn` interface framing, struct fields, constant
  arrays/views, non-null pointer arithmetic, and congruence closure. Raw memory where the path shows
  the access inside: reads/writes through a slice's `ptr` and typed `memcpy`/`memmove` on `[]mut T`
  slices, `@owned` blocks, and inline arrays update their elements, `ptr::read_unaligned`/
  `write_unaligned` are the bytes in target order, a `[]mut`-lent array or `as_mut_slice` relinks
  its view after the call, `reads_only` getters returning a `cell_free` `&T` into an immutable
  parameter's `@owned` block (`Box::get`) keep `@owned`-block framing across calls, `cell_free::<T>()`
  splits generic walks into `UnsafeCell`-free and general cases, fresh `alloc`/`dealloc` calls
  preserve caller `[]mut` slices, `[T; (N + 63) / 64]` has that length, and `ensures |r| r == None`
  fixes the variant.

## Ghost Code

Ghost code (`spec fn`, `lemma`, clauses, `assert P by { B };`, `calc { ... }`, lemma call statements
`l(x)`, `v.l(x)`, `T::l(v, x)` including built-in and `Mask`/`Simd` type paths, `ghost` statements)
is proved and never emitted (even under `-fcontract-checks`).

- `calc { e0 OP e1 [by ...]; OP e2 [by ...]; }` writes an optional explicit equational/relational
  proof chain inside `lemma`, `assert ... by`, or `fn` bodies (`OP` is `==`, `<=`, `<`, `>=`, or
  `>`; `<`/`<=` cannot mix with `>`/`>=` in one chain). Each step may add `by unfold(spec_fn)`
  (1-step unfold of a `spec fn`), `by rewrite(e1, ...)` (lemma calls/equations), `by { ... }`
  (local ghost block), or omit `by` for automatic proving; the final relation `e0 OP_total en` is
  assumed after the block. `calc`, `unfold`, and `rewrite` are contextual identifiers.

- `int` and `nat` (`>= 0`) are arbitrary-precision ghost-only integers (`+ - * / %`, comparisons,
  truncating `/` and `%`; `nat < 0` is an overflow obligation).
- `spec fn` is a terminating mathematical function (no loops, unfolds once per call). `lemma` has
  no return type; recursion with `decreases` is induction, `if`/`switch` is case split.
- In ghost code, every check/index/div/panic is an obligation; calls to terminating `const fn`s
  unfold their bodies (loops up to 2048 blocks; a function terminates when its loops are bounded
  `for` ranges or under its own `decreases`), and `==`/`!=` work structurally on any type
  without `Eq`. Interfaces may declare bodiless `spec fn`s implemented per conformance, and lemmas
  (`Eq::equiv_trans`) each conformance proves or takes by default.
- `@opaque spec fn` hides its body: other proofs see an unknown function; a lemma whose clauses call
  it unfolds it (state facts about it once, as lemmas).
- `[pub | pub(package)] ghost name: T` in a struct (not an enum variant) is a field only ghost code
  reads and writes (`ghost c.k = 1;`, `ghost unsafe (*n).g = e;`, `unsafe { ghost (*n).g = e; }`);
  it has no storage.

## Specifications

Valid only in ghost code (error 551):
- `a ==> b` (right-associative implication, weakest precedence).
- `forall i in a..b { E }` / `exists i in a..=b { E }`: bounded integer ranges; instantiated via
  body triggers or explicit `std::spec::quant::trigger(e)`. `-fcontract-checks` executes loops.
- `old(e)`: entry-state value in `ensures`/invariants/ghost code (must be `Copy` under
  `-fcontract-checks`).
- `ghost let mut x: T = ...;` / `ghost x = ...;`: ghost-only `Copy` locals (erased from codegen).
- `std::spec::seq::Seq<T>`: functional finite sequence (`empty`, `len`, `s[i]`, `push`, `update`,
  `subrange`, `concat`, `take`, `skip`, `utf8`), plus `seq_count`, `@opaque seq_perm`, `seq_sorted`,
  `seq_heap`, `seq_filter_equiv`, and `seq_stable`. `view()` maps `Vector`, `String`, `str`, `[]T`,
  and `[]mut T` to `Seq`; core mutating methods and `xs[i] = x` update the model automatically.
- `std::spec::dict::Dict<K, V>`: functional finite map (`empty`, `has`, `get` with `requires d.has(k)`,
  `insert`, `remove`), equal to another with the same keys and the same value at each.
- `std::spec::arith`: proved nonlinear lemmas (`mul_*`, `pow2*`, `div_mod`, `mod_*`).

## Struct Invariants and `@owned` Blocks

- `invariant E` clauses sit between a struct header and `{ ... }`, reading only private or
  `pub(read)` non-`UnsafeCell` fields. Compiled as spec method `invariant(self: &S) bool`. A struct without its
  own `invariant` in the same file as an invariant-bearing field inherits the conjunction of those
  fields' invariants; an autoref `&mut` call to a sole invariant-bearing field relies on the callee's
  unwind checks.
- Assumed outside the defining file and on entry/call results inside it; proved at returns, calls,
  drops, panic points, cancellation safepoints, and pointer writes (except `Free::free`).
- `std::spec::seq::block(p)` models the allocation behind an `@owned` raw-pointer field `p` as a
  `Seq` (bounds-checked on `self.ptr[i]`, sized by `alloc`/`realloc`/`null`).
- For proved heap ownership (`owns`), reference counts (`@counter`), and `static mut` invariants,
  see [heap-proofs.md](heap-proofs.md).
