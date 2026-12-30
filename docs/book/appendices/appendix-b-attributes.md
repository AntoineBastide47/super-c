# Appendix B: Attributes Reference

Every built-in `@attribute` in Super-C, grouped by purpose.

## Conditional Compilation & Targets

| Attribute | Applies to | Meaning |
|---|---|---|
| `@platform(macos \| linux \| windows \| wasm \| ios \| android)` | Items, imports, `extend`/`extern` members | Compiles item only on matching OS (`!` negates, `\|` unions) |
| `@arch(x86_64 \| aarch64 \| wasm32)` | Items, imports, `extend`/`extern` members | Compiles item only on matching CPU architecture |
| `@when(C)` | Items, imports, `extend`/`extern` members | Gates on boolean build constants (`TEST`, `LOCKDEP`, `OVERFLOW_CHECKS`) |
| `@target_feature([...])` | Functions | Enables ISA features (e.g. `cpu::Feature::Avx2`, `cpu::X86_64_V3`) for this function |

## Codegen, Layout & Optimization

| Attribute | Applies to | Meaning |
|---|---|---|
| `@ordered` | Structs | Keeps fields in exact declaration order (C ABI layout) |
| `@packed` | Structs | Removes alignment padding between fields |
| `@align(N)` | Structs / fields | Raises minimum alignment to power-of-2 `N` bytes |
| `@inline` / `@always_inline` / `@noinline` | Functions | Controls function inlining |
| `@cold` | Functions | Marks function as rarely executed (optimizes caller layout) |
| `@tail_recurse` | Recursive functions | Compile-time guarantee that self-tail calls compile to a jump |
| `@tail_call` | Functions | Compile-time guarantee that direct/mutual/indirect tail calls compile to sibling jumps |
| `@noreturn` | Functions | Function never returns normally |
| `@used` | Functions / statics | Prevents dead-code stripping even if unreferenced |
| `@no_const` | Types / functions | Marks item ineligible for CTFE (`const fn`) |
| `@fmt.skip` | Items / blocks | Exempts code from `super-c fmt` reformatting |

## Safety, Verification & Crypto

| Attribute | Applies to | Meaning |
|---|---|---|
| `@prove_exhaustive` | Non-generic `const fn` | Exhaustively verifies `ensures` over all inputs satisfying `requires` via CTFE (≤ 65,536 inputs) |
| `@refines(target)` | Functions | Proves equivalence / contract refinement against `target` (`fn` or `spec fn`) |
| `@opaque` | `spec fn` | Hides body from other proofs unless explicitly unfolded in lemmas |
| `@trusted` | `extern`, `spec fn`, `lemma`, `fn` | Trusts declared contract axioms without body verification (flagged by `super-c audit`) |
| `@constant_time` | Functions | Verifies post-optimization machine code has no secret-dependent branches, addresses, or variable-time ops (enables ARM64 `PSTATE.DIT`) |
| `@counter("guard")` / `@counter_lock` | Struct integer fields | Linear reference-count verification (`rc_share`) for heap proofs |
| `@owned` | Raw-pointer struct fields | Links pointer field to `std::spec::seq::block(p)` ghost model |

## Interop, FFI & Low-Level Placement

| Attribute | Applies to | Meaning |
|---|---|---|
| `@link("lib")` / `@link("-L... -l...")` | `extern "C"` blocks / modules | Passes linker library or flags once for all importers |
| `@export("c_name")` | Functions | Pins exact external C symbol name and prevents dead-stripping |
| `@import("c_name")` | Functions inside `extern "C"` | Binds Super-C name to a differently-named C symbol |
| `@reads(p, bytes)` / `@writes(p, bytes)` / `@lane_access` | `extern "C"` / `@intrinsic` | Documents exact pointer side effects for optimizer and prover |
| `@unsafe(safe)` / `@unsafe(naked)` / `@unsafe(link_section = "...")` | Functions / `static mut` | Low-level safety attestations, naked assembly functions, custom linker sections |

## Derives, Custom Attributes & Testing

| Attribute | Applies to | Meaning |
|---|---|---|
| `@derive(Copy, Clone, Eq, Ord, Hash, Format, Default)` | Structs / Enums | Synthesizes standard interface conformances |
| `@attribute(targets = [...], repeatable = bool)` | `Copy` structs | Declares a typed custom attribute inspectable via `Reflect::` |
| `@test` / `@test(should_panic, timeout = N)` | Functions | Marks a forked unit/integration test |
| `@test_init` / `@test_free` (`(global)`) | Functions | Per-test value fixture or suite-wide global fixture setup/teardown |
| `@bench` | Functions | Marks a benchmark run by `super-c bench` |
