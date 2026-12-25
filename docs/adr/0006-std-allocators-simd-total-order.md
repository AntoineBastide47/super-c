# 0006: Standard Library Allocators, Total Float Order, and SIMD Tiers

Status: Accepted

## Context

The Super-C standard library provides zero-overhead containers, deterministic hashing/sorting,
portable SIMD transcendental math, and reflection-driven data layouts (`SoA`/`AoSoA`). These APIs
expose fundamental semantic choices that affect every collection, algorithm, and target backend.

## Decision

1. **Stateful by-value `Allocator` protocol with ZST handling:** Containers parameterize over an
   allocator implementing `Allocator` (`std/interfaces.spc`, `std/alloc/`) passed and stored by
   value (with `Global` as the zero-sized default). Zero-sized allocations (`size == 0`) return
   aligned non-null sentinel pointers without calling OS/heap routines.
2. **IEEE `totalOrder` for `Eq`/`Ord`/`Hash` on floats:** Built-in float operators (`==`, `<`)
   follow IEEE 754 semantics (`NaN != NaN`, `-0.0 == +0.0`), whereas `f32`/`f64` trait
   implementations of `Eq`, `Ord`, and `Hash` (`std/float.spc`) follow IEEE 754 `totalOrder` so
   floats work soundly as `Map`/`Set` keys and in deterministic sorting.
3. **Portable `@simd_impl` and Remez math tiers:** Vector kernels dispatch across x86-64, AArch64,
   WebAssembly, and scalar fallback via `@simd_impl` (`std/simd/`). Transcendental math provides
   explicit accuracy tiers (`std/simd/math.spc`, `balanced.spc`, `fast.spc`) backed by
   machine-generated Remez minimax tables (`tools/simd_math/gen.spc` -> `std/simd/math/coeffs_f32.spc`,
   `coeffs_f64.spc`).
4. **Reflection-backed SoA/AoSoA layouts:** `std/collections/soa.spc` uses compile-time type
   reflection (`std/reflect.spc`) to derive struct-of-arrays and AoSoA field layouts without
   external proc-macro code generators.

We rejected global-only implicit allocation, panicking float `Ord`, and hand-tuned per-ISA
transcendental polynomials because they limit embedded/arena use, break generic containers on
floats, and drift in accuracy across targets.

## Consequences

- Allocator implementations must handle zero-sized requests and alignment guarantees uniformly.
- Callers comparing floats in generic `Eq`/`Ord` contexts observe `-0.0 < +0.0` and deterministic
  `NaN` ordering, distinct from raw `<`/`==` operators.
- Numeric tables in `std/simd/math/coeffs_{f32,f64}.spc` must only change via
  `tools/simd_math/gen.spc` and stay byte-equal to generator output.

## Invariants

- `Allocator` handles ZST allocations without heap traffic across `std/alloc/` and all `std/collections/` containers (`std/interfaces.spc`, `std/alloc/arena.spc`, `std/vector.spc`, `std/map.spc`).
- `f32`/`f64` `Eq`, `Ord`, and `Hash` satisfy reflexivity, transitivity, and `a == b => hash(a) == hash(b)` via IEEE `totalOrder` (`std/float.spc`).
- `tools/simd_math/gen.spc` reproduces `std/simd/math/coeffs_f32.spc` and `std/simd/math/coeffs_f64.spc` byte-for-byte (`tests/cli/vector_math_tools_test.spc`).
- `std/collections/soa.spc` layout offsets agree with compiler reflection metadata (`std/reflect.spc`).
