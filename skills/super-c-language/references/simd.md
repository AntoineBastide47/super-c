# Vectors, Masks, Math, Matrix, and CPU Features

Prelude compiler types declared in `std/simd.spc` (`Simd<T, N>`, `Mask<N>`).

## Types and Layout

| Type | Rule | Size / Align |
|---|---|---|
| `Simd<T, N>` | `T: SimdElement` (`i8..i64`, `u8..u64`, `f32`, `f64`; not `usize`/`bool`); `N` power of 2 in `2..=64`; `sizeof(T) * N <= 64` B (512 bits) | `sizeof(T) * N`, align `max(alignof(T), min(size, 16))` |
| `Mask<N>` | `N` power of 2 in `2..=64`; lane `i` is bit `i` (bits `>= N` always 0) | `max(1, N / 8)`, align = size (`uint8_t..uint64_t`) |

- Aliases: `f32x4..f64x8`, `i8x16..u64x8`, `mask2..mask64`.
- Both are `Copy`, `Send`, `Sync`, with **no C ABI** (cannot appear in `extern "C"` or `@export`;
  pass `[T; N]` or `u64`). Vectors have no `Eq`/`Ord`; use lane comparisons returning `Mask<N>`.
- `as` between `[T; N]`/`Simd<T, N>` and `Mask<N>`/`u64` is `std`-only.

## Vector, Lane, and Mask Operations (`std/simd.spc`)

- **Construction/indexing:** `[1.0, 2.0, 3.0, 4.0]` (with expected vector type), `Simd::splat`,
  `from_array`/`to_array`, `v[i]` (place; OOB const index is compile error, dynamic traps),
  `get`/`set`, `extract::<I>()`/`replace::<I>()`, `Simd::<T, N>::LANES`, `simd::native_lanes<T>()`
  (compile-time lane count for the effective target features and `simd_width`), and opt-in
  runtime width dispatch `simd::dispatch_width`.
- **Operators:** `+ - * / %`, unary `-`, `& | ^ ~`, `<< >>` apply scalar rules per lane (trapping
  ops trap once at the lowest failing lane: `lane <i>: <msg>`). Binary ops accept a lane scalar on
  either side (`v * 3.0`, `3.0 * v`). Lane bounds: `SimdInt`, `SimdSigned`, `SimdFloat` (`std`-only).
- **Lane methods (also free functions in `std::simd`):**
  - `SimdInt`: `wrapping_{add,sub,mul,neg,shl,shr}`, `checked_{add,sub,mul}` -> `(Simd, Mask)`,
    `saturating_{add,sub}`, `min`/`max`, `leading_zeros`/`trailing_zeros`/`count_ones`,
    `rotate_{left,right}`, `reverse_bits`, `swap_bytes`, `abs_diff`, signed `wrapping_abs`,
    `widening_{add,mul}` -> `(Simd<W, N/2>, Simd<W, N/2>)`, `pairwise_add_widen`, `pairwise_dot`,
    `dot4_add` -> `Simd<i32, N/4>`.
  - `SimdSigned`: `abs`.
  - `SimdFloat`: `copysign`, `sqrt`, `ceil`, `floor`, `trunc`, `round_even`, `fma`,
    `min_num`/`max_num` (IEEE minimumNumber/maximumNumber; `-0.0`/`+0.0`), `minimum`/`maximum`
    (propagates NaN), contract-gated `min_finite`/`max_finite`,
    `is_{nan,infinite,finite,normal,subnormal,sign_negative}`, `to_bits`/`from_bits`.
  - All lanes: `equal`/`not_equal`/`less_than`/`less_equal`/`greater_than`/`greater_equal` ->
    `Mask<N>`, `clamp` (panics if `lo > hi` or NaN), `m.choose(t, f)` / `simd::choose`, `iota`.
  - Conversions (methods only): `cast`, `cast_checked`, contract-gated `cast_in_range`, `widen`,
    `narrow`, `narrow_saturating`, `narrow_wrapping`, contract-gated `narrow_in_range`,
    `bitcast::<U, M>`, `low_half`/`high_half`, `simd::concat`.
- **Contiguous memory:** `simd::load(s, start)` / `simd::store(s, start, v)` check `N` lanes
  once (`start <= len && N <= len - start`; BCE eliminates constant-`N` loop checks);
  `load_interleaved{2,3,4}` / `store_interleaved{2,3,4}` check `K * N` lanes once. Unsafe raw
  forms: `load_unaligned`/`store_unaligned`, `load_aligned`/`store_aligned`, and non-temporal
  streaming `load_nt`/`store_nt` with `simd::sfence()` (CTFE-evaluable; lower to `MEM_NONTEMPORAL`
  and `mem.sfence` in LIR).
- **Rearrangement:** constant-index `swizzle(v, idx)` / `shuffle(a, b, idx)` (checked at compile
  time, no function values), `simd::slide<const K: usize>(a, b)`, dynamic `swizzle_or_zero`/
  `swizzle_checked`, `swizzle2_or_zero`/`swizzle2_checked` (2-vector byte LUT), `reverse`,
  `rotate_lanes_{left,right}`, `interleave_{low,high}`, `deinterleave_{even,odd}`, `zip`/`unzip`,
  `unsafe interleave_rows4`, `compress`, `expand`.
- **Reductions:** integer `reduce_{add,mul}` (mod 2^W), `reduce_{add,mul}_checked` (`Option<T>`),
  `reduce_{min,max,and,or,xor}`, `arg_{min,max}`; float `reduce_{add,mul}_ordered` (starts at
  `-0.0`/`1.0`), `reduce_{add,mul}_tree` (halves), `reduce_{min_num,max_num,minimum,maximum}`,
  `arg_{min_num,max_num}` (`Option<usize>`); `simd::dot::<A>(a, b)`. Float reductions preserve
  their declared order.
- **Masked / partial memory:** `load_or` (never traps), `load_masked`/`store_masked`,
  `gather`/`scatter` (`I` is `u32`/`u64`; highest active lane wins on scatter collisions),
  `compress_store` (returns count; elements in `start+count..start+N` may be overwritten if
  within slice), plus unsafe `gather_unchecked`, `gather_ptr`/`scatter_ptr`,
  `load_masked_ptr`/`store_masked_ptr`. Safe forms check every active lane before any access;
  inactive lanes never touch memory.
- **Masks (`Mask<N>`):** `splat`, `from_array`/`to_array`, `get`/`set` (no `m[i]`, not a bool
  condition), `& | ^ ! ~ == !=`, `any`/`all`/`none`/`count`/`first_set`/`last_set`,
  `to_bits`/`from_bits`/`from_bits_truncate`.

## Approximate SIMD (`std::simd::approx`)

Opt-in raw-hardware and approximate free functions (`std/simd/approx.spc`, free functions only;
never `const fn`, rejected in CTFE and `lint --const`, never used in `src/` or `std/simd/math/`).
Every function is safe, trap-free, and UB-free (including under `--emit-c`), while edge-case
results (NaNs, signed zeros, out-of-range conversions, OOB swizzles, FMA contraction, reciprocal
precision, horizontal association order) follow the target ISA:

- `min`, `max`, `clamp`, `mul_add`, `mul_sub`
- `rcp`, `rcp_nr`, `rsqrt`, `rsqrt_nr`, `div`
- `trunc_to_i32`, `trunc_to_u32`, `trunc_to_i64`, `trunc_to_u64`
- `reduce_min`, `reduce_max`, `reduce_add`, `reduce_mul`
- `narrow`, `swizzle`

## Approximate Math (`std::math::approx`)

Opt-in non-bit-exact math free functions (`std/math/approx.spc`, excluded from `std/math/all.spc`;
free functions only, never `const fn`, safe and trap-free including under `--emit-c`). Reciprocal,
FMA-contraction, and min/max edge-case behavior follows `std::simd::approx` on the target ISA;
vector elementary functions delegate to `std::simd::math::fast`:

- Reciprocal and normalization: `rcp`, `rcp_nr`, `inversesqrt`, `div`, `normalize` (`Vec`, `Quat`,
  `DualQuat`), `normalized` (`&LargeVec`)
- Hardware min/max and FMA: `min`, `max`, `clamp`, `mul_add`, `mul_sub`, `mix`, `dot`, `reflect`,
  `mul` (`Mat4 * Vec4`, `Mat4 * Mat4`, `Quat * Quat`, `Quat * Vec3`, `DualQuat * DualQuat`)
- Quaternion interpolation: `nlerp`, `slerp` (quintic counter-warp, `< 4e-4 rad` max error)
- Vector elementary (`Vec<f32|f64, 2|3|4>`): `sin`, `cos`, `tan`, `exp`, `exp2`, `log`, `log2`,
  `pow`, `atan2`

## Vector Math (`std::simd::math`)

Portable, branch-free elementary functions over `Simd<f32|f64, N>` (bit-identical across targets,
NaN payload aside). Coefficients in `std/simd/math/coeffs_*.spc` are generated (never hand-edit).

| Class | Module | Bound | Notes |
|---|---|---|---|
| `precise` | `std::simd::math` | 1.0 ULP | C Annex F, subnormals in/out; only class with methods (`v.exp()`) |
| `balanced` | `std::simd::math::balanced` | 3.5 ULP | C Annex F, subnormals in/out (free functions only) |
| `fast` | `std::simd::math::fast` | rel 2^-11 (f32) / 2^-22 (f64) | Restricted trig/exp/hypot ranges; may flush subnormals |

Functions: `exp`, `exp2`, `exp10`, `expm1`, `log`, `log2`, `log10`, `log1p`, `pow`, `powi`,
`cbrt`, `hypot`, `sin`, `cos`, `tan`, `sincos`, `asin`, `acos`, `atan`, `atan2`, `sinh`, `cosh`,
`tanh`, `asinh`, `acosh`, `atanh`, plus `erf` (`precise`) and `erfc` (`precise`/`balanced`).

## Matrix Products (`std::simd::matrix`)

Row-major operations (`mul_f32`, `mul_f64`, `mul_add_f32`, `mul_f16`, `mul_bf16`, `mul_i8`,
`mul_i16`, `mul_u8i8`, `transpose_f32`). Float products match ordered FMA chains bit-for-bit;
integer products sum modulo 2^32; slice length mismatches panic. Dispatches automatically to
portable SIMD, SME2 (`ffi/sc_sme.spc` on aarch64), or Linux AMX (`ffi/sc_amx.spc` on x86_64
when `detect::request(cpu::Feature::AmxInt8)` succeeds).

## Target Features, CPU Detection, and Arch Modules

CPU features select instructions only; lane results and traps never change.

- **`@target_feature([cpu::Feature::X, ..])` / `@target_feature(cpu::X86_64_V3)`:** safe to call
  when caller holds those features; otherwise needs `unsafe` after `std::cpu::detect::has` on
  x86_64/aarch64 (compile error on wasm32, externs, `@always_inline`). Invalid on `@export`,
  conformance methods, and closure bounds `F: fn(..)`; no CTFE value.
- **`std::cpu::detect`:** lock-free, allocation-free startup detection (`features`, `has`,
  `has_level`, `static_features`, `detected`, `request`). Test overrides: `SC_CPU_OFF`,
  `SC_SIMD_LEVEL`.
- **`std::cpu::topology`:** Tier-1 allocation-free cache and core topology query (`topology`,
  `logical_cores`, `physical_cores`, `cache_line_size`, `llc_bytes`, `llc_bytes_per_core`,
  shared-LLC `SiblingGroup`s; also re-exported via `std::platform::cpu`).
- **`detect::dispatch(d, table, fallback)` (`unsafe`):** caches first supported function pointer
  (`F: FnPtr`) in a `static mut D: detect::Dispatch` with release/acquire atomics. Each table
  row's feature must imply all features its function requires (lint checked).
- **Arch-specific modules (no CTFE value):** `std::simd::aarch64` (`std/simd/aarch64.spc`),
  `std::simd::x86` (`std/simd/x86.spc`), and `std::simd::wasm` (`std/simd/wasm.spc`; `RelaxedSimd`
  also appears on `SIMD_APPROX_*` `@simd_impl` entries in `std/simd/backend/wasm_ext.spc`).
- **Backends & planner:** for `x86_64` backend edits, use `scripts/x86gen/gen.py` (never
  hand-edit `std/simd/backend/x86_64.spc` or `ffi/immintrin.spc`). Compiler backend internals live
  in `super-c-compiler-internals`
  ([simd-backends.md](../../super-c-compiler-internals/references/simd-backends.md)).
