# Vector Backends and the Lowering Planner

Source of truth: `src/ir/cpu_features.spc`, `src/emit/simd_plan.spc`, `std/simd/backend/`,
`src/emit/cemit/`, and `src/lir/lower/`. Language contract: `super-c-language`
([simd.md](../../super-c-language/references/simd.md)).

## Feature Set (`src/ir/cpu_features.spc`)

- `CPU_FEATURES` is append-only; row `i` is bit `i` of `CpuFeatureSet { w: [u64; 2] }` and the
  discriminant of `std::cpu::Feature`. `IMPLIED` is closed at compile time by Warshall's
  algorithm.
- `Package.features` holds the build's closed set (`bsys::features_for` from `build.toml` +
  `--target-feature`, defaulting to `baseline(target, arch)`). `Package.simd_width` (256/512)
  sets preferred AVX-512 width.
- A function's effective set is `Package::fn_set(m, f)` (build set + `@target_feature`, closed;
  build set only on wasm32). `Package.fn_union` joins all functions' sets and feeds
  `lir::ir::Package.vec_max` and the TU cache header hash.
- `push_c_flags` and `push_target_attr` emit `-march`/`-mcpu`/`-m*` flags and C `target`
  attributes (`SC_TGT_A64` on arm64) for `--emit-c`.

## Feature Checking, Clones, and Multiversioning

- **Checking (`check_feature_calls`, `src/driver/emit/core.spc`):** calling a `@target_feature`
  function whose features the caller lacks requires `unsafe` (hard error even inside `unsafe`
  for wasm32, externs, and `@always_inline` callees). `@export`, `main`, tests, and benches
  cannot require non-baseline features. Feature functions cannot satisfy closure bounds, and Core
  IR inlining never splices a callee whose features the caller lacks (`IJ_NOT_FN`).
- **Feature clones:** functions containing vectors (or looping into vector callees) with no
  explicit features are cloned on demand under a caller's wider feature set (`<sym>__fs<hex>`).
- **Run-time dispatch (`--simd-dispatch`):** computes `Package.simd_levels` (off by default at
  opt-level 0/1, on bare scripts, and when build features exceed the target baseline via
  `--target-cpu`/`--target-feature` without an explicit `--simd-dispatch`) and loads
  `ffi/sc_cpu.spc` (`sc_cpu_words`). Both `std::simd` functions (`<sym>__fs<hex>`) and
  LIR auto-vectorized bodies (`<sym>.__vl<tier>`) dispatch via `__sc_simd_lv` (initialized once
  at startup by `__sc_simd_init` from `sc_cpu_words` and `SC_SIMD_LEVEL`). `lir::inline` and
  `codegen::place::strip_dispatch` strip redundant checks inside specialized copies; native
  codegen emits zero-frame dispatch stubs (`C_UGE` / `C_EQ`) on x86-64 and ARM64.
- **LIR auto-vectorizer multiversioning (`src/lir/run.spc`):** passes per-tier `Cpu` facts
  (`Package.simd_tiers`) from `src/emit/cemit/core.spc` into LIR without coupling to `std::simd`.
  When loop vectorization (`LoopOpt.vec_done`) or profitable SLP (`slp_cand`) fires on a baseline
  body, `Run::build_tier_clones` optimizes distinct winning higher tiers under each tier's `Cpu`
  (gated by `vec_codegen_differs` / `slp_tier_worth`), `Run::materialize_tiers` emits `.__vl<tier>`
  clones with ABI parity and wraps the entry in `__sc_simd_lv` dispatch, and `dedup_dispatch` /
  `merge_funcs_jobs` collapse identical tier bodies.
- **Multi-tier portability contract (intentional feature, not a gap):** keeping separate runtime
  tier clones behind `__sc_simd_lv` — x86-64 (`x86-64-v2`, `x86-64-v3`, `x86-64-v4`) and ARM64
  (`linux_a64` `+lse,+rcpc`, `+dotprod,+fp16`, `+sve`, `+cssc`; 2-tier `android_a64` / `win_a64`)
  — ensures portable binaries run the best matching SIMD tier on every CPU instead of falling back
  to baseline. Leave multi-tier dispatch intact; do not collapse tiers or treat dispatch overhead
  as a backend defect. To keep generation fast and code size small without sacrificing portability:
  - C emission (`src/emit/cemit/`) loads `__sc_simd_lvl()` once per dispatch prologue and uses
    compile-time per-body tier pruning (`body_tier_mask`) so bodies whose SIMD ops have identical
    plans across adjacent tiers skip redundant `__fs*` clones and snap calls to the highest
    emitted tier `<= self.fs`.
  - Post-opt function merging (`merge_funcs_jobs` in `src/lir/opt/pkg_xform.spc`) merges identical tier
    bodies safely across `Cpu` levels (`lo.within(hi)` when `!cpu_differs_for_body`), redirecting
    the higher-feature clone to the wider-compatibility lower-feature body.
- **Scalar copy levels:** native codegen clones hot loops or small bodies (`<= COPY_SMALL`, 64 insns)
  up to `COPY_MAX` (384 insns) per scalar level (`CPU_SCALAR`: x86-64-v3 POPCNT/LZCNT/BMI1/BMI2/MOVBE/FMA;
  arm64 LSE/RCPC/CSSC) when instruction savings meet `COPY_GAIN` (8).

## Backend Table (`std/simd/backend/<arch>.spc` and `<arch>_ext.spc`)

- Loaded lazily by `loader::load_prelude` (loading `<arch>.spc` and its companion `<arch>_ext.spc`
  when present) only when the build has features and a non-prelude module names vectors or calls
  the SIMD-accelerated slice routines (`.sort`, `.is_sorted`, `.sort_stable`, `.sort_stable_in`,
  `.sort_stable_in_place`, `.select_nth_unstable`), recorded in `Ast.names_vectors`
  (`Package::names_vectors` skips prelude modules), so non-vector, non-sorting programs pay
  nothing. Emits no unit of its own.
- `build_simd_table` collects `@simd_impl` entries sorted by `(key, -feature_count, decl)` and
  rejects duplicate `(key, feature_set)` entries. Key encodes `(op, lane_ty, res_ty, lanes)`. On
  wasm32, `RelaxedSimd` on `@simd_impl` is permitted only for `SIMD_APPROX_*` ops
  (`src/typechecker/typechecker/`).

## Lowering Planner (`src/emit/simd_plan.spc`)

`simd_plan::plan(table, fs, checked, op, t, r, n, width)` chooses in order:
1. `PF_NATIVE`: entry for `n` lanes <= `max_bits` (256 on AVX-512 unless `simd_width == 512`)
   covered by `fs` (largest feature set first).
2. `PF_SPLIT`: widest entry for `n / 2^k` lanes (lane-wise ops and combinable reductions).
3. `PF_NATIVE` past `max_bits` if no split exists (e.g., 512-bit `compress`).
4. `PF_SCALAR`: scalar lane loop.

`SC_SIMD_SCALAR=1` disables planning; `SC_SIMD_TRACE` reports operations falling back to scalar.

## Rendering Contracts (`src/emit/cemit/`, `src/lir/lower/`)

- **Language semantics over raw instructions:** backend entries must preserve language rules
  (float tree reduction order, quiet NaN behavior surviving C compiler folds, unsigned ops for
  signed wrapping so C avoids UB).
- **Masks and checks:** comparisons stay in lane-mask temporaries (`CmpXxLanes` -> `ChooseLanes`/
  `AnyLanes`/`AllLanes`) when possible (AVX-512 uses mask-bit entries directly). Masked memory,
  gathers, and scatters check active lanes before touching memory; `compress_store` uses fast
  whole-chunk shuffle stores when `N` elements fit after `start`, with a checked rare tail path.
- **Entry headers (`--emit-c`):** rendered lazily as `static inline always_inline` in
  `__sc_t/__sc_si_<name>.h`; unused entries are never written. Constant swizzles/shuffles use
  `__builtin_shufflevector`. Without backend entries, `vec_fusion` fuses consecutive lane loops.
- **Native LIR (`src/lir/lower/`):** uses the same chunk splitting; same-lane-count `Simd::cast`
  lowers to native LIR vector conversion ops; float `min_num`/`max_num` lower to whole-vector LIR
  ops so `lir::opt` drops redundant NaN checks; prover vector `requires` facts propagate via
  `FKNOWN_KEY` (`VOP_NUMBER`, `CV_UNCHECKED`, `VOP_UNCHECKED`, `CP_NO_PANIC`) to erase NaN,
  saturation, `clamp`, and `swizzle_or_zero` OOB guards; `SIMD_APPROX_*` ops lower through
  `@simd_impl` entries or trap-free LIR fallbacks (non-CTFE; `--emit-c` uses UB-free `__sc_f2i_*`
  for `SIMD_APPROX_TRUNC`); checked gathers and scatters emit a single vectorized bounds compare
  before unchecked vector ops (`SIMD_GATHER_UNCHECKED`, `VOP_UNCHECKED`).

## New Instruction Sets and Architecture Decisions

Add a fixed-width backend only when: (1) a user/client asks, (2) the compiler already targets
`--arch=`, and (3) a CI/local runner executes conformance tests.

Order for an accepted ISA `A`:
1. Append rows to `CPU_FEATURES` and `std::cpu::Feature` in matching order.
2. Add `@arch(A)` binding module `ffi/<header>.spc` with `@value` register types,
   `@target_feature`, and exact `@reads`/`@writes` byte counts.
3. Add `std/simd/backend/<A>.spc` (`@simd_impl` entries stating every semantic gap restored).
4. Add lock-free, allocation-free OS detection in `ffi/sc_cpu.spc`.
5. Add `--emit-c` flags/attributes in `src/ir/cpu_features.spc` (`push_c_flags`, `push_target_attr`).
6. Add `std::simd::<A>` only for non-portable ops with a named client.

**Current decisions:** only `x86_64`, `aarch64`, and `wasm32` have backends.
- **SVE/SVE2 and AVX-512 masked tails:** SVE has no `@simd_impl` entries (scalable width does not
  fit fixed `Simd<T, N>`); native loop vectorization uses `VOP_PRED`/`FOLD_PRED` on arm64 SVE
  16-byte NEON masked loads/stores and on x86-64 AVX-512 opmask (`k1`) masked remainders up to 64
  bytes (`Isa.vector_copies` is 2 on `x86_64`, 4 on `aarch64`).
- **SME / AMX:** matrix outer products live in `ffi/sc_sme.spc` and `ffi/sc_amx.spc` for
  `std::simd::matrix` (`_tile_*` intrinsics marked impure so `lir::opt` never reorders them).

## Tests

`tests/simd/`: `target_feature_test.spc` (enums vs tables, diagnostics), `simd_plan_test.spc`,
`simd_entry_test.spc` (every entry vs scalar loop), `simd_gaps_test.spc`, `simd_x86_test.spc`,
`simd_aarch64_test.spc`, `simd_wasm_test.spc`, and `multiversion_test.spc`.
