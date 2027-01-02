# Compiler Stages Reference

Execution order of `run_package` (`src/driver/emit/`). On incremental native builds,
`try_fast_package` (`src/driver/emit/`, `src/driver/ws_image.spc`) runs ahead of full
workspace compilation to replay unchanged modules from `.ws_image` when its safety gates pass.
Env-gated verification passes are no-ops in normal builds.

## 1. Load: Lex + Parse (`src/module/loader/`, `src/lexer/`, `src/ast/parser/`)

- Discovers modules from the root file's imports (`project root` -> manifest `src/` -> `std/` ->
  `ffi/`). Sorts directory entries for deterministic `ModuleId`s. Parallel under `--jobs`
  (`par_discover`) with deterministic import-order replay (`par_replay`).
- **Lexer:** byte-driven over NUL-padded `String` (`SOURCE_PAD`); emits packed `u64` token spans
  (`keep_trivia` includes comments for `fmt`). Keywords <= 8 B use a compile-time hash table
  (`SHORT_KEYWORDS`, `static_assert` checks `KW_MUL`).
- **Parser (`src/ast/parser/`):** LL(1) structural cover grammar with zero backtracking and
  k=1 lookahead (share prefixes via `_after` helpers). Emits two arenas per module (`Ast.nodes`,
  releasable `Ast.b` with `NODE_BODY`; [syntax-ownership.md](syntax-ownership.md)), sugar markers
  (`launch`, `select`, `parallel for`), `@derive` items, and build-constant sites (`Ast.bc_sites`).
- **Two-stage prelude load (`prelude_stage` + `load_user`):** checks the prelude + generated
  `__std::build` module (keyed by target/arch/profile/`build_cfg`) once, persists/loads it via
  `driver::prelude_image` (`<base>/.prelude/`), then loads user modules starting at
  `Package.root_module`. Later stages skip prelude work via `Package.carry` and `index_append`.
  `lint` reuses this same prelude image when no linted input lies under `std/` or `ffi/`.

## 2. Platform Filter (`platform_filter`)

`Package::platform_filter` (`src/module/loader/`) compacts out `@platform`/`@arch`/`@when`
items in parallel across `--jobs` workers over `root_module..n` before resolution (at most one of
each per item; `--target`, `--arch`, `--bootstrap-tags` feed the mask). Also runs
`prune_build_sites` (rewrites compile-time decided `if`/`switch` on build constants in place and
records `Ast.bc_cuts`/`Ast.bc_names` so unused-item/unsafe/diverge lints ignore pruned branches).
`PROFILE` conditions fold during Core IR lowering.

## 3. Resolve + HIR (`src/resolver/`, `src/hir/lower.spc`)

One parallel frontier per module: `Resolver::resolve()` fills `Ast.resolutions: SplitVec<DefId>`
and runs pre-HIR lints, then `hirl::lower_module` desugars sugar nodes (`launch`, `select`, etc.)
in place by move. Downstream stages never see sugar nodes.

## 4. Typecheck (`typecheck_stage`, `src/typechecker/`)

- Runs per-item jobs over the schedule graph (`driver::sched`, [item-index.md](item-index.md)),
  prelude components first, one checker per module (single-module-only modules run exclusively
  under Mode C grouped DAG without a mutex lease; only multi-module SCC modules take `lease`),
  enforcing static visibility (`graph::items::visible`) so `--jobs=1` and `--jobs=N` see identical
  facts.
- Records read-only typed facts (`ast::facts`): types, resolutions, `call_info`, `op_method`,
  coercions, captures, integer pattern values, format/compound-assign/string-switch lowerings,
  and constant attribute args. Rejected nodes carry `TYPE_ERROR` (suppressed downstream;
  `assert_no_error_type` rejects any surviving `TYPE_ERROR`).
- `gen_struct::desugar_package` (`src/typechecker/gen_struct/`) runs right after typecheck
  (instant no-op when `!Package::has_generative_structs()`): discovers generative instances
  transitively across `mono`, `call_info`, and `Free::free`, expands concrete generative structs
  and struct-literal `inline for` blocks to plain concrete structs and methods in deterministic
  order, lowers first-class `std::collections::soa` syntax (recognized by `PKG_STD` declaration
  identity via `Package::soa_kind`, with no user attribute) into disjoint `Slice`/`SliceMut`
  column operations and tiled loops before borrowck/Core IR/LIR, remaps concrete uses across user
  modules, and populates `Package.gen_ty_map` / `Package.gen_fn_map` (bridged by `InstGraph`,
  `Mangler`, `Lowerer`, `Interp`, `cemit`, and `borrowck/facts.spc` for generic functions).
- `discharge_obligations` verifies deferred reflection-bound obligations (`fields`/`variants`/
  `payloads`) across modules and generic interface defaults.
- **Freeze point:** all semantic decision tables become read-only at typecheck completion; only
  append-only interning grows later ([ir-layers.md](ir-layers.md)). `SC_FACTS_CHECK` snapshots
  watermarks here.

## 5. Borrow Check (`borrowck_all`, `src/borrowck/`)

Splits large modules into 64-item chunks (`BC_CHUNK`, worker-pinned `BcSlot`s via
`run_jobs_workers`; [item-index.md](item-index.md)). Sets
`cir.all_typed` and `record_folds` because this stage produces the `irl::Keep` lowerings reused
by emission. Per function (`bc_fn`):
1. `bc_ir_lower`: lowers to Core IR and records the borrowck replay tape (`TP_*`).
2. `bc_replay`: replays walk structure without re-traversing AST expressions.
3. `bc_ir_analyze`: checks `body_features` to skip unneeded stages, else solves loans/dataflow in
   a reusable `BorrowCtx`. `SC_BC_VALIDATE=1` runs skipped stages to verify they find nothing.
4. `bc_elaborate` + `bc_tail_calls`: inserts `TM_DROP` / flag temps (`src/ir/drops.spc`), records
   `CoreBody.inline_size_ok`, converts eligible self tail calls (`src/ir/tailcall.spc`;
   `@tail_recurse` enforces conversion), and verifies `@tail_call` bodies.
5. Stores `KeptBody` (raw POD packed bytes via `src/ir/pack.spc`, spilling concrete bodies
   `>= 4 KiB` to a POSIX `SpillFile` unless `SC_IR_SPILL=0`, plus closures) in `irl::Keep`. Body
   syntax stays live until `cemit_package`.

## 6. Verification Gates (env-gated; no-ops otherwise)

| Gate | Pass | Checks |
|---|---|---|
| `SC_FACTS_CHECK` | `facts_verify` | No semantic decision table mutated after typecheck |
| `SC_LAYOUT` | `layout_pass` | Concrete pool types satisfy C size/alignment/field/enum invariants |
| `SC_CORE_IR` | `apply_drops_of` | Inlined bodies re-verify; every `PROVEN` bounds check re-proves |
| `SC_BC_VALIDATE` | `bc_elaborate`, `apply_drops_of` | Skipped borrowck stages find nothing; loans/init/liveness/drops verify |

## 7. Lint, Recursion, Const Flush, Prover, Always-Panics

- `lint_unused_items`: dense reachability over items and extend headers; attach fixes right after
  `Errors::last_warn`.
- `check_recursion` (`src/ir/recursion.spc`): hard error on unconditional direct-call cycles
  (including tail-call loops) in user modules via Tarjan SCCs on kept-body summaries.
- `cir.flush_asserts` / `flush_inst_asserts` / `flush_consts`: evaluates deferred non-generic
  and call-queued generic `static_assert`s and constants before proofs ([ctfe.md](ctfe.md)).
- `prove_cached` / `prv::check_kept` (`src/prove/`): hard error on builds with contracts or
  pattern types unless `-fno-prove`. Runs parallel per-body proof checking (deterministic merge)
  using hash-consed terms (`terms.spc`), path e-graph/bounds and lazy memoized WHNF (`prove/`),
  lazy DPLL(T) with congruence closure + `i64` difference-logic/simplex escalating to exact
  rational simplex + branch-and-bound + NLA/Gomory cuts (`solver.spc`), bit-blasting (`blast.spc`)
  + incremental CDCL SAT with LRAT proofs (`sat.spc`), kernel verification (`kernel.spc`), bounded
  enumeration, quantifier instantiation, native `Seq`/struct invariants/`@owned` blocks, explicit
  `calc` step fast-paths (`conv_eq`, bounded `Z[vars]` polynomial normalizer, sound BV shift/OR
  identities), and `@prove_exhaustive` via CTFE. Proved bounds checks become `CHECK_PROVER` twins;
  prelude proof metadata carries through `PreludeCarry`, and module and per-item (`DefId`) proof
  results cache across builds. Then `skip_kept_contracts` empties non-checked contract chains.
- `check_always_panics`: hard error on user modules (parallel per module).
- Builds test plan on `--test`.

## 8. Runtime + External C (`write_super_rt`, `ext_c_collect`)

`src/emit/rt_h.spc` writes `super_rt.h` into `gen_root` (libc includes, atomic shims, runtime
prototypes from `std/rt/base.spc`, checked/wrapping integer helpers `__sc_<op>_<type>`,
saturating float-to-int casts `__sc_f2i_<type>`). `@link` flags go to `__ldflags`; the build
never compiles C sources from the user tree.

## 9. Emission Planning

`compute_emit_live` finds live modules (skipping runtime type marks so literals do not pull the
prelude into minimal programs). `Package::emit_order` computes dependency-first emit order via
Kahn topo-sort with lowest-ID tiebreak.

## 10. TU Emission (`cemit_package`, `src/emit/`)

- `ensure_sigs` groups conformances; `InstGraph` (`src/graph/instances.spc`) walks `irl::Keep`
  from concrete roots to discover instantiations (`has_reflect`/`has_zst_cond`/`has_lists`
  re-lower per instance; [instance-specialization.md](instance-specialization.md)).
- `graph_inst_asserts` checks demanded generic `static_assert`s; then `Package::release_bodies`
  frees any remaining releasable body arenas ([syntax-ownership.md](syntax-ownership.md)).
- `TuEmit` (`src/emit/tu.spc`) renders TUs in parallel under `--jobs` (gated by
  `SC_BUILD_MEM_BUDGET`) directly into `CemitOut` buffers ([emission.md](emission.md)).
- `DropCtx::apply_drops` prepares each body (elaborate re-lowered bodies -> Core IR inline ->
  BCE -> Direct C rendering in [emission.md](emission.md)). Free-glue wrappers (`<sym>__fb`)
  cover user `free` bodies that skip owning fields.
- Symbol naming (`src/emit/mangle.spc`) prefixes only when > 1 non-prelude module exists (besides
  runtime); prelude, `main`, and extern symbols are never prefixed.

## 11. Write-Out (serial, in the driver)

Transitive TU pruning keeps live modules plus every symbol-edge target, then writes in order:
1. `__sc_fwd.h`, `__sc_t/<type>.h`, and `<module>.h`.
2. Module `.c` shards (`<module>.c`, `__p<k>.c`) and owner instance shards (`__inst.c`,
   `__inst__p<k>.c`), plus `__sc_registry.c`. Prelude uses `__std/`.
3. Per-TU cache image (only on full success), atomic `__sc_manifest`, and `prune_orphans`.
4. Under `SC_FACTS_CHECK`, `facts_verify("codegen")` confirms tables stayed frozen.

## 12. Test Runner (`--test` only)

`write_test_main` generates `__test_main.c` invoking `sc_test_main` in `std::rt::test` (loaded
as a runtime module so user mangling is unchanged). Similarly, `--target=wasm` loads
`std::rt::libc`/`libm`, `-fblock-counts` loads `std::rt::counts`, `-fbranch-hint-check` loads
`std::rt::branch_hints`, and `-fsample-profile` loads `std::rt::sampler`.

## 13. LIR Optimization, Native Objects, and Linking

Default linking builds run `lir_stage` (LIR optimize when `opt-level > 0`, constant-time check
`lir::ct`, held records), compile native objects in parallel (`a64gen`/`x64gen`/`wasmgen`) with
content-key reuse (`__sc_native_keys`), and link via `src/link/` (no C compiler). `--emit-c`
stops after writing the C tree (`__units`, `__cflags`, `__ldflags`).
