# Item Schedule Index and Scheduler

`src/graph/items.spc` (`ItemSched`, indexed by dense `ItemId`) builds the package-wide item
dependency graph, strongly connected components, and static visibility rules that drive
parallel item-level type checking (`driver::sched::Jobs`).

## Records (`ItemSched`)

| Field | Content |
|---|---|
| `key` | Stable item key: FNV of module path + top-level ordinal + member ordinal (survives body edits) |
| `skey` | Name key (module path, kind, name, occurrence); `stable_ref`/`stable_name` spell closure, fn-type, and local-const symbols |
| `pre_off`, `pre_edges` | Pre-typecheck schedule dependency ranges (CSR, ascending, deduplicated) |
| `fin_off`, `fin_edges`, `shp_off`, `shp_edges` | Post-typecheck final edges and non-body shape edges (used by lint, emission liveness, and per-TU cache keys) |
| `sig_hash` | Structural post-typecheck signature hash (`finalize`, on demand for tests and stats) |
| `comp`, `ncomp`, `cdep_*`, `citem_*` | Dependency-first SCCs and component graph (CSR) |
| `top_lo`, `body_hi`, `pin_hi`, `pin_n` | Own node ranges in module, body, and pinned arenas (`run_slot`) |
| `state` | Monotone readiness state (`Resolved`, `Checking`, `Checked`, `IrReady`) |
| `dyn_edges`, `by_node` | Master CTFE dynamic edges (`caller << 32 \| callee`) and per-module node lookup (`Package::item_of`) |

## Lifecycle

1. `open`: assign keys, `by_node`, and `Resolved` state after the package declaration index exists.
2. `build` / `build_serial`: collect `module_edges` + `builtin_edges`, add extend-to-member and
   type-dispatch edges, and compute dependency-first SCCs.
3. Type check: move items `Checking` -> `Checked` (`set_item_state_deep`), pass `cur_item` to
   CTFE (`Interp::set_reader`), record `ret_attr` and post-typecheck `module_edges` at module
   close, then lay out `fin_edges`/`shp_edges` via `build_final`.
4. Borrow check: mark module items `IrReady`.
5. `finalize` (on demand): build full final ranges + `sig_hash` for `SC_ITEM_STATS` and tests.

Initial LSP compiles build the schedule graph for item-parallel typechecking
(`driver::emit::lsp_typecheck_stage`), then drop compile-only schedule graph arrays after
borrowck (`lsp::analysis::trim_lsp_sched`) while keeping item keys, node ranges, readiness
states, and result-attributability verdicts.

## Edges

`module_edges` scans both resolution arenas and attributes each reference to its owner item by
id range (falling back to spans for desugared nodes). `build` adds:
- Extend-to-member edges (members check with their extend in one SCC).
- Type-dispatch edges from any item naming a type to every extend of that type.
- `builtin_edges` (precheck only): links member accesses or multi-part paths whose leaf matches
  a non-prelude builtin extend member.

The schedule graph is conservative: a missing edge is a correctness bug, an extra edge only
reduces parallelism.

## Static Visibility Rule (`graph::items::visible`)

Determines what an item under check may read as checked identically under 1 or N workers:
`target` is visible to `reader` if:
1. `target`'s component is a transitive dependency of `reader`'s (`graph::items::Reach`), or
2. Both share a component and `target` precedes `reader` in index order, or
3. `target` is a prelude item and `reader` is not (all prelude components finish before user items).

Anything else is invisible: CTFE refuses its body/types and defers to the post-typecheck flush.
Each declaration's type slot has one writer (its owning item, `decl_is_own`); foreign readers
lower privately and memoize without emitting duplicate diagnostics.

Parallel memory safety uses per-module write locks (`Ast::wl_state` CAS fast path backed by
`Ast::wl_sem` when `Package.wl_on`): a checker releases its module lock via worker-indexed slots
(`wl_slot_tok`/`wl_slot_mid`) before acquiring the engine lock (`Interp::eng_enter`/`eng_leave`,
`elock_state` CAS fast path), releases acquired module locks from a compact `wl_got` list, and
yields on `Ast::wl_want` to prevent deadlock. Foreign checker reads use only frozen `SplitVec`
arrays or copy out under the intern lock (`Ast::ilock_state` CAS fast path); `Ast::intern_type`,
`intern_instance`, and `intern_dyn` take a lock-free fast path against the immutable global
`TypePool` when `used_bits` is already set.

## Scheduler (`driver::sched::Jobs`)

`run_jobs` and `run_jobs_workers` run jobs serially in stable order at `--jobs=1`, or across a
fixed worker pool on the coroutine runtime (lockless queues in independent, level-aware DAG, and
grouped DAG modes; bounded by `SC_BUILD_MEM_BUDGET`, staggered by `SC_TASK_DELAY`):

- **Type check (`typecheck_stage`)**: one job per SCC in grouped DAG mode (`run_jobs_workers`,
  module-grouped so single-module-only modules skip `lease[m]` completely and only multi-module
  SCC modules take a mutex lease) with a virtual gate after prelude components. Diagnostics
  and method marks publish in declaration order after the stage.
- **Borrow check (`borrowck_all`)**: splits large modules into 64-item chunks using worker-pinned
  `BcSlot`s (`run_jobs_workers`) with zero pool locks; merges private keeps after the stage.
- **Always-panics (`check_always_panics`)**: one job per linted module using worker-pinned
  `Interp` slots (`run_jobs_workers`); diagnostics publish in declaration order.

## Validation

`tests/frontend/item_index_test.spc` checks edge coverage, SCC collapse, body-edit stability,
and monotone states. `tests/cli/cli_test.spc` verifies declaration-order diagnostics and
cross-cycle folding. `ci/gate.sh` compares the index digest between `--jobs=1` and all cores
under `SC_TASK_DELAY`.
