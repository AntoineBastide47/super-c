# Compiler-Specific Optimization Patterns

Proven Super-C compiler patterns (fixpoint-verified) and measured rejected levers.

## Proven Patterns

- **Last-value cache:** check `if key != self.last_key` before full lookup (e.g., `Mangler.last_edge`
  in `src/emit/mangle.spc`); mismatch falls through, so never stale.
- **Lazy cache via const-cast:** legal in `&Self` methods only within single-threaded per-compile
  state; never across threads.
- **Prefilter / spell in place without reorder:** skip items in place rather than copying, and
  render directly into `dst` only when no side-effecting demand/sentinel/edge sits between. Use
  `sget`/`sput` scratch or `String::insert_str` at a mark to preserve observable order.
- **Memo grain and soundness:** memoize only when probe < recompute. Document soundness at the
  field (`src/typechecker/typechecker.spc`: must not alter type-pool interning, exclude
  generic-dependent answers, handle cycles).
- **Hot-loop value caching:** hoist `.len()` and repeated field loads into locals (emitted C uses
  raw pointers); return updated loop indices instead of passing `&mut i` to helpers.
- **Data-plane / control-plane separation:** keep error formatting out of hot loops (flag +
  `@noinline` cold path) to avoid I-cache eviction.
- **Body sharing for generic instances:** preserve shared lowering for width-independent generics.
- **Scratch pool & memory lifecycle:**
  - Reuse pass-context scratch `Vector`s (`.clear()` keeps capacity; `CEmit.out`, `CFlow`,
    `BorrowCtx`). For per-body `Map`s, use `Map::clear_keeping(slots)` so one huge body does not
    bloat or thrash every later clear.
  - Rebuild bodies into spare scratch bodies and write back once (`Body::take_compact`); never
    put exact-sized trimmed buffers back into the spare pool.
  - Parallel stages pin scratch per fixed worker (`worker_id` in `driver::sched::run_jobs_workers`
    for `BcSlot`, `Interp`, `DropCtx`, LIR `worker_sc`, and native `ObjScratch`) with
    `preempt_mask_enter` and zero pool locks. Put large-body pass parts (`SHARE_MIN`) in a
    lockless `SlotPool<T>` (`src/lir/opt/core.spc`); share pure memos (`SharedMemos`).
  - Pre-size vectors of large records (`Keep::reserve_bodies`, `InstGraph::collect`) to avoid
    large-allocator doubling chains (`MALLOC_LARGE (empty)` on macOS; inspect with `vmmap` /
    `MallocStackLogging=1`).
  - Free phase data at its last reader by scoping stages in separate functions and calling
    `Global::trim` after large releases; inspect live phase RAM with `SC_BUILD_MEM=1`.
- **Fixed arrays for grammar-bounded stacks:** use `[T; N]` for small domain-bounded chains
  (`src/resolver/resolver.spc`), but keep `Vector` when most instances use a tiny fraction of max.
- **Interning deduplication:** check existing string/type/symbol interners before adding a map.
- **Worklist order:** seed backward analyses in postorder (LIFO), forward analyses in exact RPO +
  back-edge queue (`src/borrowck/dataflow.spc`), still visiting unreachable blocks once.
- **Loop safepoints:** gate loop-level instrumentation behind coroutine reachability
  (`Package::co_on`), never emit unconditionally in compiler loops.
- **Hash packed keys:** packed integer keys (`m << 32 | id`) cluster in low bits; custom tables
  must mix through `skey_mix` (`src/ast/ast.spc`).
- **Shared quadratics & function size:** profile all callers of shared routines (e.g., CSR
  bucketing helped drop elaboration far more than borrowck). Split huge stages into their own
  functions to keep typecheck cost super-linear growth down.
- **Per-body lowering (`irl::Keep`):** lower each body once in borrowck and reuse in emission.

## Duplicate Analysis and Work

Apply `super-c-task-discipline`
([duplicate-analysis.md](../../super-c-task-discipline/references/duplicate-analysis.md)) and check
[analyses.md](../../super-c-compiler-internals/references/analyses.md). Watch for:
- Recomputing unchanged facts (RPO, dominators, loops, use counts, effects, layout) across passes.
- Rerunning an analysis after a no-op pass or splitting one traversal into two.
- Rebuilding/hashing/sorting/mangling twice, or duplicating an analysis across backends/passes.
- Per-item work repeating per-module/package facts, or work on items dropped later.

## What to Avoid and Measured Rejected Levers

Avoid blanket memoization, premature hand-written SIMD (let `-fvectorize` handle counted slice
loops first; check `--opt-report` or `SC_VEC_REPORT=1`), and raw-pointer/Vector-field loops (use views `[]mut T` /
`[]T` or `copy_from_slice`/`fill`, no `@owned` in compiler/std loop params).

Do not retry these rejected levers without new evidence:
- **Frontend/typecheck:** embedding `res: DefId` in `Node` (+2.6-3% cycles); splitting
  `Ast.resolutions` into parallel arrays (slowed `resolution_def`); unconditional foreign-type
  memo (-32%); removing `fdecl_memo`; sub-signature/CTFE-success/prelude-`str` memos (noise or
  +allocs); parser micro-opts (LTO folds them); hand-written word compare in `Ty::eq` (+2.5%;
  word FNV hashing did win); single-block `Map` (blocked by CTFE interior-pointer model); blanket
  `@always_inline` under clang LTO (note: gcc LTO still benefits from hot `SplitVec::at`/
  `Map::get`/`str::eq` inlining, so verify on both compilers).
- **Borrowck:** `MoveForest` subtree CSR cache, per-block gen/kill bitmasks (+18 MiB), slim
  fact-gen class (-2%), borrowck alloc micro-tuning (~0.2% of cycles).
- **Emission:** folding `const` reads at emission (creates compile-time `10/0` in dead branches);
  guards on constant div/shift (`-O2` removes; native `switch` for `match` did win ~9% on lexer);
  parallel instance drain with 1 shard/demand (9x slower; keep `2 * jobs` waves); parallel
  `InstGraph.collect` (breaks canonical discovery order); copying kept bodies (+76 MiB RSS).
- **Prover/SAT:** contiguous per-literal watch slabs or splitting original binary watches ahead of
  original long watches (breaks LIFO clause-loading search order on float/bounds proofs and
  regresses wall time via per-literal reset/compaction overhead; keep exact LIFO `wlink` order with
  inline clause headers, zero-`pool` binary clauses, and packed 16 B `VarData`/`DecVar`); partial
  restart trail reuse (keeps bad decision prefixes across Luby restarts and exhausts step budgets).
- **LIR optimizer / native emission:** naive post-`Opt::run` `reassociate` without upfront
  `O_ICONST` folding, `t.b` constant placement, and `FOLD_SHOP`/`FOLD_NOT`/`FOLD_MADD`
  preservation (unfolds constant pairs into runtime ops and breaks arm64 shifted-operand `ORR`
  folding); package-wide `SL_LOCAL` anonymous rodata dedup before `nat_pieces` (saves ~0.02%
  `__const` while forcing `nat_pieces` union-find to merge functions across pieces and break
  cross-piece IPRA).
- **Toolchain/architecture:** PGO (`-fprofile-use` regressed borrowck/typecheck ~9%); non-CPU
  test pool sizes; immutable compiler snapshot DB (+44 MiB for serial-only LSP); stripping x86-64
  multi-tier SIMD dispatch or lower-tier clones (intentional portability feature so binaries built
  on higher-tier x86-64 CPUs still hit matching lower SIMD tiers instead of scalar loops — see
  [simd-backends.md](../../super-c-compiler-internals/references/simd-backends.md)).
