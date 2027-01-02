# Core IR Reference

Source of truth: `src/ir/core.spc`. Core IR is the typed, control-flow, **non-SSA** executable
form every body lowers to (one `CoreBody` per function, method, closure, or constant initializer).
Storage is dense append-only `u32`-indexed vectors with body-local pools (no per-node heap
allocations, no pointers into other stages). Types are the owning module's `TypeId`s; syntax is
referenced only through spans and optional origin `NodeId`s.

## CoreBody and Pools (`src/ir/core.spc`)

`CoreBody` holds `owner: DefId`, `module: ModuleId`, `args`/`returns`, flags (`is_generic`,
`has_reflect`, `has_lists`, `has_unchecked`, `has_zst_cond`, `has_uninit_decl`), `entry`, a sealed
`CoreArena` holding the 11 index-validated pools (`locals`, `blocks`, `statements`, `places`,
`projections`, `operands`, `rvalues`, `constants`, `oper_pool`, `dest_pool`, `switch_pool`; bulk
rewrites `unseal` into `CoreTables` and re-seal via `CoreArena::seal`, while `compact_from` uses
zero-scan proved `seal_same` and `remap_types` remaps types in place with proved index preservation;
read-only hot passes use zero-copy `block_ref`/`stmt_ref`/`rvalue_ref`), and auxiliary pools: `targ_pool`, `user_moves` (bitset of
user-visible moves), `bytes`, `simd_aux`, `demands`, `contracts`, `ranges`, `quants`, and
contract size counters (`contract_blocks`/`contract_stmts`/`contract_locals`, subtracted by the
inliner's size gate). `CoreBody::clear` resets lengths while keeping capacities across bodies.
Contract skipping and fact extraction live in `src/ir/contracts.spc` (outside `src/ir/core.spc` so
`&CoreBody` helpers stay outside `CoreArena`'s invariant boundary).

### Contract and Spec Sites

- Each `requires`/`ensures`/`decreases`/`invariant`/`assert ... by`/`calc`/`ghost`/pattern-type
  check lowers to a `ContractSite` block chain ending in `TM_ASSERT` (`calc` lowers to sequential
  ghost `ContractSite`s from `CT_CALC`/`CT_CALC_STEP`, tagging step asserts with
  `ir::ASSERT_CALC_STEP`). `old(e)` lowers to `CT_OLD` (`CT_OLD_RUN` under `-fcontract-checks`);
  `ghost let`/`ghost x = e` use `CT_GHOST` (`LK_GHOST`, no storage deaths); `forall`/`exists`
  record `QuantSite` in `quants` (prover reads as one formula; `-fcontract-checks` executes the
  loop).
- `src/prove/prove/` checks kept bodies before `skip_contracts` (`src/ir/contracts.spc`) empties
  chains to `TM_UNREACHABLE` (unless `-fcontract-checks` or `-fno-prove` for `CT_PATTERN`; ghost
  sites are always skipped). Proved contracts and facts bridge into Core IR and LIR: `entry_ranges`,
  `entry_rels`, `entry_nonnull`, `noalias_params`, cached struct-invariant `field_facts`,
  `CHECK_PROVER` proven twins, `Rvalue.pflags` (`RVF_NUW`/`NSW`/`EXACT`/`RVF_F_*`),
  `Terminator.proved` (`CP_BOUNDS`/`CP_NO_PANIC`/`CP_SW_COVERED`), `body_flags`, `ret_flags`, and
  `float_params`. Spec functions and lemmas are kept for the prover and never emitted.

## Locals, Places, Operands, Constants

- **`LocalDecl`** (32 B): `LS_ARG`, `LS_RET`, `LS_USER`, `LS_TEMP`, `LS_STATIC_REF`. Carries
  `name_off`/`name_len` inside `span` so emitters read local names after body syntax is released.
- **`Place`** = base `LocalId` + projection range (`PJ_DEREF`, `PJ_FIELD` with `PJ_UNION_FIELD`
  for aliasing union fields, `PJ_INDEX_CONST`, `PJ_INDEX_OP`, `PJ_DOWNCAST`). Each `Projection`
  stores the type after it applies. Guard-free matches lower via `src/pattern/pattern.spc` into
  `TM_SWITCH` (ints <= 32-bit) or length+byte switches (strings >= 4 literals).
- **`Operand`:** `OP_COPY`, `OP_MOVE` (user consumptions marked in `user_moves`), `OP_CONST`.
- **`Constant`:** `CK_INT`, `CK_FLOAT`, `CK_BOOL`, `CK_STR`, `CK_UNIT`, `CK_ITEM` (DefId +
  `targ_pool` range), `CK_WIDE`, `CK_ERROR`, plus CTFE-only `CK_FBITS` and `CK_BYTES`. Non-generic
  `const fn` calls with constant arguments fold during lowering (<= 256 scalar leaves) via
  `Interp::eval_leaves`; failures leave the call intact.

## Rvalues, Statements, and Terminators

- **`Rvalue`** (24 B): `RV_USE` (array slice view marks shared/mut borrow), `RV_REF`, `RV_ADDR`,
  `RV_UNARY`/`RV_BINARY` (vector ops apply scalar rules per lane), `RV_CAST` (`CAST_NUMERIC`,
  `CAST_COERCE_FROM`, `CAST_SIMD_ARRAY`, `CAST_MASK_BITS`, `CAST_UNCHECKED`), `RV_AGGREGATE`,
  `RV_REPEAT`, `RV_LEN`/`RV_DISCRIMINANT`, `RV_DYN`, `RV_CLOSURE`, `RV_INTRINSIC` (`IN_*` in
  `src/ir/core.spc`), `RV_SLICE`, `RV_SIMD`.
- **`RV_SIMD` (`SIMD_OPS` in `src/ir/core.spc`, append-only):** unified lane ops, shuffles/swizzles
  (index lists packed 4 x `u8` per word in `simd_aux`; generic index lists set `has_lists` for
  per-instance re-lowering), reductions, and masked/gather/scatter memory ops (`SM_READ_LANES`/
  `SM_WRITE_LANES` perform per-active-lane checks and trap at the lowest failing lane).
  `SIMD_LOAD`/`SIMD_STORE` require `IN_BOUNDS_GROUP` (`CHECK_VEC`). Emitters dispatch via
  `simd_plan` ([simd-backends.md](simd-backends.md)) or scalar lane loops.
- **`Statement`:** `ST_ASSIGN`, `ST_STORAGE_LIVE`, `ST_STORAGE_DEAD` (lexical drop points).
- **`BasicBlock`** (80 B, must be sealed) + **`Terminator`** (68 B): `TM_GOTO`, `TM_SWITCH`,
  `TM_CALL` (carries `callee`, `oper_pool` args, `dest_pool` multi-returns, `targ_pool` bound
  generic args, `iface` for generic interface dispatch, `recv` for associated-fn dispatch),
  `TM_RETURN`, `TM_DROP` (inserted by drop elaboration), `TM_ASSERT`, `TM_UNREACHABLE`.
- **`Terminator.intr` (`CI_*`, append-only):** tags verified `extern` memory/atomic calls
  (`CI_MEMCPY`/`CI_MEMMOVE`/`CI_MEMSET`/`CI_ATOMIC_*`/`CI_FENCE`). CTFE dispatches memory
  intrinsics on the tag; atomics are not CTFE-evaluable; `src/ir/verify.spc` validates tags/arity.

## Self Tail Calls (`src/ir/tailcall.spc`)

`convert` rewrites eligible self-recursive `TM_CALL`s on elaborated function bodies into loops
over an added entry block (failing calls record `TailMiss` with `TR_*` reasons):
- Path from call to `TM_RETURN` must contain only whole-local result moves (or ordered tuple
  rebuilds), storage markers, and drop-flag stores (no `TM_DROP`, no intervening statements/calls).
- No interface dispatch, named receiver, or mismatched generic args; arguments must match
  parameter types (or legal implicit cast/borrow/deref).
- No new argument may hold a borrow of frame storage (`TR_BORROW` / `TR_ADDRESS`).
- Bodies with contract sites skip contracts first in emission before tail-call conversion.
- Indirect `@tail_call` and sibling tail-call eligibility consult `Package.cancel_fnv_mask` (a 64-bit
  per-signature bitmask keyed by arity and void/non-void return in `src/module/loader/`, folded
  into `header_hash` and `reach_fold` in `src/driver/tuc.spc` and checked in `src/ir/lower/`):
  indirect calls whose signature has no cancelling function values omit `SI_CANCEL_PROBE`. When a
  `SI_CANCEL_PROBE` blocks a returning `@tail_call`, `path_after_ex` follows the `probe == 0` branch
  so `check_tail_calls` reports `TR_CANCEL` rather than missing the return-slot write.

## Effects, Facts, and BCE (`src/ir/facts.spc`, `src/ir/bce/`, `src/ir/capture.spc`)

- **Effects (`stmt_effect`/`term_effect`):** pure queries returning `EF_WRITE`, `EF_PTR`,
  `EF_SYNC`, `EF_CALL`, `EF_DROP`, `EF_ASM`, or `EF_NONE`.
- **Fact service (`src/ir/facts.spc`):** single forward RPO walk with versioned locals and
  multi-generation place identities (heap, base, path, buffer generations), dominator-based joins,
  escape analysis plus interprocedural `CaptureStore` (`src/ir/capture.spc`), loop induction
  variable bounds, and on-demand integer interval/stride/bit solver. All internal tables are
  strictly bounded (exceeding a bound falls back to unknown / `BR_RESOURCE_LIMIT`).
- **BCE (`src/ir/bce/`):** eliminates raw bounds checks and panic-only guards (`doomed_panic`),
  folds proven checks, widens consecutive root+offset guards into `IN_GROUP_FITS` (`__sc_fits`)
  while preserving overflow/panic order, and proves stdlib bounds-checked calls
  (`Vector`/`Slice`/`str`/`Array` via per-worker cached `SBK_*` classification) to stamp
  `CP_BOUNDS` for direct inline lowering in `lir::lower` and `cemit`.

## Borrowck Replay Tape (`TP_*`)

Recorded by the Lowerer at AST sites (synthetic/desugared lowering never records) and consumed by
`bc_replay`. Encoded as `kind << 56 | aux << 32 | node`. Carries walk/scope/flow structure
(`TP_SCOPE_*`, `TP_NLL`, `TP_FLOW_*`, `TP_LOOP_*`, `TP_MATCH_*`, `TP_CALL*`, `TP_LET*`, etc.)
plus `TP_CONST_MOVE` for moves erased by CTFE folding; actual borrows and moves are ordinary IR
operands (`RV_REF`, `OP_MOVE`).

## Lowering Contract (`src/ir/lower/`)

- Consumes only typed facts (`ast::facts`) plus syntax/spans; never re-derives semantic decisions.
- **Evaluation order:** receiver before args, args left to right (pinning reads into temps when a
  later arg may write the root binding), short-circuit `&&`/`||`, assignment target before value,
  aggregate fields in source order, match scrutinee once then arms/guards, `defer` LIFO on every
  scope exit, multi-return destinations in declaration order.
- `never`-typed calls continue in an unreachable block (`TM_UNREACHABLE`).
- **One lowering per body:** `irl::Keep` caches `KeptBody` (closures plus raw POD packed bytes via
  `src/ir/pack.spc`, spilling concrete bodies `>= 4 KiB` to an unlinked POSIX `SpillFile` unless
  `SC_IR_SPILL=0`); borrowck fills it, InstGraph walks it. Bodies with `has_reflect`/`has_zst_cond`/`has_lists` re-lower per instance.
- **Deterministic:** identical serial vectors and integer borrowck facts in Core IR order.

## Consumers

| Consumer | Reads |
|---|---|
| Borrow checker (`src/borrowck/`) | Replay tape + lowered bodies (loan analysis) |
| Drop elaboration | Storage markers + move/init dataflow -> `TM_DROP` |
| CTFE (`src/ir/interp/`) | Executes bodies directly |
| Instance graph | Walks kept bodies from concrete roots |
| C emitter / LIR | Renders C or lowers to LIR |
| Verifier (`src/ir/verify.spc`) | Sealed blocks, type agreement, intrinsic/SIMD tags |
| Fact service / BCE (`src/ir/facts.spc`, `src/ir/bce/`) | Effects, versions, integer facts, check proofs |
| Printer (`src/ir/print.spc`) | IR expected-output tests |

For consumer field inventory and publication/release points, see
[core-ir-publication.md](core-ir-publication.md).
