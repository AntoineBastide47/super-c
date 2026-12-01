# Core IR Publication and Syntax Release

Core IR bodies publish at the end of each module's borrow pass, and body syntax releases at one
batch checkpoint after instance discovery.

## Publication Point

`run_package` (`src/driver/emit.spc`) types all items, discharges cross-module obligations,
publishes provisional types (checkpoint 1), and runs `borrowck_all`. Per function, `bc_fn`
(`src/borrowck/borrowck.spc`) lowers to Core IR (`bc_ir_lower`), replays the event tape, runs
ownership analyses and drop elaboration, and deposits the body into `irl::Keep`.

Publishing earlier (inside the typecheck frontier) is unsound because safepoints and
cancellation probes depend on package-wide coroutine reachability computed from callers, and
cross-module obligations plus checkpoint-1 type publication follow the frontier.

## Syntax Release Points

1. **Body syntax (`Package::release_bodies`)**: runs once in `cemit_package` right after
   `InstGraph::collect` and `graph_inst_asserts`, freeing every module's body arena (`Ast.b`)
   and body-arena `call_info`/`mono` entries. `graph_inst_asserts` runs before the release so
   per-instance `static_assert`s can lower non-generic callees from syntax. Any `NODE_BODY` read
   after release aborts on bounds in `Vector::at`.
2. **All remaining frontend data (`syntax_done`)**: runs between `cemit_package` and
   `lir_stage`, freeing line tables (kept if `std::crypto::secret` is loaded for error 558
   locations), module arenas and source text (`Package::release_syntax`), package index, item
   schedule, and evaluator (`p.cir`), unless a later consumer needs them (failed emission
   diagnostics, library exports, test runner, LIR check, dumps, reused package). Module-level
   assembly is copied out first (`CemitOut.asm_text`). `Global::trim` returns freed pages to
   glibc arenas.

## Persistent Records Replacing Body-Arena Reads

| Consumer | Record kept across release |
|---|---|
| Caller borrow replay (`relate_result_precision`) | `ItemSched.ret_attr` (recorded by `bc_record_ret_attr` after typecheck) |
| `lint_unused_items`, `compute_emit_live` | `ItemSched.fin_edges` (post-typecheck item edges from `build_final`) + `method_refs` |
| Constant evaluator during borrowck / always-panics / constant pre-pass | Read-only `Interp.keep_view` into `irl::Keep` (`Interp.copy_kept` copies touched bodies before view closes) |
| Core IR inliner | `Package.inl_store` (`InlineStore`, vetted once at start of `cemit_package`) |
| Emitted local names, closures, inline asm, free glue | `LocalDecl.name()`/`dkind`, `Ast.closure_facts`/`cap_facts`, `CoreBody.asms`, `Ast.free_touched`, `Ast.mono_live` |

## Semantic Facts in Core IR

| Fact | Where it lives |
|---|---|
| Direct callee / fn-value call | `Terminator.callee` (`NODE_NONE` for fn-value call with operand `a`) |
| Chosen method / operator / coercion | `Terminator.callee` (operators lower to calls); `Rvalue.item` for `CAST_COERCE_FROM` |
| Final generic and const args | `targ_pool` ranges on calls and item constants |
| Coercion source/target | `RV_CAST` operand type and `target` |
| Autoref / autoderef / reborrow | Explicit `RV_REF` / `PJ_DEREF` chains |
| Move vs copy intent | `OP_MOVE` / `OP_COPY`, `user_moves` bit per operand |
| Scope / drop points | `ST_STORAGE_LIVE` / `ST_STORAGE_DEAD` |
| Body feature summary | `body_features` from locals' types and rvalue kinds |

## Borrowck Replay Tape (`Lowerer::tp`)

Recorded at AST sites during lowering and consumed by `bc_replay` inside the module's own
borrow pass (not retained in `Keep`). Feeds the AST-side flow tracker (`borrowck.spc`):
`TP_SCOPE_PUSH`/`POP`, `TP_NLL`, `TP_MARK_PUSH`/`POP`/`CALL_MARK`, `TP_LET`/`LET_TUPLE`,
`TP_ASSIGN_PRE`/`POST`, `TP_RET_VAL`/`POST`, `TP_CALL`, `TP_REF`/`CAST_ERASE`/`SLICE`/`CLOSURE`,
`TP_FLOW_SAVE`/`ELSE`/`JOIN`, `TP_LOOP_PUSH`/`POP`/`BODY_START`/`END`,
`TP_MATCH_PRE`/`ARM`/`ARM_END`/`POST`.
