# Core IR Publication and Syntax Release

Core IR bodies publish at the end of each module's borrow pass. Body syntax releases as soon as
consumers finish with it: streamed per non-`std` module during `borrowck_all`, flushed across
remaining non-lazy modules before `checks`, and finalized after instance discovery.

## Publication Point

`run_package` (`src/driver/emit/entry.spc`) types all items, discharges cross-module obligations,
publishes provisional types (checkpoint 1), and runs `borrowck_all`. Per function, `bc_fn`
(`src/borrowck/borrowck.spc`) lowers to Core IR (`bc_ir_lower`), replays the event tape, runs
ownership analyses and drop elaboration, and deposits the body into `irl::Keep`.

Publishing earlier (inside the typecheck frontier) is unsound because safepoints and
cancellation probes depend on package-wide coroutine reachability computed from callers, and
cross-module obligations plus checkpoint-1 type publication follow the frontier.

## Syntax Release Points

1. **Streaming body release (`bc_run_job`)**: when `stream_release` is active (non-test batch
   build with no pending non-`std` constant/assert evaluations, `SC_LIR_EVAL`, or
   `SC_FACTS_CHECK`), each non-`std` module that satisfies `module_can_release_early` frees its
   body arena (`Ast.b`) as soon as its borrow job deposits Core IR into `irl::Keep`. `std` modules
   keep `Ast.b` through `flush_asserts`/`flush_consts`.
2. **Pre-`checks` body release (`Package::release_bodies_early`)**: runs after
   `flush_asserts`/`flush_inst_asserts`/`flush_consts` and before `prove_cached` (unless
   `SC_LIR_EVAL` is set), freeing remaining releasable non-lazy body arenas and calling
   `Global::trim`.
3. **Final body release (`Package::release_bodies`)**: runs in `cemit_package` right after
   `InstGraph::collect` and `graph_inst_asserts`, freeing any remaining releasable body arenas
   and body-arena `call_info`/`mono` entries. Any `NODE_BODY` read after release aborts on bounds
   in `Vector::at`.
4. **All remaining frontend data (`syntax_done`)**: runs between `cemit_package` and
   `lir_stage`, freeing line tables (kept if `std::crypto::secret` is loaded for error 558
   locations), module arenas and source text (`Package::release_syntax`), package index, item
   schedule, and evaluator (`p.cir`), unless a later consumer needs them (failed emission
   diagnostics, library exports, test runner, LIR check, dumps, reused package). Module-level
   assembly is copied out first (`CemitOut.asm_text`). `Global::trim` returns freed pages to the
   OS (and glibc arenas on Linux).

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
