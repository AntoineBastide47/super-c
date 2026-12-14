# CTFE (Compile-Time Function Evaluation)

`src/ir/interp.spc` is the Core IR interpreter, the only evaluator (the AST-based one
was deleted). It serves typechecker folds (array lengths, const args, static_assert,
`const`/`static mut` initializers, the constant-trap scan), `const`/`static` emission,
`Reflect::type_info` rendering, the `fx` scanner (const-fn eligibility, always-panics), and lint probes.
A scalar read from or written to a place takes the place's checked type (`place_typed`): the literal
stored by `let e: i64 = 0` is an `i64` in its slot, so a pointer view of the slot (`&mut e` as a
`*mut i64` argument) passes the slot type check (`scalar_view`).

A pointer into an array that an object holds by value (a member array, an element of an array
of structs) moves on past that array through the scalars of the outermost holding object in
member order (`flat_elem`), as in C memory, while every scalar it crosses has the type of the
array's first one; past the holder it traps out of bounds, and where a crossed scalar's type does
not resolve the evaluation fails (no fold) instead. A body found in the engine's cache still
records the item edge from the item under check to the body's item (`note_body_edge`), so the
final item edges do not depend on which item lowered the body first.

The constant-trap scan (`tc_ct_check`, after each binary, unary and assignment node in
`check_expr_w`) folds the integer operations over closed operands and reports a trap at the
operation (operations.md); a mandatory evaluation (`tc_mandatory_const`,
static_assert, a discriminant, an array length or repeat count) whose expression it reported
(`ct_n` moved) reports nothing more. The always-panics pass runs only when type checking passed,
so it never repeats one; each probe (`Interp::lint_body`) runs at most `IT_PROBE_STEPS` (65536)
steps. The engine's hash-keyed caches (`body_ix`, `lane_memo`, the call memo) compare the whole
key on a hit: a hash two keys share is a miss.

Driver protocol: `cir.all_typed` and `record_folds` are set **before the first body
lowers** (the constant contexts lowering evaluates, such as build conditions, repeat counts
and range bounds, must behave exactly as under the backend's own lowering); lowering never
folds a call outside a constant context; `flush_asserts` / `flush_consts` re-evaluate the ones a check could not fold
(a callee outside the item's visibility) before the proofs, so the evaluation records
the proof keys read (`tuc::ce_sites`) do not depend on the parallel check's order, and a top-level
`static_assert` that still does not fold then is an error; `report_fold_errs` surfaces
emission-time fold failures. After `flush_consts` and the always-panics pass,
`Interp::release_pass` frees the callee bodies lowered since `Interp::body_mark` (taken
before the pass), except those lowered from a body arena, and the retained dead-object
storage; the constant pass before emission lowers again the few it needs (from live syntax,
so with the same result). That pass runs only the constants whose initializer did not evaluate
whole before the keep's view opened (`Interp.whole`): a whole evaluation reached only the
engine's own boxes, which stay. A call-bearing constant initializer evaluates once in the type
check: its static capture runs first, and a scalar result answers the fold from the memo.
A `static_assert` in a generic function's body holds per
instance. The resolver records each function whose body holds one and that has its own
generic parameters or sits in an extend with parameters (`Ast.assert_fns`); a checked call
with concrete arguments queues the instance (`tc_defer_inst_asserts`,
`Interp::defer_inst_assert` into `Interp.inst_asserts`), and the driver's
`flush_inst_asserts`, after `flush_asserts`, evaluates the queue through
`cemit_inst_asserts` while the kept bodies are readable. After `InstGraph::collect`,
`graph_inst_asserts` runs `cemit_inst_asserts` for every non-speculative `IG_FN` and
`IG_METHOD` record whose declaration is in `Ast.assert_fns` (`InstGraph::assert_binds`
gives the bindings), so an instance reached only through another generic body is checked
too, while the body syntax is still live. Emission runs `cemit_inst_asserts` again for every
instance it demands, once per instance; after a failure in the graph's check
(`Interp.inst_asserts_failed`) it reports nothing more, so each failure is reported once.
`SC_CEMIT_STATS` prints `cemit-stage inst-asserts: <ms> ms, <n> instances`. The prover runs a
`@prove_exhaustive` function's kept body through `Interp::prove_run` (stages.md, `prove_cached`):
one run per input within a step count it gives, a shared-reference argument boxed in a new object
(`pa_refs`: comparing two of them refuses);
the outcome is `PR_OK`, `PR_ASSERT` (a failed contract or `assert`, recorded by `assert_failed` in
`pa_*`: the first one, not one of a constant's evaluation), `PR_TRAP` or `PR_REFUSED` (an operation
the evaluator does not model, `refused_text`). `trap_frames` gives the calls a trap happened in,
outermost first, without the innermost `inner` (the `panic` frame of a panic). During the type check the engine answers as the item under
check (`Interp::set_reader`): a body or a checked type of an item that item cannot see
(`graph::items::visible`) is a refusal, whatever a worker has done with it.

A constant's result depends on that constant alone, never on which constants were
evaluated before it. The call memo lives for one evaluation. A referenced constant and a
fold a lowering asks for inside a run (`eval_g`, `eval_lanes`) evaluate isolated
(`Interp::iso_enter`): their own steps, call depth, instance nesting, memory and call
memo; their objects are released after, except the storage a pointer-holding result
points into, which stays outside the referrer's budget. Each reference is charged a copy
of the value. A fold's trap is dropped: the evaluation that asked for it reports its own.
A nested fold's failure holds for the rest of the evaluation (`fold_fail`, `lane_fail`).

Constant dependencies do not nest on the native stack: an evaluation that reaches
`IT_ITEM_NEST` (16) nested constants evaluates the requester's remaining constant
dependencies dependency-first from an explicit work stack (`prefetch_items`), keeping
scalar results in `item_memo`, pointer-free aggregates in `item_aggs` (a frozen copy each
reference thaws), aggregates with pointers in `item_objs` (cloned per reference) and
failures in `item_fail` (replayed with the trap they raised). Across evaluations,
`item_memo`, `item_aggs` and `item_dead` (each constant that failed with a trap no budget
caused) persist. A constant or fold the work stack cannot see (through a function body or a
lowering) nests at most `IT_DEFER_DEPTH` (64) native levels above the outermost nested
evaluation: past that the attempt is dropped, the outermost evaluation evaluates the deep
one first (`Interp::defer_retry`, one at a time) and runs again, so neither a dependency
chain nor the call stack a fold starts under decides a result, and a long cycle still
reports "cyclic constant dependency".
Generic-constant instances nest up to `IT_ITEM_MAX_NEST` (64) inside one constant's
evaluation ("constant evaluation nests too deeply").

Every const initializer evaluates during the type check: a trap is an error at the
constant (a call-free initializer leaves a trap raised in a referenced constant to that
constant, except a cycle), and a refusal defers to `flush_consts`. A constant item the reader
does not see checked (a forward reference, another component's) evaluates for that reader alone
(`item_eval_run`): its unchecked initializer may lower with other widths, so neither it nor any
caller that reads it (`item_unseen`) writes to the persistent memos or `ce_vals`; inside a
`defer_enter` retry loop (`defer_retry`), unchecked dependencies cache ephemerally in
`defer_ephem` so deep downward chains make progress and are evicted at `defer_leave`. Bitwise
`~` bails on an untyped integer literal rather than assuming 64-bit width, and generic float
comparisons (`ir::generic_cmp`) compare by `total_key`. A constant-expression
attribute argument (`Attr.expr`: the attribute table `ATTR_EXPR_KINDS` / `attr_expr_type` in
`src/ast/ast.spc` names the attributes and each argument's type) is checked and folded by its
owner's `check_item` (`tc_attr_exprs`); a failure, a refusal included, is an error at the
argument, and the value goes to `Ast.attr_vals` (`Ast::attr_value`). The layout service reads
`@align` from there: before the owner's check it answers not-ok and caches nothing
(`Svc.pending`). An explicit enum discriminant must fold there too; `Interp::discr` is the one discriminant rule the
lowering, the emitted C enum, constant evaluation, static data and `Reflect::type_info` share, for
payload enums as for bare ones. The checker rejects a duplicate value or one outside the
i32 range in a non-extern enum. A discriminant read has type i32 when a tag of the enum is
negative, else u32; the emitter sign-extends switch cases on an i32 discriminant. In
constant evaluation, a payload-less variant of a payload enum is an enum object (tag slot
only), and a static `SS_ENUM` stores the active variant's ordinal in slot 0.

## Threaded Register Bytecode VM (`src/ir/ctfe_vm.spc`)

Looping monomorphic bodies execute through a lazy 64-opcode fixed-width `u64` register bytecode VM
(`src/ir/ctfe_vm.spc`, compiled and driven from `Interp::run_bidx` / `bc_compile` / `bc_run` in
`src/ir/interp.spc`):

- **Trigger and cache:** `run_bidx` compiles a cached body slot on first run when `bc_can_run`
  allows (skipped for top-level `lint_on` probes so `top_span`/`trap_span` stay exact, bodies with
  contracts, or bodies exceeding `VM_MAX_LOCALS`) and `bc_has_back_edge` (exact 3-color iterative
  DFS from `b.entry`) detects a cycle. Acyclic bodies stay on `run_interp` unless compiled on demand
  as a pure-scalar leaf callee by `vm_exec_call_direct`. `bc_progs`/`bc_idx` clear on
  `remap_types`, `keep_view_clear`, and `release_pass`.
- **`@prove_exhaustive` (`prove_run`):** `Interp::prove_run` compiles the active kept body once
  into a single-entry cache (`pa_bc_body`/`pa_bc_owner`/`pa_bc_prog`, cleared alongside `bc_progs`)
  using `bc_compile(b, true)`, bypassing ghost, `panics if`, and `decreases` contract chains via
  `ir_ct::ghost_blocks`/`ir_ct::past_site` while compiling active `requires`/`ensures`/`invariant`/
  `assert` checks (`OP_ASSERT`). Both acyclic and looped bodies run on `bc_run` (passing `args`
  directly when `refs == 0`). `PR_OK` and depth-1 `CT_REQUIRES` rejections return immediately; any
  actual failure (`ensures`, `invariant`, plain `assert`, trap, step budget, or refusal) replays on
  `run_interp` with `lint_on = true` so spans, `top_span`, and diagnostics match bit-for-bit.
- **Dispatch and registers:** Every handler takes 5 register-passed arguments `(vm, ip, regs, tab, ins)`
  where `ins` is the pre-fetched 64-bit instruction word at `*ip`, and tail-calls the next handler
  via `tab.ops[(nins & 63) as usize]` (frameless sibling tail calls in optimized builds; `OP_TICK`
  yields every `VM_SLICE` steps to bound stack depth in `-O0`/wasm). Locals classify into `RK_BOXED`
  (authoritative in `env.slots`), `RK_INT`, `RK_BOOL`, `RK_F64`, or `RK_F32` (raw 32-bit IEEE 754
  bits in the low 32 bits of `u64`, preserving signaling NaN payloads bit-for-bit).
- **Lowering optimizations and aggregate unboxing:** `bc_compile` performs single-use `LK_NONE`
  temporary copy-coalescing (`OP_MOV` elimination) and fuses single-use integer comparisons with
  `TM_SWITCH` branches into `OP_JLE_S`/`OP_JGE_U`. Single-projection scalar array/struct operands
  and destinations lower directly (`OP_IDX_GET`/`OP_IDX_SET`, `OP_FIELD_GET`/`OP_FIELD_SET`).
  Non-escaping local fixed-size scalar arrays (`[T; N]`, up to `VM_MAX_FLAT` = 4 per frame,
  `N <= 65536`) unbox into a flat `u64` slab in `VmState.flat_arrs` with `OP_FLAT_GET`/`OP_FLAT_SET`
  handlers (`VM_TRAP_OOB` / `VM_TRAP_IDX_OOB` on out-of-bounds); `RV_LEN` and `IN_BOUNDS`/
  `IN_BOUNDS_PROVEN` checks compile into `OP_ASSERT` (`sub=1..3`) and fuse directly into the
  following `OP_FLAT_GET`/`OP_FLAT_SET` when the checked index is a single-use `LK_NONE` temp.
  Non-escaping local non-union scalar structs (`1..=8` fields with a strictly dominating
  `RV_AGGREGATE` initializer) undergo SROA into extra scalar registers (`regs[n_locals..n_regs]`);
  if any fallback statement or terminator touches an unboxed local, `bc_compile` retries with
  unboxing disabled.
- **Dynamic dependency tracking:** Inlined `std::core` fast-ops (`OP_WADD_*`, `OP_WSUB_*`,
  `OP_WMUL_*`, `OP_ROTL`, `OP_ROTR`, `OP_BITOP`) encode their `inline_refs` slot in bits 56..63 and
  set `VmState.ref_mask |= 1u64 << (ins >> 56 & 63)`. `bc_flush_inline_refs` records `note_read`
  and `note_body_edge` after execution (including on traps) only for fast-ops that actually ran, so
  untaken branches never pollute `ce_reads`/`ce_breads`.
