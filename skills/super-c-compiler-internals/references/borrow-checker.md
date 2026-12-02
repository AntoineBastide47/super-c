# Borrow Checker

Source of truth: `src/borrowck/` (`borrowck.spc`, `flow_ir.spc`, `facts.spc`, `loans.spc`,
`dataflow.spc`) and lifetime checking in `src/typechecker/`.

`borrowck` runs after full package typecheck and **extends `TypeChecker`** (reusing state,
helpers, and diagnostics). Callee resolution is never re-derived: `call_info` is the bridge.

## Two Layers

1. **Declaration-level lifetime analysis:** return-type elision (`Self` is never elided;
   references, slices, and borrowed `dyn` are lifetime slots via `Node::has_lt_slot`), aggregate
   field lifetime naming, and modular return-lifetime checking. Each elided input lifetime is an
   anonymous universal region (only `'static` outlives it).
2. **Per-function flow analysis (`bc_fn`):**
   - `bc_ir_lower`: lowers item + closure bodies to Core IR and records the AST replay tape.
   - `bc_replay`: replays walk structure without re-traversing AST expressions.
   - `bc_ir_analyze`: checks closures before enclosing bodies through a reusable `BorrowCtx`.
     `body_features` computes IR feature bits (`FT_*`) and `loan_skip`/`stage_skip` skip
     unneeded stages (a loan-skipped body runs a moves-only walk). Above `SPARSE_MIN_CELLS`
     (2^20 origin x point cells), the solver switches from dense bitsets to sorted interval
     lists (`Solver.sparse`). Every new loan source in `facts.spc` must be covered by a feature
     bit (`SC_BC_VALIDATE=1` runs skipped stages and asserts they find nothing).
   - `bc_elaborate`: runs drop elaboration (`src/ir/drops.spc`) and stores the elaborated body
     in `irl::Keep` so emission never re-derives ownership.

## Core Soundness Model

- **Call loans & reference levels:** call results pin autoref'd receivers or `&mut` pointees
  only when the callee signature ties that parameter's lifetime to the return (`LK_MUT` when
  mutable and result grants write, else shared). Loans carry reference depth (`Loan.level`: 0
  own, 1 behind one ref, 2 saturating) so a reference's own loans stay separate from its
  referents'. Pairwise call argument conflicts (`BodyFacts.clashes`) catch overlapping borrows
  in the same call; no loan forms through raw-pointer derefs (`behind_raw`).
- **Moves, drops, and closures:** whole `&mut`/`[]mut T` copies move; storing one into a field,
  literal, or closure capture issues a reborrow loan. Only types with explicit `Free` observe
  stored borrows at drop, and only where `MoveFlow::holds_at` says the place may still be
  initialized. Closures track separate drop origins (`BodyFacts.drop_origin`), cannot escape
  parameter placeholders into `'static`/captures/other parameters, and track interior-mutable
  store targets (`UnsafeCell`, `Mutex`, channels via `Owner::interior_mask`).
- **Array views & value-arm temporaries:** array-to-slice coercion (`RV_USE` with `b=1|2`)
  borrows the array like `&a`/`&mut a`. Borrowed temporaries in `if`/`switch`/block value arms
  extend to the enclosing expression scope (`ExtCx` at `ext_depth_for`), including pruned
  build-constant blocks.
- **Indirect stores (`StoreVia`):** stores through `&mut` references (including multi-level
  `**mm = &x`) resolve flow-insensitively after the walk (`resolve_stores`), reporting escapes
  at the borrow site.
- **Universal regions (`bc_ir_universal`):** per-slot flow-insensitive check over `'static`,
  named lifetimes, and elided inputs respecting slot variance (covariant/contravariant/invariant;
  `*mut T` and bivariant slots are invariant). Function-value types carry canonical lifetime
  classes (`TyInstance.lts`, up to 126 bound / 127 outer classes; `tc_lt_value_fits` checks
  conversions via `LtSys`).

## Resource Pooling and Erasure

- `BorrowCtx::trim_scratch` bounds per-body scratch (`BC_SCRATCH_BUDGET`); published results
  never point into scratch.
- Parallel per-module jobs lease `Owner` + `BorrowCtx` slots from a mutex-guarded pool
  (`bc_slot_take`/`bc_slot_give`, never holding the lock across a job) and free slots once no
  more jobs wait.
- Lifetimes are erased from `Ty`/`TyInstance` (except function-pointer `TyInstance.lts`);
  declarations store lifetime parameters separately (`Ast::lifetimes_of`) so `generics` holds
  only mono-relevant parameters.

## Rules for Changing Borrow Checking

- Measure over-rejection on the compiler and `std` first. Broad receiver-level heuristics ("any
  `&` arg to a borrow-carrying receiver is stored") over-rejected compiler code and were
  reverted; fix the model (borrow root, reborrow vs fresh borrow), not ad-hoc heuristics.
- `str` is a long-lived field type (`self.source: str`): a borrow-carrying method result pins
  its receiver only when the receiver carries no borrow (`String::as_str` pins `String`); a
  borrow-carrying receiver passes its region through (`pin_view`). Structural slicing
  (`RV_SLICE`) of an owned container always borrows the container.
- Do not build a MIR-style point-set region engine without a concrete over-rejection: prior
  measurement found ~15 NLL divergence cases, all already accepted.
