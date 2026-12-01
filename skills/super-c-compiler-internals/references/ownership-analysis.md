# Ownership Analysis and Drop Verification

The borrow, move, and drop analyses run directly from typed Core IR facts using one reusable
`BorrowCtx` per worker (`src/borrowck/`).

## Analysis Inputs

| Product | Producer | Input |
|---|---|---|
| Move paths (`MoveForest`, `borrowck/move_paths.spc`) | `build_into(body)` | Locals, places, field/downcast projections (deref/index cuts) |
| CFG (`Cfg`, `borrowck/dataflow.spc`) | `build_into`, `build_preds` | Terminators, successors, predecessors, RPO, acyclic bit |
| Facts (`BodyFacts`, `borrowck/facts.spc`) | `Owner::generate_into(.., loans)` | Statements/terminators, callee signatures, ownership oracle (loans optional) |
| Loans (`Solver`, `borrowck/loans.spc`) | `build_into` | Facts, CFG, liveness |
| Move/init (`MoveFlow`, `borrowck/dataflow.spc`) | `build_into` | Forest, event ranges, CFG |
| Drop schedule (`Schedule`, `ir/drops.spc`) | `elaborate_into` + `insert_drops` | Move/init solution, events, forest, ownership oracle |

The replay tape (`bc_replay`) remains authoritative for the AST-side flow tracker (regions,
lifetimes, marks, loop rechecks, closure capture bits).

## Elaboration Point

Drop elaboration runs once per kept body at the end of `bc_ir_analyze` (`flow_ir::bc_elaborate`):
1. Records `CoreBody.inline_size_ok` on the pre-elaboration shape.
2. Skips bodies with neither `FT_OWNED` nor projected owning stores (`drops::assign_may_schedule`).
3. Builds CFG/move-init if skipped earlier, runs `elaborate_into` + `insert_drops` using pooled
   `BorrowCtx.el`, and stores the elaborated body in `irl::Keep`.
4. Emission's `DropCtx::apply_drops` elaborates only bodies lowered during emission
   (per-instance re-lowerings, macro wrappers), before the Core IR inliner splices already
   elaborated callees.

## Validation Checks (`SC_BC_VALIDATE=1`)

`ci/gate.sh` runs fixpoint and worker-identity builds under `SC_BC_VALIDATE=1`, checking:
- Valid move-path parents, sized init rows, valid loan origins, located borrow errors.
- Exact agreement between dense bitset and sparse list loan solvers (`Solver::assert_agrees`).
- Tight monotone queue bounds (`Liveness`, `MoveFlow`, `Solver`).
- Skipped stages produce zero loans, move events, diagnostics, or scheduled drops.
- Structural (`ir::verify`) and independent ownership (`drops::verify_drops`) verification on
  every valid elaborated body: every owning path released once per path, guarded where paths
  disagree, nothing left held at return, partial struct/tuple/enum moves drop remaining owned
  members (`DK_FIELD`, `drops::part_drops`), guarded `switch` arm failures write bindings back.
