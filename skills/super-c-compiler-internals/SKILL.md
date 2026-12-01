---
name: super-c-compiler-internals
description: "How the Super-C compiler pipeline works: stages from lexing to linking, data structures between stages, Core IR surface, LIR overview, HIR layer, the freeze contract, identity model, and reusable analyses. Use when modifying compiler passes, adding language features, or debugging compilation failures."
allowed-tools: Bash Read
---

# Super-C Compiler Internals

## Agent checklist

- Read only the linked references needed for the task.
- Confirm pipeline order in `src/driver/emit.spc`.
- Before adding an analysis, traversal, table, or pass, check [analyses.md](references/analyses.md) and reuse or extend an existing producer (`super-c-task-discipline` section 7). Keep `analyses.md` current in the same change.
- Treat typed facts and Core IR ownership rules as hard contracts.
- Run the self-hosting fixpoint procedure (`super-c-self-hosting`) for compiler changes.

## Key Invariants

1. **Determinism.** Two serial runs generate identical output, and `--jobs=N` is byte-identical to `--jobs=1`. Facts are integers in Core IR order; indexes are built in deterministic module and source order; hash-iteration order never leaks out.
2. **Freeze contract.** Semantic decision tables are final at type-check completion; append-only interning is the one sanctioned later mutation ([ir-layers.md](references/ir-layers.md)).
3. **One owner.** Each mutable piece of state has one canonical owner. `Package` owns modules; each stage mutates a module's `Ast` in place through its slot.
4. **Near-zero global state.** Per-compile state lives in per-compile contexts (`Lexer`, `Parser`, `Ast`, `TypeChecker`, ...). Only process-wide settings, diagnostics, and one emission pool use `static mut` (`git grep -n 'static mut' -- src`). No semantic decision lives in a global.
5. **Direct C (`--emit-c`).** The C emitter (`src/emit/cemit.spc`) moves values by assignment, compound literal, or lane loop rather than `memcpy` into copy-only temporaries, coalescing copies, folding single-use pure expressions and addresses, and leaving temporaries only where intervening effects require them. `memcpy`/`memmove` stay only where C has no other legal spelling (array copy, bitcast, potentially overlapping raw pointers).

## Reference files

Read only the file the task needs:

- [pipeline.md](references/pipeline.md): stage order from lexing to linking and surprise ordering facts.
- [stages.md](references/stages.md): execution details of each stage in `run_package`.
- [analyses.md](references/analyses.md): durable cross-pass and reusable analyses per phase; read before adding a pass or table.
- [identity-and-modules.md](references/identity-and-modules.md): `NodeId`, `ItemId`, `DefId`, `TypeId`, `ModuleId`, `Package`, lookup, and mangling.
- [ir-layers.md](references/ir-layers.md): Core IR overview, field order, header types, HIR desugar stage, and freeze contract.
- [core-ir.md](references/core-ir.md): Core IR records, pools, tail calls, effects, and replay tape (`src/ir/core.spc`).
- [core-ir-publication.md](references/core-ir-publication.md): Core IR publication point, body-syntax release point, and consumer inventory.
- [syntax-ownership.md](references/syntax-ownership.md): module vs body syntax arenas, `NODE_BODY` rules, release contract, and LSP closed-document release.
- [type-identity.md](references/type-identity.md): package type table, provisional vs final `TypeId`, and publication checkpoints.
- [item-index.md](references/item-index.md): item schedule index, dependency edges, static visibility rule, and scheduler.
- [borrow-checker.md](references/borrow-checker.md): regions, loans, facts, universal regions, and diagnostics.
- [drop-elaboration.md](references/drop-elaboration.md): `DK_*` drop classifications, `Copy`/`Free` ownership rules, and Core IR inlining.
- [ownership-analysis.md](references/ownership-analysis.md): Core IR ownership analysis inputs and `SC_BC_VALIDATE` / `verify_drops` contract.
- [ctfe.md](references/ctfe.md): Core IR interpreter, constant folding, isolation, and per-instance `static_assert`.
- [monomorphization.md](references/monomorphization.md): `InstGraph`, reachability, keyed extends, generic interfaces, and emit order.
- [instance-specialization.md](references/instance-specialization.md): per-instance re-lowering (`has_reflect`, `has_zst_cond`), census output, and width-generic closure bound.
- [simd-backends.md](references/simd-backends.md): CPU feature sets, `@simd_impl` backend table, lowering planner, and run-time dispatch copies.
- [lir.md](references/lir.md): LIR file map, invariants, optimizer job pipeline, constant-time check, and optimizer cache.
- [native-backend.md](references/native-backend.md): native backend routing, header facts, refusal rule, and object key caching (codegen/linker detail lives in `super-c-targets`).
- [emission.md](references/emission.md): C emission buffers, probes, ABI splits, and control-flow rendering.
- [output-layout.md](references/output-layout.md): emitted C tree layout, file ownership, and shard policy.
