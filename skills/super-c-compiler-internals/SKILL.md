---
name: super-c-compiler-internals
description: "Super-C compiler pipeline: stages, Core IR, LIR, HIR, freeze contract, identity model, borrowck, drop elaboration, emission, and reusable analyses."
allowed-tools: Bash Read
---

# Super-C Compiler Internals

## Agent checklist

- Read only the references needed for the task; confirm pipeline order in `src/driver/emit.spc`.
- Before adding an analysis, traversal, table, or pass, read [analyses.md](references/analyses.md) and `super-c-task-discipline` ([duplicate-analysis.md](../super-c-task-discipline/references/duplicate-analysis.md)); keep `analyses.md` updated.
- Treat Core IR ownership and freeze rules as hard contracts; verify the fixpoint (`super-c-self-hosting`).

## Key Invariants

1. **Determinism:** `--jobs=N` is byte-identical to `--jobs=1`; integer IDs in source/Core IR order; hash order never leaks.
2. **Freeze contract:** semantic decision tables are final at type-check end; only append-only interning runs later ([ir-layers.md](references/ir-layers.md)).
3. **One owner:** `Package` owns modules; each stage mutates a module's `Ast` in place through its slot.
4. **Near-zero globals:** per-compile state lives in per-compile contexts; no semantic decision lives in `static mut`.

## Reference files

Read only the file the task needs:

- [pipeline.md](references/pipeline.md): stage order and ordering surprises.
- [stages.md](references/stages.md): per-stage execution in `run_package`.
- [analyses.md](references/analyses.md): reusable cross-pass analyses per phase.
- [identity-and-modules.md](references/identity-and-modules.md): `NodeId`/`ItemId`/`DefId`/`TypeId`/`ModuleId`, `Package`, lookup, mangling.
- [ir-layers.md](references/ir-layers.md): Core IR overview, header types, HIR desugar, freeze contract.
- [core-ir.md](references/core-ir.md): Core IR records, pools, tail calls, effects, replay tape (`src/ir/core.spc`).
- [core-ir-publication.md](references/core-ir-publication.md): publication/release points and consumer inventory.
- [syntax-ownership.md](references/syntax-ownership.md): module vs body arenas, `NODE_BODY`, release contract.
- [type-identity.md](references/type-identity.md): package type table, provisional vs final `TypeId`.
- [item-index.md](references/item-index.md): item schedule index, dependency edges, static visibility.
- [borrow-checker.md](references/borrow-checker.md): regions, loans, facts, universal regions, diagnostics.
- [drop-elaboration.md](references/drop-elaboration.md): `DK_*` drop kinds, `Copy`/`Free` rules, Core IR inlining.
- [ownership-analysis.md](references/ownership-analysis.md): Core IR ownership inputs, `SC_BC_VALIDATE`, `verify_drops`.
- [ctfe.md](references/ctfe.md): Core IR interpreter, constant folding, isolation, `static_assert`.
- [monomorphization.md](references/monomorphization.md): `InstGraph`, reachability, keyed extends, generic interfaces.
- [instance-specialization.md](references/instance-specialization.md): per-instance re-lowering (`has_reflect`, `has_zst_cond`), census.
- [simd-backends.md](references/simd-backends.md): CPU features, `@simd_impl`, lowering planner, dispatch copies.
- [lir.md](references/lir.md): LIR file map, invariants, optimizer jobs, constant-time check, cache.
- [native-backend.md](references/native-backend.md): native routing, header facts, refusal rule, object cache (codegen/linker: `super-c-targets`).
- [emission.md](references/emission.md): direct C invariant, buffers, probes, ABI splits, control-flow rendering.
- [output-layout.md](references/output-layout.md): emitted C tree layout, file ownership, shard policy.
