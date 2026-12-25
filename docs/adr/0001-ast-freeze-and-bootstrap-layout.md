# 0001: AST Freeze and Bootstrap Layout Contracts

Status: Accepted

## Context

Super-C is self-hosting and verifies every compiler build against a byte-identical two-generation
fixpoint. Frontend data structures (`TokenType`, `NodeKind`, `AttrKind`, `Ast`, `TypePool`,
`TypedFacts`, and Core IR) cross module, parallel worker, and bootstrap-generation boundaries.
Any silent layout drift, post-freeze AST mutation, or unstable discriminant numbering breaks
two-generation fixpoint builds, `.tu_cache` images, or parallel worker isolation.

## Decision

1. **Append-only bootstrap enums:** `TokenType`, `NodeKind`, `AttrKind`, and target platform/ISA
   tables (`OSES`, `ISAS`) preserve existing discriminants and append new variants only at the end.
2. **Dual-arena AST with bit-30 body tag:** Parsed nodes split between header declarations and
   function bodies (`NODE_BODY` bit 30 in `NodeId`), allowing body parsing and memory release
   without invalidating top-level declaration indices.
3. **Provisional type interning and `TypedFacts` freeze:** Generic instantiation and parallel
   typecheck intern provisional entries tagged with `TYPE_PROV`, then commit into a sealed
   `TypedFacts` table before lowering. Downstream passes read frozen `TypedFacts` and never mutate
   AST or type-pool entries.
4. **Sealed Core IR arena:** Lowering translates typed AST into a flat arena in `src/ir/core.spc`
   that is verified by `src/ir/verify.spc` before borrowck, drop elaboration, proving, or LIR
   lowering run.

We rejected mutable shared AST/type tables with locks because lock-ordered interning introduces
non-deterministic IDs across worker counts and breaks `--jobs=1 == --jobs=N`.

## Consequences

- Parallel workers can parse and check disjoint subtrees without mutating shared header arenas.
- Adding a new AST node or token requires appending at the tail of the enum rather than inserting
  mid-list.
- Post-typecheck passes (borrowck, drop elaboration, prover, LIR, doc/LSP consumers) operate over
  immutable, indexed tables rather than ad-hoc AST mutation.

## Invariants

- `TokenType`, `NodeKind`, `AttrKind`, and target table indices are append-only (`src/lexer/token_type.spc`, `src/ast/ast.spc`, `src/target/table.spc`).
- `NODE_BODY` (bit 30) separates body-arena `NodeId` values from top-level header `NodeId` values (`src/ast/ast.spc`, `src/ast/parser.spc`).
- No pass mutates `Ast` or `TypePool` after `TypedFacts` freezes (`src/typechecker/typechecker.spc`, `src/hir/lower.spc`, `src/ir/lower.spc`).
- Core IR passes preserve the verifier invariants checked by `src/ir/verify.spc` (`src/ir/core.spc`, `src/ir/facts.spc`).
