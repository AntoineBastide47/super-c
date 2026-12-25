# Architecture Decision Records (ADRs)

This directory holds concise Architecture Decision Records for cross-cutting Super-C compiler and
`std` design decisions.

## When to Write an ADR

- **Write an ADR** when a decision spans multiple compiler passes, subsystems, or `std`/compiler
  boundaries (for example: IR freeze invariants, ABI/layout guarantees, bootstrap/fixpoint
  constraints, ownership or borrowck rules, or rejected system-wide alternatives).
- **Keep a Tier 3 `//` comment** when an invariant is local to a single file or function. If a
  local comment cites an ADR, keep the reference to one short line (for example,
  `// Must preserve sorted emission order (see docs/adr/0001-...).`).

## Naming Rule

Name every ADR file:

```text
NNNN-short-kebab-title.md
```

- `NNNN`: four-digit zero-padded sequence number (`0001`, `0002`, ...), immutable once merged.
- `short-kebab-title`: 2–5 lowercase ASCII words separated by hyphens.
- If a later decision replaces an earlier ADR, add `Superseded by NNNN` at the top of the old
  file instead of deleting or renumbering it.

## Template

Every ADR uses four short sections:

```markdown
# NNNN: Short Title

Status: Accepted

## Context

Concrete problem, constraints, and forces that required a decision.

## Decision

Chosen design and why the main alternative(s) were rejected.

## Consequences

Trade-offs, costs, and follow-on constraints imposed on the codebase.

## Invariants

- Concrete, testable invariant future changes must preserve (cite owning `.spc` paths).
```

## Index

| ID | Title | Status | Scope |
|---|---|---|---|
| [0001](0001-ast-freeze-and-bootstrap-layout.md) | AST Freeze and Bootstrap Layout Contracts | Accepted | Frontend, Core IR, Bootstrap |
| [0002](0002-deterministic-parallel-pipeline-caching.md) | Deterministic Parallel Pipeline and Caching | Accepted | Driver, Caches, Linker |
| [0003](0003-prover-tcb-and-ownership-checks.md) | Prover TCB and Ownership Verification Boundaries | Accepted | Prover, Borrowck, Drops |
| [0004](0004-internal-abi-and-native-backends.md) | Internal Calling Conventions and Native Backends | Accepted | Target Backends, ABI, IPRA |
| [0005](0005-concurrency-runtime-and-secret-barriers.md) | Concurrency Runtime and Constant-Time Secret Boundaries | Accepted | `std/parallel`, LIR `ct`, `std/crypto` |
| [0006](0006-std-allocators-simd-total-order.md) | Standard Library Allocators, Total Float Order, and SIMD Tiers | Accepted | `std/alloc`, `std/float`, `std/simd`, `std/collections` |
