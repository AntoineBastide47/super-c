# 0003: Prover TCB and Ownership Verification Boundaries

Status: Accepted

## Context

Super-C verifies memory safety (borrows, moves, deterministic drops) and formal contracts
(`requires`, `ensures`, `invariant`, linear `owns` resources) ahead of code generation. Coupling
verification soundness to complex solver heuristics or letting drop insertion run before borrow
validation makes bugs hard to audit and invites soundness holes.

## Decision

1. **Small prover TCB:** The verification engine separates untrusted search (`src/prove/solver.spc`,
   `src/prove/sat.spc`, `src/prove/path_facts.spc`) from a small Trusted Computing Base
   (`src/prove/terms.spc`, `src/prove/blast.spc`, `src/prove/kernel.spc`). Unsatisfiability
   proofs emitted by the solver are independently checked by the kernel (LRAT for propositional
   refutations and Farkas certificates for linear arithmetic) before a contract is accepted.
2. **Linear `owns` version chains:** Resource ownership predicates track explicit state versions
   and reject laundering across copies, aliasing, or unverified branches (`src/prove/prove.spc`).
3. **Core IR borrowck and one-shot drop elaboration:** Borrow checking (`src/borrowck/`) runs over
   Core IR flow graphs (`src/borrowck/flow_ir.spc`) with explicit loan sets and move-path
   tracking. Once borrowck succeeds, `src/ir/drops.spc` performs one-shot `DK_*` drop elaboration
   so every exit path drops initialized owned values exactly once.

We rejected trusting raw CDCL/SMT return codes without proof checking and rejected ad-hoc AST-level
drop insertion because both expand the trusted codebase and fail on complex CFG merges.

## Consequences

- Bugs in solver heuristics can cause verification failure or timeouts, not false acceptance of
  invalid proofs, as long as the kernel and lowering into TCB terms remain sound.
- New Core IR instructions that create, move, or reborrow places must update both borrowck move
  paths and `DK_*` drop elaboration.

## Invariants

- Untrusted solver results are never accepted without passing `src/prove/kernel.spc` certificate checks (`src/prove/prove.spc`, `src/prove/terms.spc`, `src/prove/blast.spc`).
- Borrow checking completes before `DK_*` drop elaboration mutates control-flow exits (`src/borrowck/borrowck.spc`, `src/borrowck/move_paths.spc`, `src/ir/drops.spc`).
- Every move/drop decision agrees on place initialization state across CFG joins (`src/borrowck/dataflow.spc`, `src/ir/drops.spc`).
