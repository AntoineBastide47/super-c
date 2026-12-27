---
name: super-c-documentation
description: "Super-C comment and doc-comment rules for .spc files: delete-test, three tiers, triage taxonomy, and /// format."
allowed-tools: Bash Read
---

# Super-C Comments and Documentation

Default is **silence**. Add a comment only when it conveys information the code or signature
cannot.

## Core rules

- **Delete-test:** delete the comment and read the code; if nothing is lost, keep it deleted.
- **Tier 1 (`//` module header):** 2–6 lines before imports, present tense, information-first,
  stating inputs, outputs, and 1–2 caller invariants.
- **Tier 2 (`///` API doc):** `pub` items, `pub` fields of `pub struct`/`pub union`, and variants
  of `pub enum` (never private items or private fields; `pub(package)`/`pub(module)` for
  non-obvious internal contracts). First paragraph is the summary contract; never start with
  "This function/struct...".
- **Tier 3 (`//` internal note):** non-obvious invariants, safety preconditions, why-nots,
  bootstrap/fixpoint constraints, cross-pass protocols, recovery semantics, core internal state
  structs (ownership/lifetime/field layout), and algorithm contracts + phase landmarks in long
  multi-phase functions (`>= 150` lines).
- **Four-bucket triage:** classify existing comments as **Tautology** (delete), **Stale**
  (delete), **Excuse** (delete and fix or record the defect), or **Decision Record / Invariant**
  (keep concise local invariant as Tier 3 `//`; document cross-module contracts once in the
  owning module header or skill reference).

## Agent checklist

- Apply the delete-test to every new or edited comment.
- Follow the `///` format parsed by `src/doc/extract.spc` (summary, terse lead-ins, intra-doc
  links, fenced doc-tests).
- Triage touched files with the four-bucket taxonomy; never preserve excuse prose.
- Prefer a rename, named predicate, or `assert` over trivial body comments; in long multi-phase
  functions (`>= 150` lines), document the algorithm contract and major phase invariants.
- Verify docs with `super-c lint --docs`, `super-c doc --check`, and `super-c doc --test`, then
  format changed `.spc` files with `super-c fmt`.

## Reference files

- [rules-and-examples.md](references/rules-and-examples.md): three tiers, four-bucket triage
  taxonomy, valid vs banned comments, body-comment bar, and style rules.
- [doc-format.md](references/doc-format.md): canonical `///` format matching `src/doc/extract.spc`,
  lead-in sections, intra-doc links, fenced doc-tests, trailing docs, and enforcement commands.
