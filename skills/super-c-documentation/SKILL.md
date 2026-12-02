---
name: super-c-documentation
description: "Super-C comment and doc-comment rules for .spc files: delete-test, three tiers, banned filler, and formatting."
allowed-tools: Bash Read
---

# Super-C Comments and Documentation

Default is **silence**. Add a comment only when it conveys information the code or signature
cannot.

## Agent checklist

- Apply the **delete-test** to every comment: delete it, read the code; if nothing is lost, keep it deleted.
- Use the right tier: `//` module header (2-6 lines, pipeline contract), `///` on `pub` items only (caller contract, never "This function..."), `//` for internal invariants/why-nots.
- Remove restatements, control-flow narration, history/PR notes, hedging filler, commented-out code, unowned TODOs, and plan/phase labels.
- Prefer a rename or named predicate over a body comment (0-3 body comments per function).
- Format changed `.spc` files with `super-c fmt`.

## Reference files

- [rules-and-examples.md](references/rules-and-examples.md): tier examples, valid vs banned comment tables, body-comment bar, and formatting/style rules.
