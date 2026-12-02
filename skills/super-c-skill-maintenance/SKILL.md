---
name: super-c-skill-maintenance
description: "Post-task stale-skill review and skill authoring policy. Run at the end of code/std/tooling changes or before editing skills/."
allowed-tools: Bash Read
---

# Super-C Skill Maintenance

## Agent checklist

- **After a code task (default):** run `python3 skills/scripts/validate_skills.py --report`, flag only wrong, contradictory, or materially incomplete claims. Do not edit skills unless asked.
- **When editing skills:** read [authoring-rules.md](references/authoring-rules.md) and `skills/README.md`, then run `python3 skills/scripts/validate_skills.py` and `grep -rnE 'plan v|v2/|the plan|Phase-' skills/`.

## Stale-Skill Threshold

**Flag** when a change:
- Adds, removes, or renames a subcommand, flag, environment variable, or attribute
- Changes documented language syntax/semantics, pipeline order, reusable analyses, fixpoint/bootstrap, concurrency, FFI, target layers, test harness, or invariants

**Do NOT flag** when a change:
- Fixes a bug, refactors internals, or improves performance without changing documented behavior/contracts
- Adds a lint in an existing category or touches undocumented files

## Handoff Format

```
Skills that need updating after this change:

1. super-c-binary (references/build-toml.md, "Common flags"):
   Stale: `--target-cpu` is omitted.
   Correct: add `--target-cpu=NAME` to the table.
```

If none: `No skills need updating: this change does not affect any documented behavior.`

## Reference files

- [authoring-rules.md](references/authoring-rules.md): skill authoring/editing rules, progressive-disclosure size budgets, and canonical 13-skill scope table (read only when editing skills).
