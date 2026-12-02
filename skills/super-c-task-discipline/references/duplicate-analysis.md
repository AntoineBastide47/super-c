# Preventing Duplicate Analysis and Rebuilt Work

Before adding a traversal, analysis, table, map, pass, rerun, or helper in compiler code:

1. **Name the fact:** what it is, over which input, and where in the pipeline you need it.
2. **Find existing producers:** read the phase's section in
   [analyses.md](../../super-c-compiler-internals/references/analyses.md), then `git grep` `src/`
   for the fact's field, type, and function names (including earlier phases).
3. **Reuse first:** choose the first option that applies:
   - Reuse the result as is.
   - Extend the existing producer's walk.
   - Keep the result current through the transform.
   Write a new analysis only when none applies, and state why.
4. **Rerun only on invalidation:** a pass reports whether it changed input; "to be safe" is not a
   reason to rerun.
5. **Confirm and record:** grep again to confirm no second producer exists, and update
   `analyses.md` if you added or moved a reusable analysis.

## Coordination and Code Review

- Before analyzing or measuring, read existing reports, profiles, and diffs; extend them and name
  what you reused.
- One baseline per round: the coordinator builds one baseline compiler from the base commit and
  shares its path; agents do not build their own.
- Brief each agent with related findings and existing analyses in its area.
- In code review, report any second computation of an unchanged fact as a defect with both
  locations ([compiler-patterns.md](../../super-c-compiler-optimization/references/compiler-patterns.md),
  "Duplicate Analysis and Work").
