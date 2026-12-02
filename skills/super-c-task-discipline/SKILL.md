---
name: super-c-task-discipline
description: "Decision-point checklists for completion, claim verification, root-cause fixes, live-binary checks, and duplicate-analysis prevention."
allowed-tools: Bash Read
---

# Task Discipline

Repository rules live in `AGENTS.md`. Apply these decision-point gates before acting or claiming done.

## Gates

- **Completion:** Enumerate every sub-item and verify each against disk, builds, and tests. Never claim impossible without exhausting valid options. Run `super-c-skill-maintenance` after code/std/tooling changes.
- **Claims:** Check before stating (`I checked X: Y`). Recompute table totals. Reproduce bugs with the exact compiler, flags, opt level, and platform. Never claim credit for another change's metric shift.
- **Fixes:** State what the change is FOR and verify that end-to-end outcome. Zero-match scripted patches (`python`/`sed`) are failures. Work in the user's repo directly (never strand work in a temp clone/worktree). Update both sides of mirrored content. Verify build and tests after recovery.
- **Live binary:** Rebuild before measuring; confirm whether the user invokes `./super-c` or `build/debug/super-c` (`cmp` rule in `AGENTS.md`).
- **Performance:** Follow `super-c-compiler-optimization` (interleaved A/B, Mcyc/Kalloc, discard first run, track cumulative drift). Broaden tools before reporting no progress.
- **Prose & skills:** Lead with the claim, caveats once after, no self-narration. After skill edits, run `python3 skills/scripts/validate_skills.py` and `grep -rnE 'plan v|v2/|the plan|Phase-' skills/`.
- **Reuse:** Read existing reports/profiles first; share one baseline per round; `git grep` before writing a helper.

## Reference files

- [duplicate-analysis.md](references/duplicate-analysis.md): 5-step protocol before adding any compiler analysis, traversal, table, map, pass, rerun, or helper.
