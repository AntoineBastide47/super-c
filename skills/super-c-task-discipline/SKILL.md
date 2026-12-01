---
name: super-c-task-discipline
description: "Checkable decision-point procedures that prevent recurring agent failures: completion audit, delivery checks, claim checks, root-cause tracing, performance hygiene, and the 5-step duplicate-analysis protocol. Read at the start of every task and before reporting done."
allowed-tools: Bash Read
---

# Task Discipline

Repository-wide standing rules live in `AGENTS.md` and bind every task. This skill adds only
the checkable decision-point procedures that prevent recurring failures.

## 1. Before Stopping or Reporting Done

- Enumerate every sub-item of the original request and verify each against files on disk,
  builds, and test runs, not against recollection.
- Never stop mid-task to ask "should I continue?" on requested work. Put anything out of
  scope in an explicit "not done" list with its reason.
- Never declare a goal impossible without exhausting valid approaches.
- Apply `super-c-skill-maintenance` at the end of every code, language, std, or tooling change.

## 2. Before Stating a Checkable Fact

- Run the command or read the source first (`I checked X: Y`).
- Recompute table totals and verify internal consistency.
- Reproduce bugs with the exact compiler, flags, optimization level, and platform reported.
- Never claim credit for a metric movement caused by another change.

## 3. Before Implementing and After Fixing

- State what the change is FOR, then verify that end-to-end purpose is achieved (not just
  that a named helper exists).
- If a symptom recurs after a fix, stop patching symptoms: trace the mechanism to its origin.
- If a scripted patch (`python`/`sed`) matches zero occurrences, treat it as a failure to report.
- Never delete files you did not create without confirming their role.
- Review `git status` after any broad `git add`; commit only what the task touched.
- After a recovery attempt, verify the build and tests pass before claiming recovery.

## 4. Before Claiming a Fix Is Live

- Know whether the user runs `./super-c` or `build/debug/super-c`; rebuild before measuring
  and state when `./super-c` is stale (`cmp` protocol in `AGENTS.md`).
- Work in the user's repository directly; never strand work in a temp clone or worktree.
- When two locations mirror content, update both or state which one was left.

## 5. Before Performance Work

- Follow `super-c-compiler-optimization` unprompted: profile first, then hotspots/allocations,
  compaction, complexity, assembly, in that order.
- Use interleaved A/B on clean builds, judge on cycles/allocations (not wall-clock), discard
  the first post-rebuild run, and track cumulative drift across the session.
- Broaden the toolbox yourself (web search, assembly, alternative algorithms) before reporting
  no progress.

## 6. Before Writing Docs or Prose

- Lead with the claim; put caveats after, once. State each fact once at its strongest location.
- No self-narration ("we now turn to...", "having established...").
- When editing skills, follow `super-c-skill-maintenance` authoring rules and run
  `python3 skills/scripts/validate_skills.py` plus
  `grep -rnE 'plan v|v2/|the plan|Phase-' skills/`.

## 7. Preventing Rebuilt Work and Duplicate Analysis

- Before analyzing or measuring, read existing reports, profiles, and diffs; extend them and
  name what you reused.
- One baseline per round: the coordinator builds one baseline compiler from the base commit
  and shares its path; agents do not build their own.
- Before writing a helper, search for an existing one (`git grep -n "fn <name>" -- src std tests`).
- Brief each agent with related findings and existing analyses in its area.

**Before adding a traversal, analysis, table, map, pass, rerun, or helper in compiler code:**

1. Name the fact: what it is, over which input, and where in the pipeline you need it.
2. Find existing producers: read the phase's section in
   [analyses.md](../super-c-compiler-internals/references/analyses.md), then `git grep` `src/`
   for the fact's field, type, and function names (including earlier phases).
3. Choose the first option that applies: reuse the result as is; extend the producer's walk;
   keep the result current through the transform. Write a new analysis only when none applies,
   and state why.
4. Rerun an analysis only after a change that invalidates it. A pass reports whether it
   changed input; "to be safe" is not a reason to rerun.
5. After the change, grep again to confirm no second producer exists, and update
   `analyses.md` if you added or moved a reusable analysis.

When reviewing code, report any second computation of an unchanged fact as a defect with both
locations ([compiler-patterns.md](../super-c-compiler-optimization/references/compiler-patterns.md),
"Duplicate Analysis and Work").

## Rationalizations to Reject

- "I'll report progress and let the user decide." The user decided when they asked. Continue.
- "This sub-item is minor, I'll skip it quietly." List it or do it.
- "The fix is obviously right, no need to rebuild/measure." Verify the exact binary on disk.
- "The question implies they want it fixed." A question gets an answer and zero edits.
- "The patch script ran without errors." Zero matches also runs without errors.
- "My pass needs its own order, dominators, or use counts; they are cheap." Find the producer.
