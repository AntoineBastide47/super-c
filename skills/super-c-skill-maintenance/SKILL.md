---
name: super-c-skill-maintenance
description: "Keeps the Super-C skills directory accurate, concise, and free of duplication. Fires at the END of a code task to flag stale skills, and governs every edit to skills/ with strict authoring rules. Use proactively after completing any change to the compiler, language, build system, or standard library, or before writing or editing any skill file."
allowed-tools: Bash Read
---

# Super-C Skill Maintenance

## Agent checklist

- After a code task: inspect the diff, run `python3 skills/scripts/validate_skills.py --report`, and flag only wrong, contradictory, or materially incomplete claims.
- When editing skills: apply every authoring rule below and in `skills/README.md`, then run `python3 skills/scripts/validate_skills.py`.
- Name the affected skill, section, stale claim, and corrected claim in the handoff.

## Two Modes

1. **Post-task stale review (default at end of code tasks):** Do not edit skills yourself unless asked. Report what became stale and why.
2. **Skill authoring and editing (when asked to write or update skills):** Follow the authoring rules below strictly so skills stay fast for models to read and never accumulate bloat or drift.

## Skill Authoring and Editing Rules

Every new or edited skill file must satisfy all rules below (mirrored in `skills/README.md` and checked by `skills/scripts/validate_skills.py`):

1. **Route, do not transcribe source code.** Document contracts, invariants, and file entrypoints. Never turn a skill or reference into a prose transcript of private helper functions, struct fields, or per-pass heuristics (for example, dumping `opt.spc`, `a64gen.spc`, `x64gen.spc`, or `Prover` internals into a Markdown table). Point to the `.spc` file instead so models read current code directly.
2. **One canonical owner per fact.** State each rule, CLI command, platform quirk, or table in one skill and link to it from everywhere else:
   - Repository rules live in `AGENTS.md`; do not copy them into skills.
   - Fixpoint and bootstrap live in `super-c-self-hosting`; do not copy them into optimization or binary skills.
   - Native codegen, object writers, and linkers live in `super-c-targets`; `super-c-compiler-internals` keeps only a short routing table.
   - Comment rules live in `super-c-documentation`; do not repeat them in `super-c-language`.
   - Test design rules live in `super-c-test-design`, concurrency test rules in `super-c-concurrency`, and test harness mechanics in `super-c-testing`.
   - Never copy large source tables (such as `CPU_FEATURES` or `TARGETS`) into Markdown; point to the source file.
3. **Keep `SKILL.md` lean and every line short.** `SKILL.md` holds routing, hard contracts, and checklists only; move implementation detail into `references/`. Keep table cells concise (no multi-kilobyte single-line cells; lines must stay under 2,000 characters).
4. **Keep only current contracts; delete history.** Never leave archived PR write-ups, before/after benchmark tables, superseded design narratives, deleted-tool comparisons (such as the old C reference compiler), single-machine timings, calendar dates (`202x-xx`), or obsolete "until a release" transition notes in skills. Record current thresholds or the command that measures them.
5. **Keep only Super-C-specific guidance.** Do not include generic CS textbook advice (big-O chains, stack vs heap basics, "keep functions small", "hash map for small N") or multi-language comparison tables (Go, Odin, C++).
6. **Put facts in the file their title names.** Never park unrelated CI cache layouts, WASI test notes, or C-emitter flags inside an unrelated reference (such as `leak-detection.md`, `running-tests.md`, or `drop-elaboration.md`).
7. **Keep the analysis inventory reusable.** `super-c-compiler-internals/references/analyses.md` lists only durable cross-pass or reusable analyses, never private single-call helpers (`not stored | per call`).
8. **Maintain clean structure and zero junk.**
   - List every `references/*.md` file in its skill's `SKILL.md` index.
   - Do not double headings (`# Title` followed immediately by `## Title`).
   - Do not copy cross-skill boilerplate (`"see Header Types"` belongs only in `super-c-ffi`, if used at all).
   - Remove plan or phase references (`grep -rnE 'plan v|v2/|the plan|Phase-' skills/`).
   - Keep `skills/README.md` verification tag current on release updates and keep `.pyc` / `.DS_Store` out of git.

## Stale-Skill Review Threshold

**Flag** when a change:
- Adds, removes, or renames a subcommand, flag, or environment variable
- Changes the syntax or semantics of a documented language construct
- Alters pipeline order, adds/removes a pass, or moves a reusable analysis
- Changes the self-hosting contract, fixpoint protocol, or bootstrap workflow
- Adds or changes a concurrency primitive, FFI mechanism, target layer, or test harness contract
- Changes a documented invariant (freeze contract, determinism, ownership rules) or policy

**Do NOT flag** when a change:
- Fixes a bug without changing documented behavior
- Refactors internals without changing contracts or pipeline architecture
- Improves performance without changing the optimization protocol
- Adds a lint or diagnostic already covered by an existing category
- Touches files not covered by any skill

## Skills and Their Scope

| Skill | Canonical owner of | Update when |
|---|---|---|
| `super-c-binary` | CLI subcommands, flags, `build.toml`, env vars, profiles, generated output | Subcommand, flag, env var, or manifest key changes |
| `super-c-language` | Syntax, semantics, type system, generics, ownership, proofs, SIMD surface, style | Language construct, semantics, or style contract changes |
| `super-c-compiler-internals` | Pipeline stages, Core IR, LIR overview, HIR, freeze contract, reusable analyses | Pass order, IR contract, freeze rule, or reusable analysis changes |
| `super-c-targets` | Target table, platform layer, native codegen, ISA parts, object writers, linkers | Target row, backend contract, object format, or linker changes |
| `super-c-compiler-optimization` | Profiling protocol, measurement, proven compiler patterns, rejected levers | Profiling/benchmark protocol, pattern, or rejected lever changes |
| `super-c-self-hosting` | Fixpoint contract, bootstrap workflow, platform quirks, self-host porting gotchas | Bootstrap sequence, fixpoint protocol, or platform quirk changes |
| `super-c-testing` | `@test` lifecycle, fixtures, runner mechanics, leak tracker, compiler corpus | Test attributes, fixtures, runner, or corpus helpers change |
| `super-c-test-design` | Oracle ladder, assertion quality, batching, cache rules, test CPU/energy cost | Oracle strategy, batching rule, or test cache policy changes |
| `super-c-ffi` | `extern "C"`, headers, C types, `@link`, `str`/NUL, `@unsafe`, `bindgen` | FFI syntax, attribute behavior, or string interop changes |
| `super-c-concurrency` | `launch`, coroutines, scheduler, `Send`/`Sync`, sync/channels, cancellation, concurrency tests | Concurrency primitive, scheduler, or concurrency test rule changes |
| `super-c-documentation` | Comment rules, three doc tiers, delete-test, banned filler | Comment or documentation policy changes |
| `super-c-task-discipline` | Decision-point checklists and duplicate-analysis protocol | New recurring failure mode or lifted standing rule |
| `super-c-skill-maintenance` | Stale-skill review policy, skill authoring rules, skill scope table | Skill policy, authoring rules, or skill roster changes |

## Handoff Report Format

When flagging stale skills after a code change, group related edits per skill and name the section, stale claim, and corrected claim:

```
Skills that need updating after this change:

1. super-c-binary (references/build-toml.md, "Common flags"):
   Stale: `--target-cpu` is omitted.
   Correct: add `--target-cpu=NAME` to the table.
```

If no skill is stale:

```
No skills need updating: this change does not affect any documented behavior.
```

Prioritize wrong or contradictory claims over minor omissions.
