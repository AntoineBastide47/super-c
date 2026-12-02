# Skill Authoring and Editing Rules

Read this file before creating or editing any skill or reference (mirrored in `skills/README.md`
and checked by `skills/scripts/validate_skills.py`).

## Binding Rules

1. **Progressive disclosure and size budgets.** Keep frontmatter **<= 260 B** and `SKILL.md`
   **<= 4,000 B** (target **<= 2,500 B**): routing, hard constraints, checklist, and reference
   index only. Put procedures, tables, and examples in focused `references/*.md` files
   (**<= 18,000 B** per file; enforced by `validate_skills.py`) so repeated `SKILL.md` loads stay
   cheap and reading one reference does not flood context. Split any reference that grows past
   its budget by topic.
2. **Route, do not transcribe source code.** Document contracts, invariants, and file entrypoints.
   Never transcribe private helpers, struct fields, or per-pass heuristics into prose or giant
   tables; point to the `.spc` file so readers inspect live code with `git grep`.
3. **One canonical owner per fact.** State each rule, command, table, or quirk once in its owning
   skill and link to it elsewhere:
   - Repository rules live in `AGENTS.md`; do not repeat them in skills.
   - Fixpoint and bootstrap live in `super-c-self-hosting`.
   - Native codegen, object writers, and linkers live in `super-c-targets`;
     `super-c-compiler-internals` keeps only a short routing pointer.
   - Comment rules live in `super-c-documentation`, not `super-c-language`.
   - Test design lives in `super-c-test-design`, concurrency tests in `super-c-concurrency`, and
     runner mechanics in `super-c-testing`.
   - Never copy large source tables (`CPU_FEATURES`, `TARGETS`) into Markdown.
4. **Keep lines and cells short.** Lines must stay under 2,000 characters (`validate_skills.py`).
   Move multi-sentence explanations out of table cells into headed subsections.
5. **Current behavior only.** Delete PR history, before/after benchmark tables, superseded
   designs, deleted-tool comparisons, single-machine timings, calendar dates (`202x-xx`), and
   obsolete "until a release" notes. Record current contracts or the command that measures them.
6. **Super-C specific only.** Omit generic CS textbook advice and cross-language comparison tables
   (Go, Odin, C++).
7. **File placement discipline.** Put each fact in the file its title names; never park unrelated
   CI, WASI, or emitter notes inside another topic's reference.
8. **Reusable analyses only.** `super-c-compiler-internals/references/analyses.md` lists only
   durable cross-pass or reusable analyses, never private single-call helpers.
9. **Clean structure and zero junk.** Index every `references/*.md` file in `SKILL.md`. No doubled
   headings (`# Title` followed by `## Title`). No cross-skill boilerplate (`"see Header Types"`
   outside `super-c-ffi`). No plan/phase references (`grep -rnE 'plan v|v2/|the plan|Phase-' skills/`).
   Update the git tag in `skills/README.md` on releases and keep `.pyc`/`.DS_Store` out of git.

## Canonical Skill Scope

| Skill | Owns | Update when |
|---|---|---|
| `super-c-binary` | CLI subcommands, flags, `build.toml`, env vars, profiles, generated output | Subcommand, flag, env var, or manifest key changes |
| `super-c-language` | Syntax, semantics, type system, generics, ownership, proofs, SIMD surface, style | Language construct, semantics, or style contract changes |
| `super-c-compiler-internals` | Pipeline stages, Core IR, LIR overview, HIR, freeze contract, reusable analyses | Pass order, IR contract, freeze rule, or reusable analysis changes |
| `super-c-targets` | Target table, platform layer, native codegen, ISA parts, object writers, linkers | Target row, backend contract, object format, or linker changes |
| `super-c-compiler-optimization` | Profiling protocol, measurement, proven compiler patterns, rejected levers | Profiling/benchmark protocol, pattern, or rejected lever changes |
| `super-c-self-hosting` | Fixpoint contract, bootstrap workflow, platform quirks, porting gotchas | Bootstrap sequence, fixpoint protocol, or platform quirk changes |
| `super-c-testing` | `@test` lifecycle, fixtures, runner mechanics, leak tracker, compiler corpus | Test attributes, fixtures, runner, or corpus helpers change |
| `super-c-test-design` | Oracle ladder, assertion quality, batching, cache rules, test CPU/energy cost | Oracle strategy, batching rule, or test cache policy changes |
| `super-c-ffi` | `extern "C"`, headers, C types, `@link`, `str`/NUL, `@unsafe`, `bindgen` | FFI syntax, attribute behavior, or string interop changes |
| `super-c-concurrency` | `launch`, coroutines, scheduler, `Send`/`Sync`, sync/channels, cancellation, tests | Concurrency primitive, scheduler, or concurrency test rule changes |
| `super-c-documentation` | Comment rules, three doc tiers, delete-test, banned filler | Comment or documentation policy changes |
| `super-c-task-discipline` | Decision-point checklists and duplicate-analysis protocol | New recurring failure mode or lifted standing rule |
| `super-c-skill-maintenance` | Stale-skill review policy, authoring rules, skill scope table | Skill policy, authoring rules, or skill roster changes |
