# Super-C skill policy

The skills in this directory are the operational documentation for the Super-C
compiler and language.

Verified against git tag: `v0.17.38`

## Precedence

1. The current user request.
2. `AGENTS.md` for repository-wide rules.
3. The skill selected for the task.
4. References linked by that skill.
5. Current source code when documentation and code disagree.

Report a disagreement. Do not add a workaround to make stale documentation appear
correct.

## Skill layout

- `SKILL.md` contains routing, hard constraints, the agent checklist, and an index
  of every file in `references/`.
- `references/` contains focused procedures, contracts, and file pointers.
- `scripts/` contains deterministic validation or analysis tools.

Read only the selected skill and the references needed for the task. The compiler
source is authoritative for volatile details such as flags, environment variables,
pipeline order, and internal helper names.

## Skill authoring rules

Every edit to a skill or reference must obey these rules (checked by
`skills/scripts/validate_skills.py`):

1. **Progressive disclosure and size budgets.** Keep frontmatter **<= 260 B** and
   `SKILL.md` **<= 4,000 B** (target **<= 2,500 B**): routing, hard constraints,
   checklist, and reference index only. Put procedures, tables, and examples in
   focused `references/*.md` files (**<= 18,000 B** per file; split by topic if a
   reference grows past the budget). Repeated `SKILL.md` loads stay cheap, and
   reading one reference never floods context.
2. **Routing over transcription.** State contracts, invariants, and where to look
   in source. Do not transcribe private helper names, internal struct fields, or
   per-pass implementation trivia into prose; point to the `.spc` file so readers
   inspect current code with `git grep`.
3. **One canonical owner per fact.** State each rule, command, table, or platform
   quirk once in its owning skill and link to it from other skills. Do not repeat
   rules already in `AGENTS.md`, and do not copy large tables that live in source
   (`src/ir/cpu_features.spc`, `src/target/table.spc`).
4. **No walls of text or bloated table cells.** Keep every line and table cell
   short (under 2,000 characters; `validate_skills.py` enforces this). Move
   multi-sentence explanations out of table cells into headed subsections.
5. **Current behavior only.** Do not keep historical PR logs, before/after
   benchmark tables, superseded design histories, single-machine timing numbers,
   calendar dates (`202x-xx`), or "until a release" notes once the feature ships.
   State the current rule or threshold as a fact, or give the command that measures it.
6. **Super-C specific only.** Omit generic CS textbook advice (big-O, stack vs
   heap, keep functions small) and cross-language comparison tables (Go, Odin, C++).
7. **File placement discipline.** Put each fact in the file its title names. Do
   not park unrelated CI, WASI, or emitter notes inside another topic's reference.
8. **Clean structure and artifacts.** Index every `references/*.md` file in its
   `SKILL.md`. Do not double headings (`# Title` immediately followed by
   `## Title`). Do not copy cross-skill boilerplate (such as `"see Header Types"`
   outside `super-c-ffi`). Never commit `.pyc`, `__pycache__`, or `.DS_Store` files.
9. **No plan or phase references.** Skills and references contain no plan or
   phase labels ("plan v2", "the plan's gate", "Phase-3"). Driver phase names
   (`plan`, `borrowck`, `render`) and the optimization skill's numbered steps stay.

## Update policy

Use git tags instead of dates for documentation baselines. Update the verification tag
after a release tag changes the documented behavior. Do not record untagged commits as
verification baselines.

Every change to compiler, language, build, standard-library, or tooling behavior must
end with a stale-skill review (`super-c-skill-maintenance`). The review must name the
affected skill, section, stale claim, and corrected claim. If no skill is stale, say so.

## Validation

Run the skill validator from the repository root:

```sh
python3 skills/scripts/validate_skills.py
```

Use `--report` to map changed source files to skills that require review. Use
`--tag TAG` to validate the declared documentation baseline.

The validator checks local links, source references, documented CLI flags,
environment variables, attributes, pipeline symbols, the declared git tag,
reference indexing, frontmatter/`SKILL.md`/reference size budgets, line length
limits, doubled headings, calendar dates, stray boilerplate, and tracked bytecode
artifacts. It does not replace code review.

## Agent checklist

- Read `AGENTS.md` and the selected skill before changing code.
- Read only the linked references required by the task.
- Treat source as authoritative when a volatile claim differs.
- Preserve the self-hosting fixpoint for compiler changes.
- Review the diff for stale skills before handoff.
- After any skill edit, run `python3 skills/scripts/validate_skills.py` and
  `grep -rnE 'plan v|v2/|the plan|Phase-' skills/`.
