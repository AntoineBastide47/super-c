---
name: super-c-test-design
description: "Designing correct, cheap Super-C tests: oracle ladder, assertion quality, ExitBatch, cache policy, profiles, and CPU/energy measurement."
allowed-tools: Bash Read
---

# Super-C Test Design

This skill holds test **design** rules; `super-c-testing` holds runner and harness mechanics.

## Agent checklist

- Pick the cheapest oracle rung below that observes the behavior; go up only when lower rungs cannot see it.
- Batch exit-code and trap cases in `h::ExitBatch`, never one `expect_exit`/`expect_trap` per case.
- Leave caches on (`cli::superc_in`); set `SC_NO_CACHE=1` only when testing prelude images.
- For each assertion, name one wrong implementation it rejects ([oracles.md](references/oracles.md)).
- Measure new or changed test files before handoff and report CPU time ([caches-and-measuring.md](references/caches-and-measuring.md)).

## The Oracle Ladder (Cheapest First)

| Rung | Helpers | Observes |
|---|---|---|
| 1. Parse | `h::parse_ast`, `h::parse_has_error` | Syntax, AST shape |
| 2. Check in process | `h::compile`, `h::expect_ok`, `h::expect_err_msg`, `h::compile_std` | Resolve/type/borrow diagnostics (forks from prelude snapshot) |
| 3. Emit in process | `h::compile_c`, `h::expect_c`, `h::expect_c_absent` | Emitted C text |
| 4. Build and run | `h::ExitBatch`, `h::expect_exit`, `h::compile_and_run` | Run-time behavior |
| 5. CLI scenario | `cli::proj_new`, `cli::superc_in`, `p.compile` | Manifests, caches, staleness, subcommands |
| 6. Differential / gen | `h::diff_build`, `h::same_output`, `h::const_runtime_parity`, `tests/gen/` | Lowering equivalence on large programs |

## Reference files

Read only the file the task needs:

- [oracles.md](references/oracles.md): correctness rules and "oracles that can fail" checklist (needles, rejection messages, inputs, round trips, `should_panic`, concurrency waits).
- [rungs-and-batching.md](references/rungs-and-batching.md): rules for rungs 2, 4, 5, and 6 (`ExitBatch`, `expect_runs`, `native_build` vs `cc_build`, `c_lib`).
- [caches-and-measuring.md](references/caches-and-measuring.md): cache policy, profiles, harness/platform rules (Windows, env guards, stderr probes), and CPU/energy measurement commands.
