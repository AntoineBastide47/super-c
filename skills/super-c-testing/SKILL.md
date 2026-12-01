---
name: super-c-testing
description: "Covers writing and running tests in Super-C: the @test/@test_init/@test_free lifecycle, fixtures, method suites, should_panic, fork isolation, sharding, assert builtins, SC_LEAK_CHECK as a CI gate, and the self-host test corpus. Use when writing tests, debugging test failures, or setting up CI for a Super-C project."
allowed-tools: Bash Read
---

# Super-C Testing

This skill holds test framework mechanics (attributes, fixtures, runner, leak tracker, corpus
helpers). For oracle choice, assertion quality, batching, cache policy, and CPU/energy cost,
use `super-c-test-design`. For concurrency test rules (`parallel_harness.spc`, state waits,
gates), see `super-c-concurrency` ([diagnostics.md](../super-c-concurrency/references/diagnostics.md)).

## Agent checklist

- Read the test lifecycle rules before changing fixtures or test attributes.
- Always pass `--quiet` when running tests: only failures (with replayed output) and the tally matter.
- Use the narrowest relevant `--filter` and preserve fork isolation.
- Watch CI runs with `sh ci/wait-run.sh <run-id>` in the background (`AGENTS.md`, Monitoring CI).
- Keep `SC_LEAK_CHECK=fatal` enabled when validating ownership behavior.

`super-c test` imports every `.spc` file under `tests/` (subdirectories included); a file's
path is its module path (`tests/simd/simd_x86_test.spc` -> `tests::simd::simd_x86_test::*`).
Areas: `frontend/`, `borrowck/`, `ir/`, `codegen/`, `simd/`, `math/`, `stdlib/`,
`concurrency/`, `platform/`, `cli/`, `lsp/`, `tooling/`, and `gen/`. Shared helpers live at
`tests/harness.spc` and `tests/cli_harness.spc`; area helpers live inside their folder
(`tests/concurrency/parallel_harness.spc`, `tests/platform/platform_harness.spc`). Keep area
prefixes (`simd_`, `math_`, `cli_`, `lsp_`, `platform_`) so `--filter` selects the area.

## Reference files

Read only the file the task needs:

- [writing-tests.md](references/writing-tests.md): `@test`, fixtures, teardown, expected panics, timeouts, global fixtures, method suites, assert builtins.
- [running-tests.md](references/running-tests.md): how the suite builds, fork isolation, output capture, sharding, CI lanes.
- [leak-detection.md](references/leak-detection.md): `SC_LEAK_CHECK`, CI integration, `missing-free` lint.
- [compiler-corpus.md](references/compiler-corpus.md): harness helpers, LIR check, native backend tests, case batching, differential oracles, wasm/vector lanes, program generator.
- [vector-math-tools.md](references/vector-math-tools.md): `tools/simd_math` generator, exhaustive check, and bench.
