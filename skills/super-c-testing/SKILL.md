---
name: super-c-testing
description: "Super-C test framework mechanics: @test/@test_init/@test_free, fixtures, fork isolation, sharding, SC_LEAK_CHECK, and corpus helpers."
allowed-tools: Bash Read
---

# Super-C Testing

Holds test **mechanics** (attributes, fixtures, runner, leak tracker, corpus helpers). For
oracle choice, assertion quality, batching, cache policy, and CPU cost, use `super-c-test-design`.
For concurrency test rules, see `super-c-concurrency`
([diagnostics.md](../super-c-concurrency/references/diagnostics.md)).

## Agent checklist

- Always pass `--quiet` when running tests (failure replay + tally carry all signal).
- Use the narrowest `--filter` and preserve fork isolation; keep `SC_LEAK_CHECK=fatal` for ownership checks.
- Watch the latest `release.yml` CI run directly in the background with `sh ci/wait-run.sh` (do not run `gh run list` first; pass `<run-id>` only for another run; see [running-tests.md](references/running-tests.md)).

## Reference files

Read only the file the task needs:

- [writing-tests.md](references/writing-tests.md): `@test`, fixtures, teardown, `should_panic`, timeouts, global fixtures, method suites, asserts.
- [running-tests.md](references/running-tests.md): suite layout/areas, build flow, fork isolation, output capture, sharding, CI lanes.
- [leak-detection.md](references/leak-detection.md): `SC_LEAK_CHECK`, `sc_lk_free_sized`, CI gate, `missing-free` lint.
- [compiler-corpus.md](references/compiler-corpus.md): harness helpers, LIR check, native tests, case batching, differential oracles, wasm/vector lanes, generator.
- [vector-math-tools.md](references/vector-math-tools.md): `tools/simd_math` generator, exhaustive check, and bench.
