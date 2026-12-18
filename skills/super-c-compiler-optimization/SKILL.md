---
name: super-c-compiler-optimization
description: "Optimizing the Super-C compiler: profiling, hotspot and allocation reduction, compaction, complexity, assembly, and A/B benchmarking."
allowed-tools: Bash Read
---

# Super-C Compiler Optimization

Optimizes the **compiler itself**. Every change must preserve the byte-identical native fixpoint
and determinism across `--jobs`.

## Agent checklist

- Profile the release or bench binary first; optimize the serial pipeline before adding parallelism.
- Check `lir::opt` before keeping a micro-optimization; discard changes with ~0 samples or already folded.
- Judge with 3x interleaved A/B on `build/bench-bin` using **Mcyc/Kalloc** (never wall-clock ms), discarding the first post-rebuild run.
- Verify the two-generation fixpoint (`super-c-self-hosting`) after structural changes.

## Hard Contracts

1. **Fixpoint:** gen-1 and gen-2 native binaries must be byte-identical ([fixpoint-verification.md](../super-c-self-hosting/references/fixpoint-verification.md)).
2. **Benchmarks:** use `super-c bench --filter=self_compile` (native release) or `--filter=self_transpile` (`--emit-c`), `python3 scripts/bench_ab.py` for automated stash/unstash A/B tables, and single-build peak memory for RAM ([measurement.md](references/measurement.md)).

## Reference files

Read only the file the task needs:

- [phases.md](references/phases.md): phases 0 to 6 (`samply`, allocation elimination, struct compaction, complexity, assembly, compiler levers).
- [measurement.md](references/measurement.md): A/B protocol, whole-build phases, build memory, CI work counts, SIMD baselines, probe budgets, bench gates.
- [compiler-patterns.md](references/compiler-patterns.md): proven Super-C patterns, duplicate-work forms, rejected levers.
