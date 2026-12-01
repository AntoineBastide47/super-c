---
name: super-c-compiler-optimization
description: "Guides performance optimization of the Super-C compiler itself: profiling protocol, hotspot analysis, struct compaction, allocation elimination, complexity reduction, assembly analysis, and the byte-identical fixpoint contract. Use when optimizing compiler passes, reducing build times, or investigating performance regressions."
allowed-tools: Bash Read
---

# Super-C Compiler Optimization

## Agent checklist

- Profile the release or bench binary before selecting a target.
- Check the build's optimizer (`lir::opt`) before keeping a micro-optimization.
- Measure interleaved A/B runs on cycles and allocations (`Mcyc`/`Kalloc`), never wall-clock ms.
- Verify the byte-identical two-generation native fixpoint after structural changes.

This skill covers optimizing the **compiler itself**. Every change must preserve the
byte-identical native fixpoint and deterministic output across worker counts.

## Hard Contracts

1. **Byte-identical fixpoint.** Every change must preserve the gen-1 vs gen-2 native binary
   comparison. See `super-c-self-hosting`
   ([fixpoint-verification.md](../super-c-self-hosting/references/fixpoint-verification.md)).
2. **Optimizer gate.** `release` and `bench` profiles build natively with `lir::opt`
   (`super-c-compiler-internals` [lir.md](../super-c-compiler-internals/references/lir.md),
   `super-c-binary` [build-toml.md](../super-c-binary/references/build-toml.md)). Do not keep
   a micro-optimization that `lir::opt` already performs or that shows ~0 samples under the
   target profile.
3. **Benchmark protocol.** Measure with `super-c bench --filter=self_compile` (25 cold native
   release builds at `--jobs=1` and all cores) or `--filter=self_transpile` (100 serial
   `--emit-c` rounds). Run `build/bench-bin` directly, discard the first post-rebuild run, run
   3x interleaved A/B on a quiet machine, judge on **Mcyc/Kalloc**, and judge build memory on
   the lane's single-build peak memory line ([measurement.md](references/measurement.md)).

## Rationalizations to Reject

- **"This function looks slow."** Profile it first.
- **"The benchmark is too small."** Check `bench/` corpus size before dismissing a flat result.
- **"The optimizer will fix it."** Profile the release/bench build and verify.
- **"I'll add parallelism to make it faster."** Optimize the serial pipeline first.
- **"Allocations don't matter."** In hot loops, allocation cache churn is often dominant.

## Reference files

Read only the file the task needs:

- [phases.md](references/phases.md): phases 0 to 6 (profiling with `samply`, allocation elimination, struct compaction, complexity, assembly inspection, compiler-specific levers).
- [measurement.md](references/measurement.md): A/B protocol, whole-build phases, build memory, CI work counts, SIMD baselines, probe budgets, and bench gate policy.
- [compiler-patterns.md](references/compiler-patterns.md): proven Super-C compiler patterns, duplicate-work forms, and measured rejected levers.
