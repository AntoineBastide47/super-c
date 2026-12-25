# Measurement Protocol

## Before Starting

```sh
super-c clean --full
super-c build
```

## The A/B Protocol

1. Build **before** and **after** binaries from clean trees with identical gates and switches
   (never compare a binary with runtime counters compiled in against one without).
2. Discard the first post-rebuild run (cold outlier).
3. Run 3x interleaved (`before, after, before, after, before, after`) on a quiet machine,
   recording `Mcyc` and `Kalloc` (median and p95).
4. Treat a move as real only when the median shifts beyond its 3-run spread (~5%).
5. For clean C-compile timings, set `SC_NO_CACHE=1 SC_NO_EMIT_CACHE=1 SC_NO_TU_CACHE=1`.
6. `bench/transpile_bench.spc` warms up on all cores, then defaults to `1` serial (`jobs=1`) and
   `3` all-core rounds for `self_compile` (`3` serial rounds for `self_transpile`). Override with
   `SC_BENCH_JOBS=max|<N>`, `SC_BENCH_ROUNDS=<N>`, `SC_BENCH_NO_WARMUP=1`, and `SC_BENCH_NO_FRESH=1`;
   write the v3 per-phase JSON record via `SC_BENCH_OUT=<path>` (generic `@bench` JSONL via
   `SC_BENCH_LOG=<path>`; pass `--against=<baseline>` to `super-c bench` to print inline deltas
   against a saved JSON/JSONL file; canonical list:
   [environment.md](../../super-c-binary/references/environment.md)).
7. For one-command before/after comparisons of uncommitted edits (stashes to `HEAD`, runs
   `super-c bench --filter=self_compile` with `SC_BENCH_OUT`, restores the stash via `try/finally`,
   re-runs, and prints + saves a full corpus/summary/per-phase Markdown table), use
   `python3 scripts/bench_ab.py` (add `--fast` for `--jobs=max --rounds=2 --no-fresh`,
   `--repo <worktree>` for worktrees, `--reuse-before <file>` to skip re-running baseline,
   `--compare-only <before> <after>` to reformat saved outputs, `--diff-asm` /
   `--diff-asm-only <before-bin> <after-bin>` with `--diff-asm-symbols=<pat>` to diff disassembled
   functions, or `--exec-ab <cmd_a> <cmd_b>` with `--aa-runs <N>=11`, `--quiet-probe`, and
   `--check-digest` for `N >= 11` interleaved A/A + alternating A/B statistical gating against
   3-field `<work_units> <error_count> <digest_u64>` invariance; verify the harness with
   `--self-test`).
8. Check byte identity locally between steps using the protocol in `super-c-self-hosting`
   ([fixpoint-verification.md](../../super-c-self-hosting/references/fixpoint-verification.md)).

On macOS, cycle counts come from `proc_pid_rusage` (`std/testing/bench_sys.spc`) and include
kernel time across threads. On Linux, `sc_bs_instructions()` in `std/testing/bench_sys.spc` reads
retired hardware instructions via `perf_event_open` (`PERF_COUNT_HW_INSTRUCTIONS`), returning `-1`
when hardware counters are unavailable or restricted.

### What to report

- `Mcyc` delta (median and p95) and `Kalloc` delta (plus `SC_CEMIT_STATS=1 SC_BUILD_STATS=-
  SC_BUILD_MEM=1` region allocations for emitter work).
- Single-build peak memory delta (see Build memory).
- Fixpoint status (gen-1 vs gen-2 `cmp`) and test status.

## Whole-Build Phases and Allocation Attribution

`SC_BUILD_STATS=- super-c build` prints one JSON record with per-phase ms (`setup`, `stamp`,
`load`, `resolve`, `typecheck`, `borrowck`, `checks`, `prepare`, `plan`, `render`, `publish`,
`sync`, `compile`, `link`), overlapped `cc`, and peak RSS at five boundaries. Add
`SC_BUILD_MEM=1` for allocation calls, requested/live bytes, and survivors per phase (slower;
do not use for timing runs).

Bench `Kalloc` and `MiB` count every `malloc`/`calloc`/`realloc` call at its new size via
`std/testing/bench_sys.spc` (all compiler allocations route through `sc_lk_*` in
`std/rt/base.spc`); the interposer holds new slab allocations onto the C allocator (`sc_lk_cache_hold`)
so every request still counts. Compare `--jobs=1` against `--jobs=N` per stack to isolate parallel
duplication.

## Build Memory

Judge build memory on the lane's `"peak memory of one build in a process of its own"` line,
never on the multi-round bench process's final peak RSS (the allocator retains freed blocks
across rounds without leaking). On Linux arm64, glibc's default `glibc.malloc.hugetlb=1`
inflates resident memory; set `GLIBC_TUNABLES=glibc.malloc.hugetlb=0` for an x86-64 comparison.

## Build Work Count (CI)

Because hosted CI VMs lack hardware PMU counters, the Release workflow's `counts` jobs
(`.github/actions/build-counts`) build the compiler natively at `release` with
`-fno-prove -fblock-counts` (`std/rt/counts.spc`, `$SC_BLOCK_COUNTS`) and run a cold serial
`build --profile=debug --jobs=1 --bootstrap-tags` of the compiler sources.
- Counts Core IR block executions (immune to CPU/LIR-opt jitter; requires `--jobs=1` because
  counters are non-atomic; compare each platform only with itself).
- Growth >= 0.1% emits a warning annotation; >= 1% or failure emits an error annotation and
  gates release publishing on `release-approval`.

## SIMD Baselines

`bench/simd_baseline/` holds 11 scalar reference kernels (`kernels.spc`) and C intrinsic
implementations (`sse2.c`, `avx2.c`, `avx512.c`, `neon.c`, `simd128.c`).
- Prebuild kernels before running the `simd_baseline` bench: `sh bench/simd_baseline/kernels.sh`
  (pass `--target=wasm` for SIMD128).
- `sh bench/simd_baseline/record.sh` updates `baseline.tsv` for the host machine;
  `.github/workflows/simd.yml` runs on dispatch across CI platforms.

## Native Kernel Suite and Verification Observatory

- `bench/native_suite/` holds 13 standalone Super-C compute kernels (`run.py --verify-only` builds
  each with `super-c release` and enforces exact 3-field reference digests; omit `--verify-only`
  with `--rounds >= 11 --quiet-probe` for timing).
- `python3 scripts/observatory.py` collects separate machine-checked denominators from
  `super-c audit --json --std`, `src/`/`std/`/`src/prove/`, `SC_LIR_TV=1`, and
  `src/target/table.spc` (`--format=md|json`, `--check`, `--self-test`).

## Probe Budgets

Check with `SC_BORROW_STATS=1 SC_CEMIT_STATS=1 SC_BUILD_STATS=- super-c build --jobs=1
--out-dir=<fresh>` (add `--emit-c` to isolate frontend + C emission; always use a fresh
`out-dir` or the emit stamp skips phases):

- **Borrow check:** analysis time <= 16 us/body (scaled by `bodies`), analysis allocations
  <= 20k, retained scratch <= `BC_SCRATCH_BUDGET`, borrow `drops` <= 12 ms and <= 2k allocs,
  emission `drops` <= 36 ms and <= 600 allocs serial, `SC_BC_VALIDATE=1` clean.
- **Instance discovery & specialization:** `graph` <= 34 ms and <= 50k allocs on self-build,
  3 rounds, no budget stop; `relower-refl` + `relower-zst` <= 1 ms; type-stats probe steps
  within 2x of intern hits. Judge generic-heavy changes against the `super-c test` target too
  (second stats record in a test run).

## Bench Gate Policy

Keep changes that reduce asymptotic complexity, memory usage, or allocation count without
breaking the fixpoint or regressing another metric more than they improve the target. Revert
changes that win nowhere.
