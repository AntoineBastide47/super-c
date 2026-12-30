# 18.2 Environment Variables

No environment variables are required for normal builds or execution.

## Toolchain

| Variable | Effect |
| --- | --- |
| `SC_STD_DIR` | Override the `std/` directory path (`ffi/` resolves beside it). |
| `WASI_SDK_PATH`, `WASI_SYSROOT` | Path to wasi-sdk or a WASI sysroot for `--target=wasm`. |
| `ANDROID_NDK_HOME`, `ANDROID_NDK_ROOT` | Path to the Android NDK for `--target=android`. |

## Build System and Caches

| Variable | Effect |
| --- | --- |
| `SC_CACHE_DIR` | Override the shared build cache directory (default `~/.super-c/cache`: `.prelude/`, `.prove/`, `.obj/`). |
| `SC_NO_CACHE` | Disable prelude image, shared proof, and shared native `.obj/` caches. |
| `SC_NO_EMIT_CACHE` | Disable the `.emit_stamp` fast path and shared `.obj/` cache; re-emit every module. |
| `SC_NO_TU_CACHE` | Disable and remove the per-TU cache (`.tu_cache`) and optimizer cache (`.opt_cache/`). |
| `SC_OPT_CACHE_VERIFY` | `1`: re-run every cached optimizer job and fail on output mismatch. |
| `SC_PROVE_FULL_STD` | `1` (all `std` modules) or comma-separated `std::...` list: write subset-independent proof records to `.prove/`. |
| `SC_STD_PROVE_DIR` | Override read-only bundled `std` proof directory (default `<std_root>/../prove`). |
| `SC_NO_UPDATE_CHECK` | Disable automatic 24-hour background release update checks. |
| `SC_TOOLS_RUN` | Internal re-entry guard set while executing `[tools]` analyzers or build hooks. |
| `SC_TEST_CACHE_DIR` | Persistent cache directory for `super-c test` subprocesses (default `<out-dir>/test/cache`). |
| `SC_UNITY_MAX` | Byte cap for single-unit `--emit-c` `__sc_unity.c` (default 2 MiB; `1` forces packs; `0` disables unity and packs). |
| `SC_JOBSERVER` | Shared parallel slot jobserver (`<slots>,<fd>` on POSIX, `<slots>,<path>` on Windows; `none` starts a private tree). |
| `SC_BUILD_MEM_BUDGET` | Cap estimated in-flight bytes across parallel build jobs (`64M`, `2G`; unset means unlimited). |
| `SC_TIMINGS` | Print a one-line per-phase build timing summary. |
| `SC_BUILD_STATS` | Append one JSON phase-timing and RSS record per build to this path (`-` writes to stderr). |
| `SC_BUILD_MEM` | With `SC_BUILD_STATS`: enable per-phase runtime allocation counters (adds overhead). |
| `SC_BLOCK_COUNTS` | `-fblock-counts` binary: append per-function block counts on exit (`%p` expands to PID). |
| `SC_BLOCK_PROFILE` | `-fblock-counts` binary: append per-block counts on exit for `SC_PROFILE_USE`. |
| `SC_BRANCH_HINTS` | `-fbranch-hint-check` binary: write sorted JSONL `likely()`/`unlikely()` hit/miss counts on exit (default or `-`: stderr). |
| `SC_SAMPLE_PROFILE` | `-fsample-profile` binary: write sampled CPU stacks on exit (`%p` expands to PID). |
| `SC_SAMPLE_HZ` | `-fsample-profile` binary: sampling frequency in Hz (default `999`, range `10..10000`). |
| `SC_SAMPLE_MAX_DEPTH` | `-fsample-profile` binary: maximum stack-walk depth per sample (default `32`, range `1..32`). |
| `SC_PROFILE_USE` | Profile file guiding cold-function and unlikely-block placement in optimizing native builds (disables unit/opt caches). |

## Compiler Development Extra Checks

Each check is a no-op unless set.

| Variable | Effect |
| --- | --- |
| `SC_FACTS_CHECK` | Verify that semantic tables stay frozen after type checking and release at checkpoints. |
| `SC_CORE_IR` | Re-verify every inlined Core IR body and every bounds-check elimination. |
| `SC_LAYOUT` | Validate every pool type against C layout invariants. |
| `SC_BC_VALIDATE` | Run skipped borrow-check stages, compare dense/sparse solvers, and verify elaborated drops. |
| `SC_TYPE_VALIDATE` | Exit 1 if any provisional `TypeId` survives a publication checkpoint. |
| `SC_TYPE_COLLIDE` | Force all type and instance hashes into one bucket to detect hash-order dependence. |
| `SC_TASK_DELAY` | Seed deterministic per-job delays to verify worker-count determinism. |
| `SC_TYPE_TABLE` | Path: dump the final package type table for determinism comparisons. |
| `SC_LIR` | `1` or comma-separated module list: lower to LIR and fail on verifier errors. |
| `SC_LIR_EVAL` | With `SC_LIR` in `super-c test`: compare LIR evaluator results against CTFE (`both` tests unoptimized and optimized LIR). |
| `SC_LIR_TV` | `1`: run Alive2-style LIR pass translation validation (bypasses `.opt_cache`). |
| `SC_PROVE_DUMP` | Path: append kernel-verified `LRAT`, `LRAT_INC`, and `THEORY` proof certificates. |
| `SC_CG_VERIFY` | Run post-pass codegen verification of register plans, MIR allocations, stack layouts, and Wasm CFG shapes. |

## Debug Output and Switches

| Variable | Effect |
| --- | --- |
| `SC_CEMIT_STATS` | Print emission stage timings, CTFE reuse, proof hits, `InstGraph` stats, and re-lowering census. |
| `SC_NATIVE_STATS` | Print trimmed dyn table words, per-module native/replay status, and object/optimizer reuse counts. |
| `SC_TYPE_STATS` | Print type-table interning, publication, and layout cache counters. |
| `SC_SYNTAX_STATS` | Print per-phase syntax node and retained-byte accounting. |
| `SC_BORROW_STATS` | Print borrow-check region timings, skip tallies, and retained scratch memory. |
| `SC_ITEM_STATS` | Print item schedule index statistics and digest. |
| `SC_INLINE_STATS` | Print per-body Core IR inliner decision counters. |
| `SC_INLINE` | `0`: disable the Core IR inliner. |
| `SC_BCE_STATS` | Print per-body bounds-check elimination counters. |
| `SC_BCE` | `0`: disable bounds-check elimination. |
| `SC_BCE_DISABLE` | Disable specific BCE rules by substring (`fold`, `widen`, `sig`, `int`). |
| `SC_SIMD_SCALAR` | `1`: disable `@simd_impl` native vector entries and emit scalar lane loops. |
| `SC_SIMD_TRACE` | `1`: report vector operations lacking a single native `@simd_impl` entry. |
| `SC_VEC_REPORT` | `1`: report loops the LIR vectorizer left scalar and why. |
| `SC_OPT_REPORT` | Path (or `-` for stderr): fallback for `--opt-report[=PATH]` JSONL output. |
| `SC_LAYOUT_REPORT` | Path (or `-` for stderr): fallback for `--layout-report[=PATH]` JSONL output. |
| `SC_LIR_OPT` | `1` or `0`: force the LIR optimizer on or off (default: on when `opt-level > 0`). |
| `SC_LIR_INLINE` | `0`: disable LIR inlining. |
| `SC_LIR_PROMOTE` | `0`: disable LIR slot promotion and copy merging. |
| `SC_LIR_PRINT` | Substring: print optimized LIR bodies matching name to stderr. |
| `SC_LIR_STATS` | With `SC_LIR`: print body counts and `SC_LIR_EVAL` tallies. |
| `SC_LIR_TEXT` | With `SC_LIR`: write rendered LIR text to this path. |
| `SC_LIR_DUMP` | With `SC_LIR`: print Core IR of matching refused or verifier-failing bodies. |
| `SC_LIR_RUN` | With `SC_LIR`: execute a named zero-argument symbol in the LIR evaluator. |
| `SC_LIR_TRACE` | With `SC_LIR`: trace LIR evaluator calls and return words. |
| `SC_LIR_TV_STATS` | `1`: print LIR translation-validation summary counters. |

## Language Server

| Variable | Effect |
| --- | --- |
| `SC_LSP_NO_INCR` | Disable incremental recompilation in `super-c lsp` (full rebuild parity mode). |
| `SC_LSP_BUDGET_MB` | Memory cap (MiB) for retained analysis packages (evicts closed roots first; open files stay pinned). |
| `SC_LSP_STATS` | Print per-round module counts, retained KiB, timings, and reparse counts. |

## Test Harness and Benchmarks

| Variable | Effect |
| --- | --- |
| `SC_TEST_SUPERC` | Path of the compiler binary under test (skips building `build/test-bin/<bin>`). |
| `SC_TEST_ROSETTA` | Non-`0` on macOS arm64: compile target-neutral native tests as x86-64 Mach-O and run under Rosetta 2. |
| `SC_TEST_DIAG` | Capture file path inherited by forked test children for POSIX `SIGURG` timeout stack dumps. |
| `SC_CTARGET_CLANG` | Oracle `clang` binary for C-target differential tests. |
| `SC_CTARGET_REQUIRE` | Non-empty: fail C-target tests when oracle `clang` is missing. |
| `SC_BENCH_OUT` | Path: write JSON v3 benchmark report from `bench/transpile_bench.spc`. |
| `SC_BENCH_LOG` | Path: append one JSON benchmark report object per line from `std::testing::bench`. |
| `SC_BENCH_JOBS` | `transpile_bench`: `max`/`parallel` or `<N>` to run only that worker count. |
| `SC_BENCH_ROUNDS` | `transpile_bench`: override timed rounds per selected mode. |
| `SC_BENCH_NO_WARMUP` | Non-`0`: skip the untimed warm-up round in `transpile_bench`. |
| `SC_BENCH_NO_FRESH` | Non-`0`: skip the separate-process peak-RSS build in `self_compile`. |

## Runtime

Read by every compiled Super-C program, including the compiler itself.

| Variable | Effect |
| --- | --- |
| `SC_LEAK_CHECK` | Non-`0`: report leaked allocations and double frees at exit; prefix `f`/`F` (such as `fatal`) exits 23 on leaks and aborts (134) on double free. |
| `SC_TASK_TRACE` | Non-`0`: trace coroutine scheduler decisions. |
| `SC_TASK_LIMIT` | Cap the `std::parallel::runtime` task-registry slot count. |
| `SC_SCHED_SEED` | Deterministic FIFO scheduler replay seed (when the program sets none). |
| `SC_TASK_SEED` | Deterministic seeded ready-queue permutation seed for schedule exploration. |
| `SC_DEADLOCK_DETECT` | Non-`0`: detect coroutine mutex, channel, and join deadlock cycles and abort with a wait-graph report. |
| `SC_DROP_WAIT_MS` | Hard millisecond cap for masked waits inside `Free::free` destructors (`0` = unbounded). |
| `SC_NUMA_NO_AFFINITY` | Non-`0`: disable `std::numa` thread pinning. |
| `SC_NO_THP` | Linux/Android: `1` disables `MADV_HUGEPAGE` on `>= 2 MiB` large allocations and 4 MiB arenas. |
| `SC_IO_BACKEND` | Override `std::parallel::io` backend: `auto`, `io_uring`, `epoll` (Linux), `iocp`, `wsapoll` (Windows). |
| `SC_IO_NO_URING` | Non-empty: disable Linux `io_uring` in `ffi/sc_io.spc`, `std::parallel::proactor`, and `std::platform::batch_fs`. |
| `SC_BATCH_IO` | `0`: disable batched `io_uring` filesystem I/O in `std::platform::batch_fs`. |
| `SC_LOCK_ORDER` | Under `lockdep = true`: non-`0` reports lock-order inversions; `f`/`F` prefix aborts. |
| `SC_SIMD_LEVEL` | On `x86_64`: select runtime vector copy `k` (1-based in `--simd-dispatch` order; `0` = baseline). |
