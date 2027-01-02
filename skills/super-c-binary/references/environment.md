# Environment Variables

## Build and Caches

| Variable | Effect |
|---|---|
| `SC_TIMINGS` | Print a one-line per-phase timing summary |
| `SC_BUILD_STATS` | Append one JSON phase-timing and RSS record per build (`-` = stderr; `src/driver/stats.spc`) |
| `SC_BUILD_MEM` | With `SC_BUILD_STATS`: enable runtime allocation counters per phase (slower; not for timing runs) |
| `SC_STD_DIR` | Override `std/` path (`ffi/` resolves beside it; `exe_std_dir` in `src/main.spc`) |
| `SC_CACHE_DIR` | Override build cache base (`.prelude/` images, `.prove/` proofs, `.obj/` shared native objects) |
| `SC_NO_CACHE` | Disable prelude image, shared proof, shared `.obj/`, and workspace image (`.ws_image`) caches |
| `SC_PROVE_FULL_STD` | `1` (all `std`/`ffi` modules) or comma-separated `std::...` list: write subset-independent full-module proof records to `.prove/` |
| `SC_STD_PROVE_DIR` | Override read-only bundled `std`/`ffi` proof directory (default `<std_root>/prove`) |
| `SC_STD_PRELUDE_DIR` | Override read-only bundled prelude image directory (default `<std_root>/prelude`) |
| `SC_NO_UPDATE_CHECK` | Disable automatic 24h release update checks (`src/build_system/update.spc`) |
| `SC_TOOLS_RUN` | Internal guard set by `src/build_system/build.spc` while executing `[tools]` hooks/analyzers |
| `SC_TEST_CACHE_DIR` | Persistent cache base for `super-c test` subprocesses (default `<out-dir>/test/cache`) |
| `SC_NO_EMIT_CACHE` | Disable the `.emit_stamp` fast path, shared `.obj/` cache, and `.ws_image` fast path |
| `SC_NO_TU_CACHE` | Disable and remove per-TU cache (`.tu_cache`), optimizer cache (`.opt_cache/`), and workspace image (`.ws_image`) |
| `SC_OPT_CACHE_VERIFY` | `1`: re-run every cached optimizer job and fail on mismatch (`ci/gate.sh`) |
| `SC_UNITY_MAX` | C byte cap for single-unit `--emit-c` `__sc_unity.c` (default 2 MiB; `1` forces packs; `0` disables unity/packs) |
| `SC_JOBSERVER` | Shared slot jobserver (`<slots>,<fd>` POSIX, `<slots>,<path>` Windows; `none` starts a private tree) |
| `SC_BUILD_MEM_BUDGET` | Cap estimated in-flight bytes across parallel jobs (`64M`, `2G`; invalid value is fatal) |
| `SC_IR_SPILL` | `0`: disable POSIX temp-file spilling of packed `KeptBody` records (`src/ir/pack.spc`) |
| `SC_BLOCK_COUNTS` | `-fblock-counts` binary: append per-function block counts on exit (`%p` = pid) |
| `SC_BLOCK_PROFILE` | `-fblock-counts` binary: append per-block counts on exit for `SC_PROFILE_USE` |
| `SC_BRANCH_HINTS` | `-fbranch-hint-check` binary: write sorted JSONL `likely()`/`unlikely()` hit/miss counts on exit (`-` or unset = stderr) |
| `SC_SAMPLE_PROFILE` | `-fsample-profile` binary: write sampled CPU stacks (`SC_SAMPLE_PROFILE 1`) on exit (`%p` = pid) |
| `SC_SAMPLE_HZ` | `-fsample-profile` binary: sampling frequency in Hz (default `999`, range `10..10000`) |
| `SC_SAMPLE_MAX_DEPTH` | `-fsample-profile` binary: max stack-walk depth per sample (default `32`, range `1..32`) |
| `SC_PROFILE_USE` | Optimizing native build: profile file guiding cold-function/unlikely-block placement (disables unit/opt caches) |
| `SC_NATIVE_STATS` | Print trimmed dyn table words, per-module native/replay status, and object/optimizer reuse counts |
| `SC_WS_TRACE` | Print `.ws_image` incremental fast-path hit, bail gate, and save diagnostics (`src/driver/emit/ws_fast.spc`) |
| `SC_TYPE_STATS` | Print type-table interning, publication, and layout cache counters (`type-identity.md`) |
| `SC_SYNTAX_STATS` | Print per-phase syntax node and retained-byte accounting (`syntax-ownership.md`) |

## Verification and Probes (No-Op Unless Set)

| Variable | Effect |
|---|---|
| `SC_FACTS_CHECK` | Verify semantic tables stay frozen after typecheck and release at their checkpoints |
| `SC_CORE_IR` | Re-verify inlined Core IR bodies and re-prove bounds-check eliminations |
| `SC_LAYOUT` | Validate pool types against C layout invariants |
| `SC_BORROW_STATS` | Print borrow-check region timings, skip tallies, and retained scratch (`src/borrowck/flow_ir/`) |
| `SC_BC_VALIDATE` | Run skipped borrow stages, compare dense/sparse solvers, and verify elaborated drops (`ownership-analysis.md`) |
| `SC_TYPE_VALIDATE` | Exit 1 if any provisional `TypeId` survives a publication checkpoint |
| `SC_TYPE_COLLIDE` | Force all type/instance hashes into one bucket to detect hash-order dependence |
| `SC_TASK_DELAY` | Seed deterministic per-job sleeps to test parallel worker-count determinism |
| `SC_TYPE_TABLE` | Path: dump final package type table (`ci/gate.sh` compares 1-worker vs all-cores) |
| `SC_CEMIT_STATS` | Print emission stage timings, CTFE reuse, proof record hits, `InstGraph` collect, and re-lowering census (`src/emit/probe.spc`) |
| `SC_INLINE_STATS` | Per-body Core IR inliner decision counters |
| `SC_BCE_STATS` | Per-body bounds-check elimination counters |
| `SC_BCE` | `0`: disable bounds-check elimination (differential oracle) |
| `SC_BCE_DISABLE` | Disable specific BCE rules by substring (`fold`, `widen`, `sig`, `int`) |
| `SC_SIMD_LEVEL` | Test switch: override runtime x86_64 SIMD dispatch level `k` |
| `SC_SIMD_SCALAR` | `1`: disable `@simd_impl` entries and keep scalar lane loops |
| `SC_SIMD_TRACE` | Report vector operations lacking a single native `@simd_impl` entry |
| `SC_VEC_REPORT` | `1`: report loops the LIR vectorizer left scalar and why |
| `SC_OPT_REPORT` | Path (or `-` for stderr): fallback for `--opt-report[=PATH]` JSONL optimization report |
| `SC_LAYOUT_REPORT` | Path (or `-` for stderr): fallback for `--layout-report[=PATH]` JSONL struct layout report |
| `SC_LIR` | `1` or comma-separated module list: lower to LIR and fail on verifier errors (`check.sh` sets `1`) |
| `SC_LIR_OPT` | `1`/`0`: force LIR optimizer on/off (default: on when `opt-level > 0`) |
| `SC_LIR_INLINE` | `0`: disable LIR inlining |
| `SC_LIR_PROMOTE` | `0`: disable LIR slot promotion and copy merging |
| `SC_LIR_PRINT` | Substring: print optimized LIR bodies matching name to stderr |
| `SC_LIR_EVAL` | With `SC_LIR` in `super-c test`: compare LIR evaluator against CTFE (`both`: unoptimized and optimized LIR in one build; `tests/codegen/lir_eval_test.spc`) |
| `SC_LIR_STATS` | With `SC_LIR`: print body counts and `SC_LIR_EVAL` comparison tallies |
| `SC_LIR_TEXT` | With `SC_LIR`: write rendered LIR text to path |
| `SC_LIR_DUMP` | With `SC_LIR`: print Core IR of matching refused or verifier-failing bodies |
| `SC_LIR_RUN` | With `SC_LIR`: execute named zero-arg symbol in LIR evaluator |
| `SC_LIR_TRACE` | With `SC_LIR`: trace LIR evaluator calls and return words |
| `SC_LIR_TV` | `1`: run Alive2-style LIR pass translation validation (`src/lir/tv.spc`, `src/lir/run.spc`); bypasses `.opt_cache` |
| `SC_LIR_TV_STATS` | `1`: print LIR translation-validation summary counters at `Run::finish` |
| `SC_PROVE_DUMP` | Path: append kernel-verified `LRAT`, `LRAT_INC`, and `THEORY` certificates (`src/prove/kernel.spc`) |
| `SC_CG_VERIFY` | Run post-pass codegen verification of arm64 and x86-64 MIR allocations, stack-slot layouts, and wasm CFG shapes (`src/codegen/verify.spc`, `greedy_ra::verify`, `Shape::verify_shape`) |
| `SC_ITEM_STATS` | Print item schedule index stats and digest (`src/graph/items.spc`) |

## LSP

| Variable | Effect |
|---|---|
| `SC_LSP_NO_INCR` | Disable incremental recompilation (full rebuild parity mode) |
| `SC_LSP_BUDGET_MB` | Cap retained packages (evicts closed roots first; open docs stay pinned) |
| `SC_LSP_STATS` | Print per-round modules, released/held counts, KiB retained, ms, and reparse counts |

## Runtime and Test Lanes

| Variable | Effect |
|---|---|
| `SC_LEAK_CHECK` | Non-`0`: report leaks/double-frees at exit; `f`/`F` prefix (e.g. `fatal`) exits 23 |
| `SC_TASK_TRACE` | Non-`0`: trace coroutine scheduler decisions |
| `SC_TASK_LIMIT` | Cap `std::parallel::runtime` task-registry slot count below `REG_SEG_SIZE * REG_MAX_SEGS` |
| `SC_SCHED_SEED` | Deterministic FIFO replay seed (when program sets none) |
| `SC_TASK_SEED` | Deterministic seeded ready-queue permutation seed for schedule exploration |
| `SC_DEADLOCK_DETECT` | Non-`0`: detect coroutine mutex/channel/join deadlock cycles and abort with wait-graph report |
| `SC_DROP_WAIT_MS` | Hard millisecond wait cap for masked waits inside `Free::free` destructors (`0` = unbounded) |
| `SC_NUMA_NO_AFFINITY` | Non-`0`: disable `std::numa` thread pinning (`pin_thread_to_node`, `pin_thread_to_cpu`, `pin_thread_to_cpus`) |
| `SC_NO_THP` | Linux/Android: `1` disables `MADV_HUGEPAGE` on `>= 2 MiB` large allocations and 4 MiB arenas (`std/rt/base.spc`) |
| `SC_IO_BACKEND` | Override `std::parallel::io` backend: `auto`, `io_uring`, `epoll` (Linux), `iocp`, `wsapoll` (Windows) |
| `SC_IO_NO_URING` | Non-empty: disable Linux `io_uring` in `ffi/sc_io.spc`, `std::parallel::proactor`, and `std::platform::batch_fs` |
| `SC_BATCH_IO` | `0`: disable batched `io_uring` filesystem I/O in `std::platform::batch_fs` (compiler multi-file reads/writes) |
| `SC_LOCK_ORDER` | Under `lockdep = true` profile: non-`0` reports lock-order inversions; `f`/`F` aborts |
| `SC_TEST_SUPERC` | Path of compiler under test (skips building `build/test-bin/<bin>`) |
| `SC_TEST_ROSETTA` | Non-`0` on macOS arm64: compile target-neutral `native_test` cases via SysV x86-64 into Mach-O x86-64 and run under Rosetta 2 |
| `SC_TEST_DIAG` | Capture file path inherited by forked test child trees for POSIX `SIGURG` timeout dumps (`std/rt/base.spc`, `std/rt/test.spc`) |
| `SC_CTARGET_CLANG` | Oracle clang binary for `tests/codegen/ctarget_test.spc` |
| `SC_CTARGET_REQUIRE` | Non-empty: fail `ctarget_test.spc` if oracle clang is missing |
| `SC_BENCH_OUT` | Path: write JSON v3 report from `bench/transpile_bench.spc` |
| `SC_BENCH_LOG` | Path: append one JSON report object per line from `std::testing::bench` |
| `SC_BENCH_JOBS` | `transpile_bench`: `max`/`parallel` or `<N>` to run only that job count |
| `SC_BENCH_ROUNDS` | `transpile_bench`: override timed rounds per selected mode |
| `SC_BENCH_NO_WARMUP` | Non-`0`: skip the untimed warm-up round in `transpile_bench` |
| `SC_BENCH_NO_FRESH` | Non-`0`: skip the separate-process peak-RSS build in `self_compile` |
