# Running Tests

Always run with `--quiet`: failure replay and the tally carry all signal. Drop `--quiet` only
when you need a passing test's output (pair with `--test-no-fork`, the only mode that prints it).

```sh
super-c test --quiet                   # standard: failures and tally only
super-c test --no-run                  # build test-profile compiler and runner only
super-c test --no-build --quiet        # run the previously built runner without rebuilding
super-c test --quiet --filter=parse    # substring match on test name (build-time + run-time)
super-c test --quiet --test-filter-file=F # exact test names or module:: prefixes (one per line)
super-c test --quiet --test-shard=1/4  # 1-based CI sharding, balanced by tests/durations.tsv
super-c test --quiet --test-record-durations
super-c test --test-shard=1/2 --test-durations=tests/durations/<lane>.tsv --test-record-durations=s1.tsv
super-c test --quiet --test-jobs=8     # bound fork pool (default: one per CPU)
super-c test --quiet --test-timeout=120 # per-test timeout in seconds (default 90; 0 = off)
super-c test --test-no-fork            # in-process (for debuggers; shows passing output)
```

## How the Suite Is Built

`super-c test` imports every `.spc` file under `tests/` (path = module path, e.g.,
`tests/simd/simd_x86_test.spc` -> `tests::simd::simd_x86_test::*`). Areas: `frontend/`,
`borrowck/`, `ir/`, `codegen/`, `simd/`, `math/`, `stdlib/`, `concurrency/`, `platform/`, `cli/`,
`lsp/`, `tooling/`, `gen/`. Shared helpers live in `tests/harness.spc` and `tests/cli_harness.spc`;
area helpers live inside their folder (`tests/concurrency/parallel_harness.spc`,
`tests/platform/platform_harness.spc`). Keep area prefixes (`simd_`, `math_`, `cli_`, `lsp_`,
`platform_`) so `--filter` selects the area.

1. `super-c test` builds the compiler under test with the `test` profile (`opt-level = 1`, or
   `--profile=P`) into `<out-dir>/test-bin` (skipped when `SC_TEST_SUPERC` is set), exporting
   `$SUPERC` (and `SC_STD_DIR` when the project holds `std/core.spc`).
2. It builds the test runner (`std/rt/test.spc` + generated `__test_main.o`) into
   `build/test/__tests`. `--filter=S` filters at build time via a parse-only scan so only
   matching files compile (a filter matching zero tests is an error). `--no-run` stops after
   building both binaries; `--no-build` skips steps 1–2 and runs the existing `build/test/__tests`
   (pairing with `SC_TEST_SUPERC` when the compiler sits elsewhere).
3. Run directly, `build/test/__tests` accepts `--filter=S`, `--filter-file=F`, `--shard=K/N`,
   `--jobs=N`, `--timeout=S`, `--weights=F`, `--record=F`, `--quiet`, `--no-fork` (not `--test-*`).
4. A runner without an inherited `SC_JOBSERVER` starts one of `--jobs` slots so tests and
   sub-compiles share one budget. For shared test cache rules (`SC_TEST_CACHE_DIR`,
   `SC_CACHE_DIR`), see `super-c-test-design` (`Caches`).

## Fork Isolation

Each test runs in a **forked child process** leading its own process group (`SIGKILL`ed on
exit so stray child processes die with it). Ctrl-C / `SIGTERM` / `SIGHUP` kills all active
test groups and exits `128 + sig`. On Linux, the runner sets `PR_SET_CHILD_SUBREAPER` and
reaps orphans (`end_orphans` in `std/rt/test.spc`). `--test-no-fork` runs in-process and skips
`should_panic` tests.

Windows has no `fork`: the parent runs global `@test_init`/`@test_free` once, and each child
rebuilds a private env (see `super-c-self-hosting`
[bootstrap.md](../../super-c-self-hosting/references/bootstrap.md) for mingw CRT quirks).
Diagnose Windows-only failures via dispatch on `.github/workflows/debug.yml`.

## Output Capture and Failure Report

Child stdout/stderr go to a runner-owned capture file. Passing output is discarded; failures
replay under `---- name ----` with exit status/signal and non-zero `last errno: N (msg)` on
aborts. `--quiet` drops per-test `ok`/`skipped` lines while keeping failures and the tally.

## Sharding and CI Lanes

- `--test-shard=K/N` splits filter-matched tests greedily (longest first) using
  `tests/durations.tsv` (or `--test-durations=F`; single-file `super-c test app.spc` uses
  round-robin). `--test-record-durations[=F]` merges run times into the file.
- In CI (`.github/workflows/release.yml`, `debug.yml`), each platform builds its stage-2 compiler
  in `*-compile` (Linux arm64 cross-builds on x86-64 against `libc6-dev-arm64-cross`, Windows
  cross-builds on Linux against `mingw-w64-x86-64-dev`, and wasm reuses `compiler-linux`) and
  builds `build/test/__tests` once in `*-test-build` so every downstream test job runs `--no-build`
  with `SC_TEST_CACHE_DIR=$SC_CACHE_DIR` preserving the restored `.prove`, `.obj`, and `.prelude`
  caches. Shards upload only newly generated cache files (`cache-delta`) merged into one cache per
  `(target, kind)` by `caches-linux` / `caches-windows` (unsharded `macos-test` saves and prunes
  directly). Shards balance via
  the repository's `test-durations` artifact (`.github/actions/test-durations*`). Secondary Linux
  lanes (`compare`, `wasm-target`, `wasm-test`) pass `--test-filter-file` generated by
  `ci/lane_tests.py`. Gates run in parallel via partitioned `ci/gate.sh` modes (`--fixpoint`,
  `--opt-cache`, `--strict-c`).

## Monitoring CI

- For the latest `release.yml` run, start `sh ci/wait-run.sh` directly in the background without
  running `gh run list` or `git log` first. Pass `[run-id]` only for a specific or
  non-`release.yml` run. It returns when the run ends with conclusion, failed jobs, and failure
  reports.
- To find the ID of another workflow or a just-dispatched run, query
  `gh run list --workflow=<file> --branch=<branch> --limit=1 --json databaseId,createdAt` and
  confirm `createdAt` is after the dispatch.
- Read CI logs only through `ci/wait-run.sh` output or `gh run view <id> --log-failed` filtered
  with `grep`; never print a whole job log.
