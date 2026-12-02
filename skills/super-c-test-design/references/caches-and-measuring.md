# Caches, Profiles, Harness Rules, and Measuring

## Caches

- The suite shares one cache base (`SC_CACHE_DIR`, set by `super-c test` to `SC_TEST_CACHE_DIR`,
  else `<out-dir>/test/cache`, deleted on exit). Give fixture projects a fixed name so they share
  the root (`app` compiles only its own units; script builds share `.scripts`).
- Small programs emit one C unit (`__sc_unity.c`). Set `SC_UNITY_MAX=0` (`cli::set_env`) to test
  individual `--emit-c` units, or `SC_UNITY_MAX=1` to test packs.
- Disable a cache (`SC_NO_CACHE=1`, `SC_NO_EMIT_CACHE`, `SC_NO_TU_CACHE`) only when asserting on
  that cache, and name the reason. Leaving caches on also tests cache keys.
- Tests checking cache behavior set their own `SC_CACHE_DIR` under their scratch directory.
- The checked std prelude is cached at `<root>/prelude/`: builds type-check only the program and
  lower/borrow-check only reached std bodies (`Package::bc_lazy`). Tests that edit std or use a
  custom std tree set their own `SC_CACHE_DIR` (see `tests/cli/prelude_image_test.spc`).

## Profiles

- Native builds link no sanitizer; use `SC_LEAK_CHECK=fatal` and validation switches
  (`SC_BC_VALIDATE`, `SC_TYPE_VALIDATE`).
- Pass `--profile=release` only when behavior depends on optimization (LIR opt + inliner slow
  test builds).
- Pass `--jobs=1` in tests that spawn one worker per CPU (the suite already runs one test per
  core).
- To compare serial vs parallel compilation, pad sources to >= 256 KiB (`cli::par_sized`,
  `Package::analysis_jobs`), pass `--jobs=N` and `cli::NO_JOBSERVER`, and assert the printed
  worker count.

## Harness and Platform Rules

- **Fixture values, not effects:** `@test_init` returns a value; cleanup goes in `@test_free`.
- **Restore env mutations:** use `cli::set_env(name, value)` (RAII guard, required for
  `--test-no-fork`). Unset with `std::platform::env::unset`, not `""` (`getenv != NULL` on POSIX).
- **No shell syntax on Windows:** `cli::run_with` and `[command]` invoke `CreateProcessW` without
  `/bin/sh -c`. Pass env via `run_with` and chdir via `std::platform::process::set_current_dir`
  (`cli::superc_env_in`) after resolving `cli::superc_path()`. Guard shell-only tests with
  `if cli::on_wasm() || cli::on_windows() { return; }`.
- **No parallel `system()`:** macOS `system()` serializes across threads; use `popen` or spawn.
- **Probe markers go to stderr:** `SC_LEAK_CHECK=fatal` exits via `_Exit(23)`, dropping buffered
  stdout.
- **Allocation-count and failure-injection tests:** average allocation counts over 64 runs to
  smooth tracker warmup; edit `sc_rt_fail_arm(FAIL_ALLOC, n)` calls by unique context.
- **Pin Super-C rules, not libc quirks:** assert Super-C's own float/zero-sign rules
  (`fmin`/`fmax` on `(+0, -0)`), and drive the real compiler driver via subprocess tests for
  prune/macro-paste behavior.

## Measuring

Measure CPU time (`user + sys`) of one test file `<mod>`:

```sh
./super-c test --quiet --filter=<mod>
SUPERC=$PWD/build/test-bin/super-c SC_STD_DIR=$PWD/std SC_CACHE_DIR=$PWD/build/test/cache \
  /usr/bin/time -p build/test/__tests --quiet --filter="tests::<mod>::"
rm -rf build/test/cache
```

Measure whole-suite energy on macOS (run twice, report the second run):

```sh
SC_LEAK_CHECK=fatal python3 scripts/measure_energy_macos.py ./super-c test --quiet
```

A unit-level test file costing more than a few CPU seconds needs a lower rung, batching, or a
smaller program.
