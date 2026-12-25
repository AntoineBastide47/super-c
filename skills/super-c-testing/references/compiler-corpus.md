# The Compiler's Own Test Corpus

Tests live under `tests/` (`tests/harness.spc`, `tests/cli_harness.spc`).

## Harness Helpers (`tests/harness.spc`)

| Helper | Purpose |
|---|---|
| `compile(src, stop)` / `compile_ast` | Compile in-process to `stop` (`STAGE_TYPECHECK` includes borrowck; borrowck failures report `STAGE_BORROWCK`) |
| `parse_ast` / `parse_ast_for_fmt` | Parse only (with trivia for `fmt`) |
| `compile_c` / `compile_c_user` / `compile_c_arch` | Emit C for snippet + headers (or snippet TU only; `arch`: `0` x86_64, `1` aarch64) |
| `c_fn(code, def)` | Extract C function body starting with `def` (pass full signature + ` {\n`) |
| `compile_and_run` / `compile_and_run_env` | Build, link, run, return exit code |
| `expect_trap(label, src, msg)` | Require failing exit + `msg` in output |
| `ExitBatch` (`new`/`add`/`add_trap`/`run`) | Batch exit/trap cases into one compiled binary (falls back per-case on failure) |
| `expect_runs` | Build debug once, run args and assert exit 0 or trap `msg` |
| `expect_same_output` / `same_output` / `same_runs` | Compare exit code, stdout, and `super-c:`/`panic:` stderr across two option sets |
| `expect_build_err` / `cli::Batch` | Batch negative compile cases (`case_k` modules) and verify primary-location diagnostics |
| `cli::diag_has(text, needle)` | Match diagnostic `needle` outside numbered source lines |
| `cli::aborted(exit)` | Detect abort exit (134 POSIX; 3 / 0xC0000409 Windows; signals = `128 + s`) |
| `expect_asm` / `asm_text` / `asm_match` | Compile `--emit-c` unit with `cli::cc_name() -S` and match mnemonics (`a\|b`, `=exact`, `%reg`); requires `cli::has_cc()` |

- Keep inspected functions emitted with `@noinline`, `@used`, or fn-value use.
- On macOS/Linux, `compile*` forks from the global `@test_init(global)` prelude snapshot in
  `tests/harness.spc` (so no other test file may declare `@test_init(global)`). On Windows
  (no `fork`), `compile*` lazily caches serialized checked prelude images (`driver::prelude_image`)
  in the global env and shared `.prelude` cache directory and reloads them per call.
- **No-C-compiler guard:** default CI lanes run with no C compiler (`*-nocc`). Any test invoking
  C tools (`cc_build`, `c_lib`, `expect_asm`, C drivers) must guard with `if !cli::has_cc() { return; }`
  and invoke `cli::cc_name()`, never literal `cc`.

## Specialized Suites

- **Bindgen / C targets:** `tests/codegen/ctarget_test.spc` checks `src/bindgen/ctarget_data.spc`
  against pinned clang (`$SC_CTARGET_CLANG`/`$CC`/`clang`, strict under `SC_CTARGET_REQUIRE=1`;
  regenerate via `scripts/gen_ctarget.py`). `tests/tooling/cpp_test.spc` checks `src/bindgen/cpp.spc`
  against `cc -E` / `cc -E -dM`.
- **LIR and cross-target lowering checks:** `check.sh` and the CI gate workflow
  (`.github/workflows/_release-gate.yml`) run under `SC_LIR=1` (verifies every lowered body).
  `check.sh` also runs `ci/cross_gate.sh` under `SC_CG_VERIFY=1`: release lowering over
  `ci/cross_lowering_corpus.spc` (`linux/x86_64` baseline/`x86-64-v3`/`x86-64-v4`,
  `windows/x86_64` baseline/`x86-64-v3`, `linux/aarch64`, `wasm/wasm32` `+relaxed-simd`),
  compiler release lowering for `windows/x86_64` and `wasm/wasm32`, precompiled `super-c.wasm`
  `cli_fmt_test` execution under `wasmtime`, local `wasmtime` SIMD conformance, Rosetta 2 `x86_64`
  Mach-O execution, and the `SC_TEST_CC` `compare` C-emission lane when available.
  `tests/codegen/lir_test.spc` tests LIR parser/verifier/evaluator; `lir_eval_test.spc` checks
  unoptimized and optimized LIR against CTFE in one build via `SC_LIR_EVAL=both` (debug via
  `SC_LIR_RUN=<sym> SC_LIR_TRACE=1`).
- **Native backend & linker:** `tests/codegen/native_test.spc` (`run_native`, `run_wasm` with
  `WASI_SDK_PATH`, `SC_TEST_ROSETTA=1` for SysV x86-64 Mach-O execution under Rosetta 2 on macOS
  arm64, `SC_NATIVE_KEEP=1`), `lir_opt_test.spc`, `lir_loops_test.spc`,
  `asm_test.spc` (compares encodings with clang only), `link_test.spc`, `debug_info_test.spc`,
  `tests/cli/codegen_flags_test.spc`. Pass `--emit-c` in CLI tests that inspect generated C.

## Differential Oracles (`tests/harness.spc`)

- `diff_build` / `diff_run`: builds a scratch project with build flags (`--profile=release`,
  `--profile=checked`, `--target=wasm`, `--emit-c`) or `NAME=VALUE` env vars (`SC_BCE=0`).
- `const_runtime_parity(decls, exprs, tys, opts)`: compares `const PARITY_C<k>` against
  `fn parity_r<k>` in one binary (`prog -1`). Wrap inputs in `opq::<T>(v)` so runtime does not
  fold; trapping constants must match runtime trap classes (`arithmetic overflow`, `division by
  zero`, `shift out of range`, `index out of bounds`, vector `lane <i>`).

## Wasm and SIMD Conformance Lanes

- **`SC_SIMD_LANE=wasm`** (`h::simd_lane()`): runs differential builds for wasm32 with
  `+simd128` under `wasmtime run -W relaxed-simd-deterministic=y` vs scalar (`WASI_SDK_PATH`
  required).
- **`SC_TEST_TARGET=wasm`** (`h::target_lane()`): runs the whole suite targeting native wasm32
  under `wasmtime run -S inherit-env` (with `-C compiler=winch` on x86-64, falling back to
  Cranelift for `@tail_call` modules; skip thread/host-ISA tests; keep exit status < 126; watch
  11-byte inline `String` cap on `exit`).
- **Wasm compiler lane:** `SC_TEST_SUPERC=ci/wasm-superc.sh` runs transpile commands in wasmtime
  (using a precompiled `.cwasm` beside `super-c.wasm` with `--allow-precompiled` when up to date;
  `WASMTIME_BACKTRACE_DETAILS=1` for traps; skip shell/guest-chdir tests via `cli::on_wasm()`).
  Wasm libc parity lives in `tests/codegen/wasm_libc_test.spc`.
- **Host SIMD entry checks:** `tests/simd/simd_entry_test.spc` (`tests/gen/simd_entry.spc`)
  checks every reachable `@simd_impl` entry against `SC_SIMD_SCALAR=1` (`SC_SIMD_FEATURES`,
  `SC_SIMD_WIDTH=512`, `SC_SDE` for AVX-512 emulation).

## Program Generator (`tests/gen/`)

`driver.spc` runs seeded `Model` implementations with delta reduction (`run_seed`):
- `scalar.spc`: builtin int/float/shift/cast ops (`const_runtime_parity` + `debug` vs `release`).
- `loops.spc`: affine/strided loops (`same_output` with BCE on vs `SC_BCE=0`).
- `vector.spc`: all `Simd` ops (const vs runtime vs scalar loop vs `checked`/`release`).
- `math.spc`: `std::simd::math` (`precise`/`balanced`/`fast`) near special points.

`tests/gen/gen_test.spc` runs seeds 1..3 + a planted-defect test. Run 200 seeds with
`super-c command gen`, or replay with
`SC_GEN_SEED=<seed> SC_GEN_RUNS=<n> [SC_GEN_MODEL=scalar|loops|vector|math] ./super-c test --quiet --filter=gen_random_run`.
