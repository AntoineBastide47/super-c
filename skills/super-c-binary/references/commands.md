# Subcommands

## Compile and Build System

```sh
super-c build app.spc -o app       # compile + link single file (default output: a.out)
super-c build --emit-c app.spc     # emit build/ C tree only, link nothing
super-c build                      # manifest build (debug profile, incremental)
super-c build app -o out-app       # build project in directory app; -o stays caller-relative
super-c build --bin=tool -o t      # build [bin.tool] target
super-c release                    # --profile=release (alias)
super-c run                        # build + run manifest binary
super-c clean                      # run stale-cache/out-dir sweeps now
super-c clean --full               # remove out-dir and emitted trees below root
```

- **Finding `std/` and copied/older compilers:** `super-c` searches beside itself and in its two
  parent directories, else `$SC_STD_DIR` (`ffi/` resolves beside `std/`). Std always compiles
  from source (no `libstd.a`). To build a tree with a copied or older binary:
  `cd <tree> && SC_STD_DIR=$PWD/std <compiler> build --bootstrap-tags -o <out>` (invoke by its
  own path, not `./super-c`).
- **macOS overwrite & debugging:** `rm` before `cp` over a Mach-O (or `codesign -f -s -`) to
  avoid SIGKILL. Crash trace: `lldb -b -o run -k "bt 30" -k quit -- <cmd>`.
- **Emit stamp:** skips transpile when inputs match (`exe_id` UUID/build-id/hash, std dir,
  profile/flags, module texts/mtimes, searched dir `.spc` listings; WASI requires absolute
  `--argv0`). Deleted before transpile and renamed atomically from `.emit_stamp.new` on success.
  Native objects reuse unchanged modules via `__sc_native` (large modules split ~60k LIR insns).

## External Transpiler (`--transpiler=CMD`)

Manifest `build`/`release` only: runs `CMD` (whitespace-split, no shell) for transpilation, then
links with the host engine:

```sh
super-c build --target=wasm --profile=release -o gen2.wasm \
    --transpiler="wasmtime run --dir=/ --argv0 /abs/gen1.wasm -- /abs/gen1.wasm"
```

Appends `<root> --emit-sub=<sub> --manifest-dir=<abs> --out-dir=<dir> --profile=<p> --target=<t> --arch=<a> [...] [--emit-id=<id>]`
and reads `.emit_rewritten` for changed files. Used by the wasm self-host fixpoint.

## Testing, Benchmarking, and Gates

```sh
super-c test --quiet [--no-run|--no-build] [--filter=S] [--test-filter-file=F] [--test-shard=K/N] [--test-durations=F] [--test-record-durations[=F]]
super-c test --quiet [--test-jobs=N] [--test-timeout=S] [--test-no-fork] [-o <bin>] [app.spc] # -o requires single-file app.spc
super-c bench [--no-run] [--filter=S] [--against=FILE] [-o <bin>] [app.spc] # standalone app.spc or bench/; SC_BENCH_LOG=<file> JSONL or SC_BENCH_OUT=<file> JSON v3; --against compares a saved baseline; SC_BENCH_JOBS/ROUNDS/NO_WARMUP/NO_FRESH (environment.md)
super-c command gate                      # runs ci/gate.sh (settings in ci/contract.sh)
```

Always pass `--quiet` for tests (drop only with `--test-no-fork`). Always `--filter` compiler
benchmarks (`self_transpile`/`self_compile`) so concurrency probes do not enter compiler loops;
prebuild `bench/simd_baseline` via `sh bench/simd_baseline/kernels.sh`. Details:
`super-c-testing` and `super-c-compiler-optimization`
([measurement.md](../../super-c-compiler-optimization/references/measurement.md)).

## Formatting (`fmt`) and Linting (`lint`)

```sh
super-c fmt [--check] [-s] [--jobs=N] [path|-]       # Wadler width 120; @fmt.skip exempts; -s (--simplify) strips unneeded turbofish/let annotations
super-c lint [--fix] [--const] [--proofs] [--docs] [-Werror|--deny-warnings] [--jobs=N] [--target=T --arch=A --target-cpu=C]
```

- `fmt` preserves trailing `;` (value vs statement blocks) and `return a, b;` vs `return (a, b);`.
  `fmt -s` requires an error-free program and cannot combine with `--check`.
- `lint` checks unused imports/members/labels/`pub` (only in non-`[lib]` projects with `src/` or
  standalone scripts), unnecessary `mut`/`unsafe`/casts, unreachable code, constant conditions
  (skips build constants and `do { } while false`), dead stores, discarded pure results,
  `missing-free` (error), bare variant/slice-arg simplifications, redundant `@target_feature`
  `unsafe`, concurrency hazards (unbounded blocking waits in `Free::free`, loop arms matching
  close/cancel outcomes without exiting or mutating the loop condition; `src/driver/lint_conc.spc`),
  and stylistic rules (5,000-line file cap, `UPPER_SNAKE_CASE` constants, lowercase `snake_case`
  functions/parameters/variables/modules, and `PascalCase` structs/enums/unions/interfaces,
  skipping `extern "C"`, `@export`/`@import`, and `_`-prefixed names; `src/driver/lint_style.spc`).
  Nested subdirectories with `build.toml` lint as nested projects. Reuses the cached prelude
  image (`<base>/.prelude/`) when no linted input lies under `std/` or `ffi/`.
- `--const` suggests `const fn` (skips `@no_const` and `@platform`/`@arch`/`@when`-gated items).
- `--proofs` flags costly `assert`s with proved lemma rewrites (`--fix` trims unneeded proof steps).
- `--docs` enforces Tier-1 module headers, `///` on `pub` items only, and intra-doc link resolution (`src/driver/lint_doc.spc`).

## Language Server (`super-c lsp`)

Stdio JSON-RPC server (`src/lsp/server.spc`, VS Code extension in `editors/vscode/`, Zed extension
in `editors/zed/`). When piped (or passed `--stdio`), runs the stdio server; when run on an
interactive TTY (or via `super-c lsp install|uninstall [--editor=LIST] [--all] [--ask] [--dry-run]`),
runs the editor installer (`src/lsp/install.spc`, `src/lsp/install_tui.spc`, embedded assets in
`src/lsp/install_assets.spc` generated by `node tools/gen_lsp_assets.mjs`): auto-detects an active
host editor terminal (VS Code, Cursor, Windsurf, Zed, Neovim, Emacs, Kate) or opens an interactive
checklist TUI over detected installed editors (also Helix).
`super-c lsp --capabilities` prints the advertised capability JSON and exits; `super-c lsp --version`
prints the server version and exits; `super-c lsp --step` (Wasm builds) initializes a persistent
in-memory session driven by exported `sc_lsp_alloc`, `sc_lsp_free`, and `sc_lsp_step` functions for
the browser playground.
- Capabilities: diagnostics, hover (all reserved keywords plus `inline for`/`parallel for`/
  `pub(module)`/`pub(package)`, `@attribute`, `Reflect::` docs including `annotated`/`annotated_fns`,
  struct/field layout with alignment shown on types/fields and omitted on locals/params, inferred
  type on `let` declarations, and elision of default `Global` allocator arguments), goto
  def/type/impl, references, highlight, rename, formatting, quick fixes, completion (disk-scanned
  `std`/`ffi`/project `::` import paths hiding internal `__std::*`, `@attribute` schema args,
  `@Attr` custom attributes, generative `extend` methods, `Reflect::`, and header probes),
  signature help (including `<` type args), document/workspace symbols, folding, selection ranges,
  inlay hints (omitting default `Global` allocators and suppressing redundant explicit-constructor
  `let` hints), semantic tokens.
- Keeps bodies only for open docs, CTFE demands, and pending borrowck (closed bodies re-parse on
  demand). Coalesces waiting `didChange` messages, runs full analysis + always-panics + deferred
  asserts + lints with nearest `build.toml` settings, then incremental `borrowck_round` (with
  `@tail_recurse`, `@tail_call`, and cross-module recursion checks), yielding to incoming
  edits/requests.
- Standalone `.lir` files (`src/lsp/lir.spc`, VS Code `super-c-lir` language and TextMate grammar
  in `editors/vscode/`): live parse and verify diagnostics (`lir-parse` / `lir-verify`, push and
  pull), full/range/delta semantic tokens, and `**/*.lir` file watching.
- Benchmark with `super-c bench --filter=lsp_` (`lsp_session`, `lsp_reuse`; `SC_LSP_STATS`).

## Auditing, API Diff, Hotspot Profiling, Tool Server, Scaffolding, Custom Commands, Bindgen, Vendor, and Update

```sh
super-c audit [--std] [--json] [--jobs=N] # TCB inventory (unsafe, extern, @trusted, @unsafe, asm, volatile) per package
super-c api dump [path] [-o out.json] [--jobs=N] # contract-aware public API snapshot (types, fields, @attribute schemas, sealed, contracts)
super-c api diff old.json new.json [--json] [--fail-on-breaking] [--jobs=N] # semver diff (BREAKING/MINOR/PATCH; exit 1 on breaking)
super-c hotspot [<file>] [-o out] [--profile=P] [-O0..-O3] [--jobs=N] [--sample[=HZ]|--block-counts|--static] [--profile-file=P] [--sort=self|incl|calls] [--top=N] [--std] [--cold] [--suggest] [--verbose] [--json] [-- <args>...] # post-opt release Big-O complexity, native statistical CPU sampling (or exact -fblock-counts), and rewrite suggestions
super-c lir <file.lir> [-o out] [-O0..-O3|-Os|-Oz] [--target=T --arch=A --target-cpu=C --target-feature=F] [--verify-only] [--check-axioms] [--emit-lir] [--whole-program] [--pic] [--jobs=N]
super-c doc [<path>...] [-o DIR] [--name=TITLE] [--include=PATH] [--wasm=PATH] [--open] [--std] [--private] [--markdown] [--llms-txt|--no-llms-txt] [--check] [--test] [--inventory|--excuses|--strip] [--write] [--keep-triple] [--keep-header] [--jobs=N]
super-c inspect [<file>] [--lir] [--opt-lir] [--asm] [--std] [--fn=NAME] [--json] [-o <path>] [-O0..-O3] [--profile=P] [--target=T --arch=A --target-cpu=C --target-feature=F] [-f<flag>...] # in-memory unoptimized LIR, optimized LIR, and disassembled x86_64/aarch64/wasm32 machine code with source-line maps
super-c tool-server --stdio|--socket=PATH [--grant=CAPS] [--root=DIR] [--max-frame=N] [--max-workspaces=N]
super-c new <dir> | super-c init
super-c command <name>                    # runs [command.<name>] from build.toml (built-ins reserved)
super-c bindgen header.h -o out.spc       # flags: --link=, --header=, -I, --from=, --cflag=, --sysroot=, --jobs=
super-c vendor <source>                   # copies into vendor/<name> (--dir=, --ref=, --force); strips .git, writes .vendor
super-c update [--check]                  # download latest host release and replace binary (+ std and ffi in installs)
```

- `api dump` / `api diff` (`src/driver/api_diff.spc`) also track `@attribute` schemas: removing `@attribute`, narrowing `targets`, or changing `repeatable` from `true` to `false` is breaking (`MAJOR`); widening `targets` or changing `repeatable` from `false` to `true` is `MINOR`.
- `hotspot` (`src/driver/hotspot.spc`, `src/driver/emit/entry.spc` `analyze_package_hotspot`) defaults to `--profile=release` (`-O3`; override with `--profile=P` or `-O0..-O3`), runs Core IR CFG/dominator/natural-loop analysis, Tarjan SCC recursion (`O(K^n)`, `O(n!)`, `O(n^n)`, divide-and-conquer, scalar branching, tree/linear/tail/mutual) and purity classification, plus prover + BCE + in-memory `lir::opt` when `opt >= 1` to cross-check and drop rewrite suggestions already eliminated by the optimizer (inlined `O(1)` helpers, LICM-hoisted div/rem, prover/BCE-discharged bounds checks, unrolled loops). Live mode builds an isolated unstripped binary under `build/hotspot` and defaults to native in-process statistical CPU sampling (`-fsample-profile`, `std/rt/sampler.spc`, 999 Hz, `--sample[=HZ]`, zero external tools, Mach-O/ELF/PE symbolization + external/libc hotspot reporting); pass `--block-counts` for exact Core IR block counters (`-fblock-counts`, useful for short runs < 30 ms and exact loop trip counts). Ranks by self CPU samples/ops (live) or self complexity (static); live mode hides 0-sample/cold rewrite suggestions by default (`--cold` includes them), `--std` includes `std`/`ffi` functions, alerts, and rewrite suggestions, `--verbose` prints raw symbolic polynomials and full call edges, and `--suggest` prints suggestions only.
- `lir` (`src/main.spc`, `src/api/lir.spc`) parses and verifies LIR text (`lir [v1] ptr ...`), optionally lowers supplied axioms to runtime `O_PANIC` traps (`--check-axioms`), optimizes, and emits LIR text (`--emit-lir`) or a native object (`-o`).
- `doc` (`src/doc/driver.spc`, `src/doc/html.spc`, `src/doc/playground/`) builds HTML API docs, guides/book pages, and the browser Wasm playground (`--wasm=PATH`, caching pre-staged bundles in `<cache_base>/.play_doc/`). Code fences support `no_run`, `compile_fail`, `ignore`, and tool modifiers (`hotspot`, `inspect`, `test`, `bench` emitted in `data-tools`); `@test` and `@bench` snippets auto-enable inline **Test**/**Bench** buttons in Book pages and dynamic **Test**/**Bench** buttons in `play.html` (`play-worker.js` caches compiled Wasm under `/tmp/cache/.play_test/` and `/tmp/cache/.play_bench/`).
- `inspect` (`src/driver/inspect.spc`, `src/driver/emit/entry.spc` `inspect_package`, `src/target/native.spc` `build_native_obj`/`build_wasm_obj`) compiles once in memory without linking or sysroot, defaults to `--asm` (or `--lir --opt-lir --asm` under `--json`), filters to user functions by default (`--std` includes `std` and `ffi`; `--fn=NAME` selects one function), hides synthetic CRT `main`/`__sc_*` shims while displaying `__sc_user_main` as `main`, appends transitively referenced data sections (`.asciz`/`.ascii`/`.quad`/`.long`/`.short`/`.byte`/`.zero` in `--asm`, `data @...` in `--lir`/`--opt-lir`), reuses `<cache_base>/.inspect/<os>-<isa>` under an exclusive `.lock`, and powers the playground's single **Inspect** tab (which pre-stages `.inspect/<os>-<isa>/*` for every desktop release target in `target::table::TARGETS` inside `cache-bundle.json`).
- `tool-server` (`src/api/server.spc`, `src/api/protocol.spc`) serves the framed JSON version-1 compiler API (workspaces, edits, commit, diagnostics, syntax, navigation, rename, IR views, cancel, plus `"lir"` capability methods `lir.verify`, `lir.check_axioms`, `lir.optimize`, and `lir.object`) over `--stdio` or an owner-only `0600` Unix socket (`--socket=PATH`), bounded by `--grant=CAPS`, `--root=DIR`, `--max-frame=N`, and `--max-workspaces=N` (1..1024).

- `update` resolves the host archive from `TARGETS.release_asset` (`src/target/table.spc`), stages beside the running binary, and replaces via `fs::rename` (preserving `std/` and `ffi/` in source checkouts).
- `update --check` queries `HEAD /releases/latest` and refreshes `<cache_base>/update-check` (24h TTL). Interactive release binaries (`src/build_system/version.spc`, stamped by `.github/workflows/_release-package.yml`) read that cache on exit and spawn a detached background refresh when expired; local builds, source checkouts, CI, non-TTY stderr, WASI, and `SC_NO_UPDATE_CHECK` stay silent.
