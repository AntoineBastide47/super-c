# CLI, Build System, Targets, and Emitted C

## Installation and Quick Start

Super-C ships as a single native binary together with `std/` and `ffi/`. It needs no C compiler or
system linker.

### macOS (Apple Silicon) and Linux (x86-64)

```sh
curl -fsSL https://raw.githubusercontent.com/AntoineBastide47/super-c/main/install.sh | sh
```

The installer places the release in `~/.super-c` and adds `~/.super-c/bin` to `PATH` (zsh and bash).

### Windows (x86-64)

Download `super-c-windows-x86_64.zip` from
[GitHub Releases](https://github.com/AntoineBastide47/super-c/releases), extract it, and add the
`super-c-windows-x86_64` directory to `PATH`.

### WebAssembly (WASI Preview 1)

Each release includes `super-c-wasm32-wasip1.tar.gz`. Pass the current directory, the unpacked
release directory `D`, and the module's absolute path as `--argv0` so it locates `std/` beside it:

```sh
wasmtime run --dir=. --dir="$D" --argv0 "$D/super-c.wasm" "$D/super-c.wasm" lint app.spc
```

Because WASI cannot spawn subprocesses, the WASI build supports `--emit-c`, `fmt`, and `lint`;
process-spawning commands (`build`, `run`, `test`, `bench`) require the native binary.

### C Headers, Sysroots, and `std/` Discovery

Super-C reads target C headers to check `extern "C"` blocks and links against the target's C
library:

- **Linux:** system C library (`libc6-dev` on Debian/Ubuntu)
- **macOS / iOS:** Xcode or Command Line Tools SDK
- **Windows:** mingw-w64 tree in `PATH`
- **Android:** Android NDK (`ANDROID_NDK_HOME` or `ANDROID_NDK_ROOT`)
- **WebAssembly:** wasi-sdk (`WASI_SDK_PATH`) or a WASI sysroot (`WASI_SYSROOT`)

Pass `--sysroot=DIR` to override sysroot discovery. The compiler finds `std/` and `ffi/` beside its
own binary or up to two parent directories above it; set `SC_STD_DIR` when moving the binary.

### First Project

```sh
super-c new hello                 # creates build.toml, src/main.spc, .gitignore, and runs git init
cd hello
super-c run                       # build and execute

super-c build path/to/app.spc -o app    # compile and link a single file (default output: a.out)
super-c build --emit-c path/to/app.spc  # emit C11 into build/debug/raw/ without linking
```

## `build.toml` Manifest Reference

Project commands search upward for the nearest `build.toml` (or run `super-c build DIR` to target
another directory). At minimum, a binary project declares `bin` and `root`. Outputs land under
`build/<profile>/<bin>`.

```toml
bin = "app"                         # main binary name
root = "src/main.spc"               # main entry file
out-dir = "build"                   # output directory (default: "build")
test-dir = "tests"                  # test discovery directory (default: "tests")
bench-dir = "bench"                 # benchmark discovery directory (default: "bench")
default-profile = "debug"           # default profile for `super-c build`
jobs = 8                            # default parallel worker / jobserver slot count
ldflags = ["-L/opt/lib"]            # linker flags
ldlibs = ["-lz"]                    # libraries linked into binaries
target-features = []                # CPU features (e.g. ["+avx2", "-fma"])
target-cpu = "x86-64-v2"            # "native" or x86_64 psABI level (ignored on other ISAs)
simd-width = 256                    # AVX-512 vector width preference: 256 | 512
simd-dispatch = "x86-64-v3"         # x86_64 runtime dispatch levels or "off"
const-eval-steps = 2000000          # CTFE step limit (CLI overrides)
const-eval-memory = 100663296       # CTFE memory limit in bytes (CLI overrides)
prove-steps = 8000000               # per-function prover step cap outside std (default 4000000)
lint-exclude = ["vendor"]           # project-relative paths skipped by `super-c lint`
no-trusted-code = ["vendor_pkg"]    # forbid unsafe/extern/@trusted/@unsafe/asm ("*" = all vendor)
forbid-capabilities = ["*=all"]     # forbid OS/FFI capabilities per package
std_internals = false               # opt into unstable std pub(package) items

[lib]                               # optional library target (default root: src/lib.spc)
name = "mylib"
root = "src/lib.spc"
type = ["static", "shared"]         # default: ["static"]
exports = "all"                     # "all" | "c" (restrict exports to C-exported symbols)

[bin.tool]                          # extra binary target (`super-c build --bin=tool`)
root = "tools/tool.spc"

[command.check]                     # custom command (`super-c command check`)
needs-build = false                 # build main target first when true
env = { SC_NO_CACHE = "1" }         # process environment (no shell)
run = ["./super-c test --quiet"]

[tools]                             # compiled-in analyzer and build hook plugins
compiler = "./super-c"
analyzers = ["tools/check.spc"]
hooks = ["tools/hook.spc"]

[step.gen]                          # cached build step (inputs/outputs tracked unless cache = false)
argv = ["python3", "scripts/gen.py"]
inputs = ["spec.txt"]
outputs = ["gen.spc"]
env = ["GEN_MODE"]                  # host env variable names tracked for caching
cache = true

[profile.fast]                      # custom profile or override of debug/release/bench/test
opt-level = 2                       # 0 | 1 | 2 | 3 | "s" | "z"
debug = true                        # DWARF line tables
strip = false                       # strip symtab and debug sections
overflow-checks = true              # default: true at all opt-levels (false wraps)
lockdep = false                     # enable runtime lock-order verification (SC_LOCK_ORDER)
relaxed-acquire = false             # upgrade Relaxed atomic loads/CAS failures to Acquire
vectorize = true                    # per-flag override matching -f<flag>
fp-contract = "off"                 # "fast" | "off"
ldflags = ["-lz"]
link-args = ["-z,stack-size=16777216"]
target-features = ["+simd128"]      # replaces top-level target-features for this profile

[shards]                            # optional C module shard counts
"driver::emit" = 3

[instance-shards]                   # optional generic-instance shard counts
"__std::vector" = 2
```

### Built-In Profiles

| Profile | Settings | Purpose |
| --- | --- | --- |
| `debug` | `opt-level = 0`, `debug = true`, overflow traps | Default manifest build |
| `release` | `opt-level = 3`, `strip = true`, overflow traps | Production binaries |
| `bench` | `opt-level = 3`, `debug = true`, overflow traps | Benchmarking and profiling |
| `test` | `opt-level = 1`, overflow traps | `super-c test` runner and test binaries |

### Optimization Levels and `-f` Flags

`-O0`..`-O3`, `-Os`, and `-Oz` override `opt-level`. `-f<flag>` and `-fno-<flag>` override profile
defaults (last wins):

| Flag | Default On | Effect |
| --- | --- | --- |
| `omit-frame-pointer` | `1, 2, 3, s, z` | SP-relative frames (arm64: leaf functions only) |
| `inline` / `inline-functions` | `1..z` / `2, 3, s` | LIR inlining (`-fno-inline` disables) |
| `unroll-loops` / `unswitch-loops` | `2, 3` / `3` | Known-trip loop unrolling / invariant branch unswitching |
| `version-loops-for-bounds` | `2, 3` | Hoist slice bounds checks out of hot loops |
| `vectorize` | `2, 3, s` | 16-byte loop vectorization and SLP (arm64 and x86-64) |
| `strict-aliasing` | `2, 3, s, z` | Typed scalar aliasing rule |
| `fast-math` | off | Enables `associative-math`, `reciprocal-math`, `finite-math-only`, `-fno-signed-zeros`, `-ffp-contract=fast` |
| `stack-protector` (`-strong`, `-all`) | off | Stack canaries on returning slots |
| `function-sections`, `data-sections` | `1..z` | Per-item sections and linker dead-stripping |
| `fold-functions` | `1..z` | Safe identical code folding (`--icf=safe`) |
| `plt` | `0..z` | `-fno-plt` loads external ELF calls through GOT |
| `prove` | `0..z` | Static contract and pattern-type prover (`-fno-prove` checks pattern types at run time) |
| `contract-checks` | off | Emit runtime assertions for program-module contracts |
| `block-counts` | off | Native per-block execution counters (`SC_BLOCK_COUNTS` / `SC_BLOCK_PROFILE`) |
| `branch-hint-check` | off | Native `likely()`/`unlikely()` hit/miss JSONL verifier (`SC_BRANCH_HINTS`) |
| `sample-profile` | off | Native in-process CPU sampler (`SC_SAMPLE_PROFILE`) |
| `relaxed-acquire` | off | Upgrade `MemoryOrder::Relaxed` loads and CAS failure orders to `Acquire` |

### Concurrency, Locking, and Build Caches

- `--jobs=N` controls worker threads across parsing, type checking, borrow checking, codegen, and
  linking; nested `super-c` invocations share slots via `SC_JOBSERVER`. `--jobs=1` runs serially
  with byte-identical output.
- Each profile directory holds a `.lock` file during a build; concurrent builds of the same profile
  wait up to 30 minutes rather than corrupting shared outputs.
- Shared build caches live under `$SC_CACHE_DIR` (default `~/.super-c/cache`):
  - `.prelude/`: checked standard library prelude images
  - `.prove/`: cached module proof records
  - `.obj/`: shared native object cache (1 GiB LRU cap)
- `super-c clean` sweeps idle build outputs and expired cache entries; `super-c clean --full`
  removes `out-dir` and emitted trees below the project root.

## Targets, Architectures, and CPU Features

```sh
super-c build --target=wasm                        # windows | macos | linux | ios | android | wasm
super-c build --target=linux --arch=aarch64        # x86_64 | aarch64 | wasm32
super-c build --target-feature=+i8mm,-sve          # enable or disable ISA features
super-c release --target-cpu=x86-64-v3             # native, or x86-64, x86-64-v2[+], -v3[+], -v4[+]
```

- **Architectures and features:**
  - `x86_64`: baseline `sse2`; levels `x86-64`, `x86-64-v2`, `x86-64-v3`, `x86-64-v4`; extensions
    `avx`, `avx2`, `fma`, `bmi1`/`bmi2`, `avx512*`, `aes`, `sha`, `sha512`, `avx10.1`/`10.2`.
  - `aarch64`: baseline `neon` (wider on macOS/iOS); `fp16`, `dotprod`, `rdm`, `i8mm`, `bf16`,
    `aes`, `sha2`/`sha3`/`sha512`, `crc`, `lse`, `rcpc`, `cssc`, `sve`/`sve2`, `sme`/`sme2`.
  - `wasm32`: `simd128` and `relaxed-simd`. Wasm links `std::rt::libc`, `std::rt::libm`, and
    `std::rt::builtins` over WASI preview 1.
- **Precedence order:** target baseline -> `target-cpu` (`-march=`/`-mcpu=`/`--target-cpu=`) ->
  `target-features` (profile replaces top-level) -> `--target-feature=` -> implication closure.
- **Runtime SIMD dispatch (`x86_64`):** at `opt-level >= 2`, functions with vector code also compile
  dispatched copies selected at run time. Override levels with `--simd-dispatch=x86-64-v2,x86-64-v3`
  or `--simd-dispatch=off`. Use `--simd-width=512` to prefer 512-bit AVX-512 vectors (default 256).

## CLI Command Reference

### Build, Run, Clean, and Scaffolding

```sh
super-c build [<dir/file>] [-o path] [--profile=P] [--bin=NAME|--lib] [--out-dir=D] [--jobs=N] [--emit-c]
super-c release [<dir/file>]          # alias for build --profile=release
super-c run [--bin=NAME]              # build and run the project binary
super-c clean [--full]                # sweep caches and idle outputs (--full: delete out-dir)
super-c new <name>                    # scaffold a new project directory
super-c init                          # scaffold a project in the current directory
super-c command <name>                # run [command.<name>] from build.toml
```

Additional `build`/`release` flags:

- `--transpiler=CMD`: run external transpiler command (for example WASI self-host fixpoint) before
  linking with the host engine.
- `--opt-report[=PATH]`: write deterministic JSONL optimization report (vectorize, inline, BCE).
- `--layout-report[=PATH]`: write deterministic JSONL struct layout report (size, alignment,
  padding holes, cache lines, field offsets).
- `--emit-dts[=PATH]`: emit TypeScript `.d.ts` declarations for Wasm exports.
- `--no-lint`: disable on-by-default build lints.
- `--no-trusted-code=PKG`: forbid trusted code in `PKG` (`*` for all vendored packages).
- `--forbid-capabilities=PKG=CAPS`: forbid comma-separated OS/FFI capabilities
  (`fs,net,process,env,dylib,vm,signal,numa,platform,ffi,all`) in `PKG`.
- `--diagnostics-json[=PATH]`: write structured JSONL diagnostics.
- `--const-eval-steps=N`, `--const-eval-memory=SIZE`: override compile-time evaluation budgets.
- `--bootstrap-tags`: accept unknown attributes, std intrinsics, and `build.toml` keys when
  building newer source with an older compiler.

### Testing and Benchmarking (`test`, `bench`)

```sh
super-c test [app.spc] [--quiet] [--no-run|--no-build] [--filter=S] [--test-filter-file=F]
             [--test-shard=K/N] [--test-durations=F] [--test-record-durations[=F]]
             [--test-jobs=N] [--test-timeout=S] [--test-no-fork]
super-c bench [--no-run] [--filter=S] [--against=FILE]
```

- `--quiet` prints only failures, totals, and slowest tests.
- `--against=FILE` compares benchmark runs against a saved JSON/JSONL baseline (`SC_BENCH_OUT`).

### Formatting (`fmt`) and Linting (`lint`)

```sh
super-c fmt [--check] [-s|--simplify] [--jobs=N] [path...|-]
super-c lint [--fix] [--const] [--proofs] [--docs] [--jobs=N] [--target=T --arch=A --target-cpu=C] [path...]
```

- `fmt` formats to 120 columns (`@fmt.skip` opts out a declaration or block; `fmt -` formats stdin
  to stdout). `--check` exits 1 without modifying files if reformatting is needed. `-s`
  (`--simplify`) strips redundant turbofish lists and `let` type annotations on error-free code
  (cannot combine with `--check`).
- `lint` flags unused imports/members/labels/`pub`, unnecessary `mut`/`unsafe`/casts, unreachable
  code, constant conditions, dead stores, discarded pure results, `missing-free` (error), redundant
  `@target_feature` `unsafe`, and concurrency hazards (unbounded blocking waits in `Free::free`,
  loop arms ignoring close/cancel).
  - `--fix`: applies automatic fixes repeatedly until a fixed point.
  - `--const`: suggests functions that can be marked `const fn`.
  - `--proofs`: flags costly `assert`s with proved lemma rewrites (`--fix` trims unneeded proof
    steps).
  - `--docs`: enforces tier-1 `//` module headers (`E0592`), `///` on `pub` items only
    (`E0589`/`E0590`), and intra-doc link resolution (`E0591`).

### Documentation (`doc`)

```sh
super-c doc [<path>...] [-o DIR|--out-dir=DIR] [--name=TITLE] [--include=PATH] [--wasm=PATH]
            [--open] [--std] [--private] [--markdown] [--llms-txt|--no-llms-txt] [--check] [--test]
            [--inventory|--excuses|--strip] [--write] [--keep-triple] [--keep-header] [--jobs=N]
```

Generates a static documentation website (`index.html` landing page, `code.html` module reference,
`guides/*.html` chapters with previous/next navigation, `search.html` plus `Cmd+K`/`/` command
palette backed by `search-index.js` for zero-server `file://` search, `play.html` client-side
WebAssembly playground, `search-index.json`, and `llms.txt` by default) and prints
`doc: wrote <out-dir>/index.html`. Whole-project mode automatically includes `src/` (and `docs/`
when present); paths and `--include` dispatch by extension (`.spc` files build API pages, `.md`
files build Guides). Defaults can also be configured under `[doc]` in `build.toml` (`name`,
`out-dir`, `include`, `playground-wasm`, `std`, `private`, `markdown`, `llms-txt`).

- `-o DIR` / `--out-dir=DIR`: output directory (default `build/doc`).
- `--name=TITLE`: site title.
- `--include=PATH`: include an extra `.spc`/`.md` file or directory (repeatable; e.g. `--include=std`, `--include=README.md`).
- `--wasm=PATH`: stage a compiled `super-c.wasm` binary plus a deterministic `std-bundle.json`
  snapshot of `std/` and `ffi/` under `<out-dir>/play/` for zero-server in-browser compilation and
  execution (Run, Check, Emit C11, Format). Build the compiler bundle with
  `super-c build --target=wasm --profile=release -o build/wasm/super-c.wasm`.
- `--open`: open the generated `index.html` in the default browser.
- `--std`: include `std` modules (also enabled automatically when `std` is passed via path or `--include`).
- `--private`: include non-public items.
- `--markdown`: emit Markdown mirror files alongside HTML.
- `--llms-txt` / `--no-llms-txt`: control `llms.txt` emission (enabled by default).
- `--check`: validate doc structure and intra-doc links without writing files.
- `--test`: compile and run fenced Super-C doc-tests in `.spc` comments and `.md` files. Supported
  fence modifiers: ```` ```superc ```` (compile and run), ```` ```superc,no_run ```` (compile only),
  ```` ```superc,compile_fail ```` (must fail compilation), and ```` ```superc,ignore ```` (skip).
  Lines starting with `# ` compile with the prefix stripped and stay hidden in rendered docs.
- `--inventory`, `--excuses`, `--strip` (with `--write`, `--keep-triple`, `--keep-header`): audit
  or strip comments during documentation maintenance.

### Language Server (`lsp`)

```sh
super-c lsp [--capabilities|--version]
```

Runs the stdio JSON-RPC language server (diagnostics, hover with type/field layout and keyword
docs, go to definition/type/implementation, references, highlight, rename, completion, signature
help, call and type hierarchy, document and workspace symbols, folding, selection ranges, inlay
hints, semantic tokens, formatting, quick fixes, and `build.toml` checks). `editors/vscode/`
connects it to VS Code.

### Profiling, Auditing, API Diff, and LIR (`hotspot`, `audit`, `api`, `lir`)

```sh
super-c hotspot [<file>] [-o out] [--profile=P] [-O0..-O3] [--jobs=N]
                [--sample[=HZ]|--block-counts|--static] [--profile-file=P]
                [--sort=self|incl|calls] [--top=N] [--std] [--cold] [--suggest] [--verbose] [--json]
                [-- <args>...]
super-c audit [--std] [--json] [--jobs=N] [<path>...]
super-c api dump [path] [-o out.json] [--jobs=N]
super-c api diff old.json new.json [--json] [--fail-on-breaking] [--jobs=N]
super-c lir <file.lir> [-o out] [-O0..-O3|-Os|-Oz] [--target=T --arch=A --target-cpu=C --target-feature=F]
            [--verify-only] [--check-axioms] [--emit-lir] [--whole-program] [--pic] [--jobs=N]
```

- `hotspot` defaults to `--profile=release` (`-O3`), performs post-optimization Big-O complexity
  analysis and native in-process statistical CPU sampling (999 Hz, `--sample[=HZ]`, zero external
  tools) or exact block counts (`--block-counts`), and reports rewrite suggestions not already
  eliminated by the optimizer.
- `audit` inventories every trusted-code site (`unsafe`, `extern`, `@trusted`, `@unsafe`, `asm`,
  `volatile`, `static mut`) per package.
- `api dump` / `api diff` capture contract-aware public API snapshots (types, fields, `@attribute`
  schemas, `sealed`, contracts) and classify changes as `BREAKING`, `MINOR`, or `PATCH` (exits 1
  with `--fail-on-breaking`).
- `lir` parses and verifies textual LIR (`lir [v1]`), optionally lowers axioms to runtime traps
  (`--check-axioms`), optimizes, and emits LIR (`--emit-lir`) or a native object (`-o`).

### Bindgen, Vendoring, Tool Server, and Self-Update

```sh
super-c bindgen header.h -o out.spc [--link=NAME] [--header=SPELLING] [-I DIR] [--from=PART]
                [--cflag=F] [--sysroot=DIR] [--jobs=N]
super-c vendor <source> [name] [--dir=D] [--ref=R] [--force]
super-c tool-server --stdio|--socket=PATH [--grant=CAPS] [--root=DIR] [--max-frame=N] [--max-workspaces=N]
super-c update [--check]
```

- `bindgen` generates `extern "C"` modules from C headers (directories recurse when `-o` names an
  output folder; re-run per target).
- `vendor` copies a git repository or local directory into `vendor/<name>` (import as
  `vendor::NAME::module`), strips `.git`, and writes `.vendor`.
- `tool-server` serves the framed JSON v1 compiler API (workspaces, edits, diagnostics, syntax,
  navigation, rename, IR views, and LIR methods) over stdio or an owner-only `0600` Unix socket.
- `update` downloads the latest host release and atomically replaces the binary (plus `std/` and
  `ffi/` in standalone installs); `--check` checks without installing.

## Generated C Output Layout (`--emit-c`)

`super-c build --emit-c app.spc` writes readable C11 to `build/debug/raw/` next to the source.
Project builds write to `<out-dir>/<profile>/raw/`.

```text
build/debug/raw/
  super_rt.h                  # libc includes, checked arithmetic, runtime prototypes
  std/rt/base.c               # runtime: traps, leak checker, stack-overflow report
  __sc_fwd.h                  # shared forward declarations included first by every unit
  __sc_t/<type>.h             # one header per type: definition and _Static_assert layout check
  app.c                       # one C file per module (large modules split as app__p1.c, ...)
  app.h                       # module prototypes for external C callers
  app__inst.c                 # monomorphized generic instances owned by the module
  __std/                      # demanded standard library modules only
  __sc_registry.c             # runtime helpers, ZST sentinels, reflection table
  __sc_unity.c                # small programs (< 2 MiB): single-unit include wrapper
  __sc_pack<k>.c              # larger programs: packed groups of small units (~256 KiB each)
  __sc_ct.o                   # @constant_time functions compiled by Super-C's native backend
  __units                     # C/object units to compile and link, one per line
  __units_nobuiltin           # wasm32 only: std libc/libm units requiring -fno-builtin
  __cflags                    # compiler flags: dialect, target, CPU features, opt level
  __ldflags                   # linker flags collected from @link, one per line
  __sc_shards  __sc_manifest  # sticky shard counts and emitted file manifest
```

Includes are relative, so the directory compiles with no `-I` flags. `__cflags` includes
`-funsigned-char`, `-ffp-contract=off` (matching compile-time floating-point semantics), and
`-Werror=incompatible-pointer-types`:

```sh
cd build/debug/raw
cc $(cat __cflags) $(cat __units) $(cat __ldflags) -o app
```

On `wasm32`, compile every file in `__units_nobuiltin` with `$(cat __cflags) -fno-builtin` before
linking. Single-module programs keep plain C symbol names with no module prefix.
