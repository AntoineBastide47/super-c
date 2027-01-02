# build.toml, Profiles, Flags, and Caches

Source of truth: `src/build_system/manifest.spc`, `src/main.spc`.

## Manifest Schema (`build.toml`)

```toml
bin = "super-c"                  # binary name
root = "src/main.spc"            # entry point
out-dir = "build"                # output directory (default: "build")
test-dir = "tests"               # test discovery directory (default: "tests")
bench-dir = "bench"              # benchmark discovery directory (default: "bench")
default-profile = "debug"        # default profile for `super-c build`
jobs = 8                         # default worker / jobserver slot count
ldflags = ["-L/opt/lib"]         # build-level linker flags; `ldlibs = ["-lz"]` for libraries
target-features = []             # CPU features (see CPU features below)
target-cpu = "x86-64-v2"         # "native" or x86_64 psABI level (skipped on other ISAs)
simd-width = 256                 # preferred AVX-512 width: 256 | 512
simd-dispatch = "x86-64-v3"      # x86_64 runtime copy levels | "off"
std_internals = true             # allow std pub(package) items
const-eval-steps = 2000000       # CTFE step cap (0 = engine default; CLI overrides)
const-eval-memory = 100663296    # CTFE memory cap in bytes (0 = engine default; CLI overrides)
prove-steps = 8000000            # per-function prover step cap outside std (default 4000000)
lint-exclude = ["vendor"]        # project-relative paths excluded from `super-c lint`
no-trusted-code = ["vendor_pkg"] # ban unsafe/extern/@trusted/@unsafe/asm in listed packages ("*" = all vendor)
forbid-capabilities = ["*=all"]  # or [forbid-capabilities] table: ban fs/net/process/env/dylib/vm/signal/numa/platform/ffi/all per pkg

[lib]                            # optional; root defaults to src/lib.spc
name = "mylib"                   # optional library stem
root = "lib.spc"                 # optional entry point (example)
type = ["static", "shared"]      # default: ["static"]
exports = "all"                  # "all" | "c" (restrict shared/static exports to C-exported symbols)

[bin.tool]                       # extra binary
root = "tools/tool.spc"

[doc]                            # optional defaults for `super-c doc` (CLI flags override; auto-includes src/ and docs/)
name = "MyProject"               # site title (default: bin/lib or cwd basename)
out-dir = "build/doc"            # output directory (default: "build/doc")
include = ["std", "README.md"]   # extra project-relative .spc/.md files or dirs to include
playground-wasm = "build/wasm/super-c.wasm" # optional super-c.wasm binary staged into play/ with std-bundle.json, cache-bundle.json, and examples-lsp.json
std = false                      # include standard library modules
private = false                  # include private items and fields
markdown = false                 # emit Markdown pages alongside HTML
llms-txt = true                  # emit llms.txt index (default: true)

[command.bootstrap]              # custom command (`env` inline table sets process env, no shell)
needs-build = false              # optional: build main target before running `run`
env = { SC_NO_CACHE = "1" }
run = ["./super-c build --bootstrap-tags -o stage1-super-c", "./stage1-super-c build", "rm -rf stage1-super-c"]

[tools]                          # optional project analyzer/hook plugins (re-entry guarded by SC_TOOLS_RUN)
compiler = "./super-c"           # optional compiler path for building tool plugins
analyzers = ["tools/check.spc"]  # custom analyzer modules run on the package
hooks = ["tools/hook.spc"]       # build hook modules installed via `api::build::install`

[step.gen]                       # optional cached build step (inputs/outputs tracked unless cache = false)
argv = ["python3", "scripts/gen.py"]
inputs = ["spec.txt"]
outputs = ["gen.spc"]            # example generated output
env = ["GEN_MODE=1"]
cache = true

[profile.fast]                   # overrides built-in profile if named release/debug/bench/test
opt-level = 2                    # 0 | 1 | 2 | 3 | "s" | "z" (LIR opt runs > 0)
vectorize = false                # per-flag boolean override (matches -f<flag>)
fp-contract = "fast"             # "fast" | "off"
debug = true                     # DWARF line tables
ldflags = ["-lz"]                # -l / -L flags
link-args = ["-z,stack-size=16777216"] # -Wl,<entry> to own linker
strip = true                     # omit symtab + debug sections
overflow-checks = false          # default: true at all opt-levels (set false to wrap)
lockdep = true                   # compile LOCKDEP checks (report via SC_LOCK_ORDER)
relaxed-acquire = true           # harden Relaxed atomic loads and CAS failure orders to Acquire
target-features = ["+simd128"]   # replaces top-level list for this profile

[shards]                         # override C module shard count (default: ~1 / 256 KiB, sticky via __sc_shards)
"driver::emit" = 3
[instance-shards]                # override owner instance shard count
"__std::vector" = 2
```

## Built-In Profiles

| Profile | Settings | Use |
|---|---|---|
| `debug` | `opt-level = 0`, `debug = true`, overflow traps | Default manifest build |
| `release` | `opt-level = 3`, `strip = true`, overflow traps | Shipping |
| `bench` | `opt-level = 3`, `debug = true`, overflow traps | Profiling / benchmarking |
| `test` | `opt-level = 1`, overflow traps | `super-c test` runner and `<out-dir>/test-bin` |

## Optimization Levels and `-f` Flags

`-O0`..`-O3`, `-Os`, `-Oz` override `opt-level`; `-f<flag>` / `-fno-<flag>` override profile
keys (last wins). Both key the emit stamp and native object keys. `-march=C` and `-mcpu=C` alias
`--target-cpu=C`.

| Flag | On at | Effect |
|---|---|---|
| `omit-frame-pointer` | 1,2,3,s,z | SP-relative frames (arm64: leaf functions only) |
| `inline` / `inline-functions` | 1..z / 2,3,s | LIR inlining (`-fno-inline` disables; budgets in `src/driver/emit/`) |
| `unroll-loops` / `unswitch-loops` | 2,3 / 3 | Known-trip unroll (150/300 insns) / invariant branch unswitch (50 insns) |
| `version-loops-for-bounds` | 2,3 | Hoist bounds checks out of loops <= 200 insns (1 check at O2, any at O3) |
| `vectorize` | 2,3,s | 16 B loop vectorization (4x interleave, 1x at Os) + SLP (`src/lir/slp.spc`; arm64/x86-64) |
| `strict-aliasing` | 2,3,s,z | Typed scalar aliasing rule (`super-c-language`, `operations.md`) |
| `fast-math` | off | Enables `associative-math`, `reciprocal-math`, `finite-math-only`, `-fno-signed-zeros`, `-ffp-contract=fast` (`-ffp-contract=off` clears; prover widens float semantics accordingly) |
| `stack-protector` (`-strong`, `-all`) | off | Stack canaries on returning slots (`-fno-stack-protector` clears) |
| `function-sections`, `data-sections` | 1..z | Per-item sections + linker GC (`-Wl,-dead_strip` / `-Wl,--gc-sections`) |
| `fold-functions` | 1..z | Safe ICF (`-Wl,--icf=safe`) on non-address-taken identical functions |
| `plt` | 0..z | `-fno-plt` loads extern ELF calls via GOT (x86-64 linker relaxes local defs) |
| `prove` | 0..z | Static contract/pattern-type prover (`-fno-prove` skips proofs and checks pattern types at runtime) |
| `contract-checks` | off | Emit runtime assertions for program-module contracts (off = zero codegen impact) |
| `block-counts` | off | Native block execution counters written to `$SC_BLOCK_COUNTS` / `$SC_BLOCK_PROFILE` (for `SC_PROFILE_USE`) |
| `branch-hint-check` | off | Native `likely()`/`unlikely()` hit/miss verifier written as sorted JSONL at exit to `$SC_BRANCH_HINTS` (default stderr) |
| `sample-profile` | off | Native in-process statistical CPU sampler (`std/rt/sampler.spc`, keeps frame pointers and symbols) writing stack samples at exit to `$SC_SAMPLE_PROFILE` |
| `relaxed-acquire` | off | Upgrade `MemoryOrder::Relaxed` loads and CAS failure orders to `Acquire` (C header + LIR); alias `-fno-weak-relaxed-atomics` |

## Build Cache, Proofs, and Wasm C Library

- **Cache layout (`$SC_CACHE_DIR`, else `~/.super-c/cache`):** five shared directories across all
  projects and scripts: `<base>/.prelude` (prelude images), `<base>/.prove` (proof records),
  `<base>/.obj` (shared native objects), `<base>/.inspect/<os>-<isa>` (shared `super-c inspect`
  `.tu_cache`, `.opt_cache`, `__sc_native`, and `__sc_prove*` guarded by an exclusive `.lock`), and
  `<base>/.play_doc/<key>` (content-addressed `super-c doc --wasm` playground `cache-bundle.json`
  and `examples-lsp.json` snapshots). Sweeps run at most every 30 min after builds (or via
  `super-c clean`); `super-c clean --full` deletes out-dir and emitted trees below root without
  removing the shared cache.
- **Prelude image (`<base>/.prelude/<key><prelude_id>.img`):** caches checked std prelude keyed by
  target/arch/features/profile/flags/budgets, stamped `prelude_source_hash()` (`prelude_id()`), and
  `std_root`-relative std file hashes + dir listings (relocatable across installs; read-only bundled
  fallback at `SC_STD_PRELUDE_DIR` or `<std_root>/prelude`). Omits disk-backed `std` sources and
  rebuildable hash tables, LZ4-compresses on-disk payloads, and sweeps stale entries plus idle/LRU
  entries past a 128 MiB cap (retaining at least 5 newest live images). Disable with `SC_NO_CACHE=1`.
- **Proof cache (`__sc_prove` + `__sc_prove_items_<id>` + `<base>/.prove/<key>`):** skips
  re-proving unchanged modules whose `prover_id` (prover and direct IR-analysis source hash via
  `is_prover_module`, shared across compiler profiles), canonical Core IR body/contract/shell
  hashes (`ir::chash`), transitive shapes, CTFE reads, and `@d` callee body hashes match. When a
  module changes, per-module `__sc_prove_items_<id>` records skip unchanged items (`DefId`) whose
  canonical body hash, module non-fn hash, CTFE reads, and transitive callee contract/transparent
  spec hashes still match. `SC_PROVE_FULL_STD=1` (or a comma-separated `std::...` module list)
  writes subset-independent `std`/`ffi` records; read-only bundled proofs resolve from
  `SC_STD_PROVE_DIR` or `<std_root>/prove`. `SC_CEMIT_STATS=1` reports hit/miss counts.
- **Shared native object cache (`<base>/.obj/<codegen_id>_<key>.o`):** reuses compiled native objects
  (`SCO2` envelope with IPRA clobber masks, byte hash, and optional LZ4 compression) across cold
  builds and worktrees for both `std` and user packages when target, profile, stamped
  `codegen_source_hash()` (`codegen_id()`), and inputs match. Debug builds mix `comp_dir` only for
  pieces with relative file paths, so `std` debug objects share across worktrees. Sweeps evict
  stale-`codegen_id` `.o` files first and enforce idle retention plus a 512 MiB LRU cap
  (`sweep_objs_cap`). Disable with `SC_NO_CACHE=1` or `SC_NO_EMIT_CACHE=1`.
- **Workspace incremental image (`raw/.ws_image`, `.ws_objs`, `.ws_dirty`):** for native builds,
  persists per-module signatures, cross-module inline/CTFE/prover read sets, held LIR definitions,
  and object content hashes so surgical edits re-check and re-emit only the modified modules while
  reusing unchanged objects byte-identically (`src/driver/ws_image.spc`, `try_fast_package` in
  `src/driver/emit/ws_fast.spc`). Falls back to a full workspace build on signature/inline/prover/CTFE
  changes or external `.o` tampering; disable with `SC_NO_CACHE=1`, `SC_NO_TU_CACHE=1`, or
  `SC_NO_EMIT_CACHE=1` and inspect decisions with `SC_WS_TRACE=1`.
- **Comment-insensitive source hashing:** `loader::hash_token_stream` computes `tok_id` (comment-
  and whitespace-invariant, used by `hash_matching_modules` for the four stamped compiler hashes
  and by `std` proof keys) and `loc_tok_id` (comment-invariant while preserving each token's
  `(line, col)`, used by `.tu_cache` and `.emit_stamp` `in_t` entries). Position-preserving comment
  edits skip transpilation via `.emit_stamp`; line-shifting comment edits re-emit only the edited
  module without busting compiler hashes or proof records.
- **Unity & pack C units (`--emit-c`):** small trees (< 2 MiB) compile via `__sc_unity.c`; larger
  trees pack small units (< 64 KiB) into ~256 KiB `__sc_pack<k>.c` files.
- **Wasm C library (`--target=wasm`):** links `std::rt::libc`, `std::rt::libm`, and
  `std::rt::builtins` over WASI preview 1 (plus `std::rt::libc_threads` when `+atomics` is
  enabled; no toolchain libc, sysroot headers still checked). No `%Lf`, `fork`, `execvp`, `pipe`,
  `dup`, or `pthread_create`.

## CPU Features

Source of truth: `src/ir/cpu_features.spc` (`CPU_FEATURES` / `std::cpu::Feature`).
- **x86_64:** baseline `sse2`; levels `x86-64`, `x86-64-v2`, `x86-64-v3`, `x86-64-v4`; extensions
  `avx`, `avx2`, `fma`, `bmi1`/`bmi2`, `avx512*`, `aes`, `sha`, `sha512`, `avx10.1`/`10.2`.
- **aarch64:** baseline `neon` (wider on macOS/iOS); `fp16`, `dotprod`, `rdm`, `i8mm`, `bf16`,
  `aes`, `sha2`/`sha3`/`sha512`, `crc`, `lse`, `rcpc`, `cssc`, `sve`/`sve2`, `sme`/`sme2`.
- **wasm32:** `simd128`, `relaxed-simd`, `atomics` (enables Wasm Threads + `wasi-threads` shared memory and multi-worker `--jobs=N`).
- **`native`:** detects host ISA features via `std::cpu::detect` (filtered by target `never` mask; rejected on cross-ISA targets in strict mode and in `--simd-dispatch`).

Order: target baseline -> `target-cpu` / `--target-cpu=L` -> `target-features` (profile replaces
build-level) -> `--target-feature=L` (`+name`/`-name`) -> implication closure.

## Common Flags

| Flag | Effect |
|---|---|
| `--profile=NAME` | Select profile (`PROFILE` value; bare script needs `--profile=debug` for debug info) |
| `-O0`..`-O3`, `-Os`, `-Oz`, `-f<flag>`, `-fno-<flag>` | Override opt level / codegen flag |
| `-h`, `--help` | Print usage and exit 0 |
| `--jobs=N` | Parallel worker / jobserver slot count (default: `build.toml` `jobs`, else CPUs) |
| `--out-dir=DIR`, `-o NAME`, `--bin=NAME`, `--lib` | Output dir, binary path, extra `[bin.NAME]` target, or library build |
| `--transpiler=CMD` | External transpile command for manifest `build`/`release` ([commands.md](commands.md)) |
| `--target=T`, `--arch=A`, `--sysroot=DIR` | Cross target (`windows`/`macos`/`linux`/`ios`/`android`/`wasm`), arch (`x86_64`/`aarch64`/`wasm32`), C sysroot |
| `--emit-c` | Write C tree (`__units`, `__cflags`, `__ldflags`) and skip native compile/link |
| `--opt-report[=PATH]` | Write deterministic JSONL optimization report (vectorize, inline, bounds checks) to `PATH` (default/`-`: stderr); compiled bytes stay unchanged |
| `--layout-report[=PATH]` | Write deterministic JSONL struct layout report (size, alignment, holes, 64 B/128 B cache lines, field offsets) to `PATH` (default/`-`: stderr); compiled bytes stay unchanged |
| `--emit-dts[=PATH]` | Write TypeScript `.d.ts` declarations (`WasmExports`/`WasmInstance`) for Wasm exports (`PATH` default: `<artifact>.d.ts`; `-`: stdout); compiled bytes stay unchanged |
| `--target-feature=L`, `--target-cpu=L` (`-march=L`, `-mcpu=L`) | CPU feature list / `native` or x86_64 level |
| `--simd-width=256\|512`, `--simd-dispatch=L\|off` | AVX-512 width / runtime vector+scalar dispatch levels |
| `--bootstrap-tags` | Accept unknown attributes, std `@intrinsic`s, and `build.toml` keys (older compiler building newer source) |
| `--no-lint` | Disable lint pass |
| `-Werror`, `--deny-warnings` | Promote warnings to `error:` diagnostics (text and JSON) and fail builds on warnings (keyed in emit stamp) |
| `--no-trusted-code=PKG` | Ban trusted code (`unsafe`/`extern`/`@trusted`/`@unsafe`/`asm`) in `PKG` (`*` = all vendor packages) |
| `--forbid-capabilities=PKG=CAPS` | Ban comma-separated OS capabilities (`fs`, `net`, `process`, `env`, `dylib`, `vm`, `signal`, `numa`, `platform`, `ffi`, `all`) in `PKG` |
| `--diagnostics-json[=PATH]` | Emit deterministic JSON diagnostics (with `code`, `severity`, `message`, `span`, `notes`, `suggestions`) to `PATH` or stderr |
| `--const-eval-steps=N`, `--const-eval-memory=SIZE` | CTFE limits (~2M steps, ~96 MiB default) |
