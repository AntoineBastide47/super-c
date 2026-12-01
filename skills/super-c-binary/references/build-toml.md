# build.toml

The manifest file configures any Super-C project, not just the compiler.

```toml
bin = "super-c"              # output binary name
root = "src/main.spc"        # entry point
target-features = []         # CPU features (see CPU features below)
target-cpu = "x86-64-v2"     # x86_64 level before the feature lists (skipped on another instruction set)
simd-width = 256             # vector width the planner prefers on AVX-512: 256 or 512
simd-dispatch = "x86-64-v3"  # x86_64: levels of the run-time copies of vector code, or "off"
std_internals = true         # the project names std's unstable `pub(package)` items (std::platform); the compiler sets it
prove-steps = 8000000        # the steps (blocks walked and solver steps) the proof of one function outside
                             # std may spend (default 4000000; past it, error "exceeds its step budget");
                             # lint and the language server read it too

[lib]                        # library target (optional; root defaults to src/lib.spc,
type = ["static", "shared"]  # type defaults to static; a shared library records its own file name
                             # (`@rpath/lib<name>.dylib`, `-soname lib<name>.so`) as its install name)

[bin.tool]                   # extra binary (optional)
root = "tools/tool.spc"

[command.bootstrap]          # custom command
run = [
    "./super-c build --bootstrap-tags -o stage1-super-c",
    "./stage1-super-c build",
    "rm -rf stage1-super-c",
]

[command.profile]           # a command's `env` entries are set in the process environment, never as a shell prefix
run = [
    "./super-c bench --no-run --filter=self_transpile",
    "samply record --rate 1000 build/bench-bin --in-process",
]

[profile.fast]               # a profile: optimization level, code-generation flags, debug information,
                             # link inputs, strip
opt-level = 2                # 0 | 1 | 2 | 3 | "s" | "z": the LIR optimizer runs above 0
vectorize = false            # a code-generation flag over the level's default (each -f<flag> has its key)
fp-contract = "fast"         # "fast" | "off" (-ffp-contract=)
debug = true                 # DWARF line tables in the objects
ldflags = ["-lz"]            # link inputs in the C driver's syntax (-l, -L), after the manifest-level ones
link-args = ["-z,stack-size=16777216"] # -Wl,<entry> to the own linker, after ldflags (here ELF's stack);
                             # an option it does not take fails the link
strip = true                 # the own linker leaves out the symbol table and the debug sections
overflow-checks = false      # integer overflow wraps instead of trapping (default: checks at opt-level 0/1)
lockdep = true               # the runtime's lock-order checks (the build constant LOCKDEP; SC_LOCK_ORDER reports)
target-features = ["+simd128"] # replaces the build-level list for this profile

[profile.release]            # a section naming a built-in profile starts from its values and
opt-level = 2                # overrides only the keys it sets (an array replaces the whole array)

[shards]                     # output shard override: module TU count for a module
"driver::emit" = 3           # a chunk lands in shard (stable symbol hash mod count)

[instance-shards]            # instance shard count override per owner module
"__std::vector" = 2
```

The compiler decides shard counts itself from the emitted size, about one shard per
256 KiB of C, and records them in `raw/__sc_shards` (`module<TAB>tus<TAB>insts`, one
line per module with more than one shard); the next build reads that file and keeps a
count while every shard stays between half and one and a half times the target, so a
module near a boundary does not flip (a fresh tree splits at the target). A `[shards]` or `[instance-shards]` entry
overrides the count for that module. A shard count is an output schema: changing it
rewrites every shard of that module (the build names the migration); an ordinary source
edit never moves a chunk between shards.

### Built-in profiles

| Profile | Character | Use |
|---------|-----------|-----|
| `debug` | `opt-level = 0`, `debug` | Development (**default** of a manifest build) |
| `release` | `opt-level = 3`, `strip` | Shipping |
| `bench` | `opt-level = 3`, `debug` | Benchmarking/profiling |
| `test` | `opt-level = 1` | The `super-c test` runner, and the compiler under test when `test` has no `--profile` (`<out-dir>/test-bin`) |

The profiles live in `src/build_system/manifest.spc` (`add_builtin_profiles`). Integer overflow (signed
and unsigned) traps under `debug` and `test` and wraps under `release` and `bench` (language skill,
`operations.md`): `Profile::arith_wraps`, the `overflow-checks` key, else `opt-level` 2, 3, `"s"` or
`"z"`. A build with no profile (`super-c build foo.spc`) checks. `lockdep = true` compiles in the
runtime's lock-order checks (the build constant `LOCKDEP`); `SC_LOCK_ORDER` switches their reports on.

### Optimization levels and code-generation flags

`-O0` .. `-O3`, `-Os` and `-Oz` replace the profile's `opt-level`; `-f<flag>` and `-fno-<flag>` turn a
flag on or off over the level's defaults and the profile's keys, the last one winning; a profile key
`<flag> = true|false` does the same (`cg_effective`, `cg_flag` and `cg_key` in
`src/build_system/manifest.spc`). The level and the flags are part of the emit stamp and of each
native object's key.

| Flag | On at | Effect |
|------|-------|--------|
| `omit-frame-pointer` | 1, 2, 3, s, z | Functions address their frames through the stack pointer (arm64: leaf functions only, as Apple's ABI allows) |
| `inline` | 1, 2, 3, s, z | The LIR inliner runs (`-fno-inline`: no call inlines) |
| `inline-functions` | 2, 3, s | Calls inline past the ones that shrink the code (budgets per level: `inline_budget` in `src/driver/emit.spc`) |
| `unroll-loops` | 2, 3 | Loops whose trip count is known unroll fully (copies of up to 300 instructions at 3, 150 at 2) |
| `unswitch-loops` | 3 | A loop copies itself for each side of a branch on a value it does not change (up to 50 instructions) |
| `version-loops-for-bounds` | 2, 3 | A loop of up to 200 instructions copies itself without its bounds checks, entered when one test before it proves them all: any number of checks at 3, one at 2 (a check against the lesser of two lengths counts as two; `version_checks` in `src/driver/emit.spc`) |
| `vectorize` | 2, 3, s | Counted loops over slices, and loops that step pointers beside a counter, run 16-byte vectors, 4 interleaved (1 at s); what an interleaved loop leaves runs one vector at a time (an epilogue); isomorphic straight-line values, a loop's carried ones too, pack into vectors (`src/lir/slp.spc`); arm64 and x86-64 only |
| `strict-aliasing` | 2, 3, s, z | A typed access touches no object of another scalar type (language skill, `operations.md`) |
| `fast-math` | | `associative-math`, `reciprocal-math`, `finite-math-only`, `-fno-signed-zeros` and `fp-contract=fast` (`-ffp-contract=off` clears it), each its own flag too. The prover gives each float operation every value they let the optimizer compute (`super-c-language`, basics: floats): a reassociated sum or product keeps only its order against an operand that may be a partial result, a quotient may be a product by the reciprocal, a sum with a product may be fused, a zero may take either sign, an ordered comparison of a NaN is unknown |
| `stack-protector`, `-strong`, `-all` | | A canary between a function's stack memory and its saved registers, checked before it returns: functions with a slot of 8 bytes or more, with any slot, or all; one at a time (`-fno-stack-protector` clears them). The native build counts a slot only when a block that may return reads its address: a slot only failure paths use (a panic's message) adds no canary (`lir::verify::protected`) |
| `function-sections`, `data-sections` | 1, 2, 3, s, z | A section per function or variable, and the link drops what nothing reaches from the entry, the exports and the kept symbols (the build adds `-Wl,-dead_strip` on Mach-O, `-Wl,--gc-sections` elsewhere) |
| `fold-functions` | 1, 2, 3, s, z | With the link's GC, the link keeps one copy of identical functions whose address nothing takes (the build adds `-Wl,--icf=safe`, LLD's safe identical code folding): a call or jump takes no address; any other reference, an export, the entry or a kept symbol does, so functions a program compares by address stay apart. A folded function's symbol names its copy's address |
| `plt` | 0 to z | `-fno-plt`, ELF: a call of an extern declaration's function loads its address from its GOT slot; the x86-64 link turns one whose target the output defines into a direct call |
| `prove` | 0 to z | The prover checks every contract (`requires`, `ensures`, `decreases`, loop `invariant`) and every `@prove_exhaustive` function, and every conversion into a pattern type the checker cannot decide, and fails the build on one it cannot prove (error 538); a bounds check it proves is removed, and a proved `requires` that compares a parameter with a constant gives the optimizer the parameter's range. `-fno-prove` skips the proofs: no check is removed, no `requires` gives a range, and each such conversion is checked at run time |
| `contract-checks` | | The contract checks of the program's modules also run (a std module's clauses are proved only: they may name spec functions): a false clause traps with "assertion failed: `<clause>`", a conversion into a pattern type with "assertion failed: `<value>`". Off, a build emits no check and its output is byte-identical to the same program without contracts |
| `block-counts` | | Native only: each function counts the executions of each of its Core IR blocks in a 64-bit counter, and at exit the program appends `name<TAB>count` (the sum) for each function that ran to the file `$SC_BLOCK_COUNTS` names, and `name<TAB>c0 c1 ..` (per block) to the file `$SC_BLOCK_PROFILE` names (`%p` in a name the process id; nothing without the variable): the training run of a build `SC_PROFILE_USE` guides. The counters are not atomic: count a one-thread run. The CI build work count (`measurement.md` in the optimization skill) |

At 1, 2 and 3 a loop whose header test has at most 8 instructions also rotates (the test copied to its
end); `loop_budgets` in `src/driver/emit.spc` holds the budgets. `-march=C` is `--target-cpu=C`.

A build tree records the proofs that held (`__sc_prove`, `prove_cached` in `src/driver/emit.spc`): one
key per module whose obligations all held, over the module's source, the shapes (`tuc::Shapes`: the
text outside the function bodies) of every module it imports or names (transitively), the functions
the type check's evaluations ran for each of those modules and the values they computed for its
constants (`tuc::ce_sites`), the
prelude's sources, the bodies the build keeps of the module and their recursion components, the
compiler identity, the target, the architecture, the level and the flags, and outside std `prove-steps`. Each key's `@d` lines list
the functions of other modules whose bodies its proofs read (`prv::check_kept`: a callee's parameter
writes, `ensures` chains, ownership), each with its text's hash (`tuc::body_hash`). A later build skips
the proofs of each module whose key the record holds while each of its `@d` lines still holds; a failed obligation is never recorded. A `@prove_exhaustive` function's module reads the
functions its runs enter (`iri::Interp.reads`) and those its inputs' bounds read. A module the tree's record misses reads the shared record of its key in the cache base
(`<base>/.prove/<key>`, `shared_record`, its `@d` lines by file), which every tree of any
project shares, and writes it once its proofs held: a second tree of the same sources proves nothing
again. `SC_CEMIT_STATS=1` prints
`prove: <n> to prove, <k> from the proof record, <w> workers` (`<w>`: the workers the proofs run on).

### Build cache

The build cache base is `$SC_CACHE_DIR`, else `~/.super-c/cache`. Each project caches in its own
root below it, `<base>/<project>` (`cache_root`: the manifest's `bin`, else its `[lib]` name, a byte
outside `[A-Za-z0-9._-]` or a leading `.` made `_`); script builds cache in
`<base>/.scripts`. Projects of one name share a root (the worktrees and copies of a project), and no
sweep reads or deletes outside the root of the build that runs it and the shared proof records
(`<base>/.prove`): not another project's root. Only `super-c clean --full` deletes a root, its
project's.

The sweeps (`sweep`) run after a successful build, at most once every 30 minutes each, in the root of
the build's project (or `.scripts`). The cache sweep (`<root>/.sweep`, `sweep_cache`) deletes the stale
prelude images (below). The proof sweep (`<base>/.prove/.sweep`, `sweep_proofs`) deletes the shared
proof records idle for 30 days and the temporary files idle for an hour. The project sweep (`<out-dir>/.sweep`, `sweep_project`): every out-dir entry
with nothing written for 30 days (a build tree, a link record, a binary) goes unless a build holds the
lock of a tree in it, as do the emitted trees below the root directory idle as long. `super-c clean`
runs the same sweeps at once; `super-c clean --full` removes the out-dir, the emitted trees and the
project's cache root.

The checked std prelude is cached as a file of the root's `prelude/` directory,
`<key><compiler>.img` (`src/driver/prelude_image.spc`). A build first loads the std prelude alone, resolves it and type
checks it up to the prelude gate (`prelude_stage`), with imports looked up under the std root only,
so the result does not depend on the project; the user's modules load after it (`load_user`). The
entry's name hashes the std directory as given, the target, arch, CPU features, vector settings,
`--test`, profile and profile names, `--bootstrap-tags`, the constant-evaluation
budgets and `SC_TYPE_COLLIDE`, then the compiler identity (`compiler_id`, `exe_id`: the content hash
the compiler's linker recorded, else the file's). The image records the
real path of the compiler that wrote it, the content hash and modification time of every prelude file
as the check read it, the clock before the load, and the listing of every directory the std
imports were looked up in, as the load listed it (the std directory's from before the load), so an
edit made during the check makes the next build check again; a build that finds both unchanged loads the image in place of parsing and checking std, and
checks the prelude again on any difference. A file whose modification time is the recorded one and
lay two seconds or more before the load keeps its hash unread, as the emit stamp's inputs do. A build that checks the prelude writes the image (not
when the prelude logged a warning) and loads it back, so both paths continue from the same state. The
read records a use (its mtime), and `SC_NO_CACHE` turns the cache off. Each compiler build writes new
images (about 7 MB each), so the cache sweep (`prelude_image::sweep`) deletes an image of another
format or name, one whose recorded compiler path no longer holds a file of its identity, and one
whose std files or directories changed; then those unused for 24 hours beyond the 5 most recently
used, and temp files older than an hour. It reads only each image's header and dependencies (about
2 KiB) and hashes each std file and compiler once per sweep. An image of a compiler that moved after
writing it goes too; that compiler checks the prelude once more. A project
file or a root file whose module path names a module the prelude loaded from another file is an
error.

The C tree `--emit-c` writes compiles as few units as it can. A program whose own C (module, instance
and registry units) stays under 2 MiB is one unit: `__sc_unity.c` includes those units, and `__units`
lists it in their place. A larger program, such as the compiler itself, groups its units of one shard
and less than 64 KiB of C in packs of about 256 KiB, `__sc_pack<k>.c`, each including its members. The
pack count is a shard count of those units' bytes (`shard_policy`), which `__sc_shards` records
(`packs<TAB>n`) and the next emission keeps while every pack stays within half and one and a half times
the target; a unit's pack is the hash of its file stem modulo the count, so an edit changes its own pack
and no other.

### Wasm C library

A wasm build links no C library of the toolchain: the loader adds `std::rt::libc` and
`std::rt::libm` (`std/rt/libc.spc`, `std/rt/libm.spc`, `Package::rt_libc`, `rt_libm`) to every
`--target=wasm` program, and `std::rt::builtins` gives the compiler-rt routines the backends call. The
modules call WASI preview 1 directly and compute what wasi-libc computes, bit for bit
(`tests/codegen/wasm_libc_test.spc` checks the math functions, printf, strtod, strtol, qsort, the scanf
family, locales, the time functions, signals, `sbrk` and more against wasi-libc). The header facts still
read wasi-libc's headers from the sysroot. The modules define every C function and object that std, the
ffi bindings and the compiler bind for wasm, signals as wasi-libc's `wasi-emulated-signal` emulates them
included; a test (`every_c_symbol_a_wasm_build_binds_is_defined`) checks it from the sources, on every
host. Absent: long double conversions (`%Lf` fails), and `fork`, `execvp`, `pipe`, `dup`,
`pthread_create` and the other functions WASI has no call for; a program that calls one fails to link.

### CPU features

A CPU feature selects instruction-set extensions without changing program results. The
authoritative feature table lives in `src/ir/cpu_features.spc` (`CPU_FEATURES`, mirrored by
`std::cpu::Feature`):
- **x86_64:** baseline `sse2` (plus platform defaults on macOS/iOS/Android); psABI levels
  `x86-64`, `x86-64-v2`, `x86-64-v3`, `x86-64-v4`; extensions including `avx`, `avx2`, `fma`,
  `bmi1`/`bmi2`, `avx512*`, `aes`, `sha`, `sha512` (`Feature::Sha512ni`), `avx10.1`/`10.2`.
- **aarch64:** baseline `neon` (`apple-m1` features on macOS, `apple-a7` on iOS); extensions
  including `fp16`, `dotprod`, `rdm`, `i8mm`, `bf16`, `aes`, `sha2`, `sha3`, `sha512`
  (`Feature::Sha512`), `crc`, `lse`, `rcpc`, `cssc`, `sve`/`sve2`, `sme`/`sme2`.
- **wasm32:** `simd128`, `relaxed-simd` (implies `simd128`).

Application order: target baseline -> `build.toml` `target-cpu` / `--target-cpu=L` (`-march=L`)
-> `target-features` (profile replaces build-level) -> `--target-feature=L` (`+name`/`-name`,
repeated flags join in order) -> implication closure. Disabling a baseline feature or passing
another ISA's feature on the CLI is an error (manifest lists skip other ISAs' features). The
closed feature set keys the emit stamp, TU cache, and native object record.

```sh
super-c build --target=wasm --target-feature=+simd128
super-c build --target-feature=+i8mm,+bf16
super-c build --target-cpu=x86-64-v3
super-c build --target-feature=x86-64-v2,+avx2
```

- `--simd-width=256|512` (`simd-width`): preferred AVX-512 width (default 256).
- `--simd-dispatch=L|off` (`simd-dispatch`): x86_64 run-time vector and scalar copy levels
  (default `x86-64-v3` at `opt-level >= 2`, `off` at 0/1 or profile-less script builds); `off`
  also disables Linux arm64 LSE/RCPC/CSSC copies and start-up SVE tail dispatch.
- For `@target_feature`, `@simd_impl`, `std::cpu::detect`, and lowering-planner details, see
  `super-c-language` ([simd.md](../../super-c-language/references/simd.md)) and
  `super-c-compiler-internals` ([simd-backends.md](../../super-c-compiler-internals/references/simd-backends.md)).

### Common flags

| Flag | Effect |
|------|--------|
| `--profile=NAME` | Select build profile (also the value of `PROFILE`). A bare `build <file.spc>` without it applies no profile while `PROFILE` still reads `debug`: pass `--profile=debug` for its debug information |
| `-O0` .. `-O3`, `-Os`, `-Oz` | The optimization level, over the profile's `opt-level` (Optimization levels above) |
| `-f<flag>`, `-fno-<flag>` | A code-generation flag, over the level's defaults and the profile's keys (Optimization levels above) |
| `-h`, `--help` | Print the usage on stdout and exit 0 |
| `--jobs=N` | Worker count for the parallel stages and the native compile, and the jobserver slots that nested `super-c` processes share (default: build.toml `jobs`, else one per CPU) |
| `--out-dir=DIR` | Override output directory (a bare `build file.spc` emits under `DIR/<profile>/raw`) |
| `-o NAME` | Output binary name (`build`/`release`/`bindgen` only, not with `--emit-c`) |
| `--bin=NAME` | Build/run only that `[bin.NAME]` target; with `-o PATH`, link it at PATH. An error without build.toml |
| `--transpiler=CMD` | `build`/`release` from build.toml: run CMD as the transpile step (see External transpiler in [commands.md](commands.md)). An error without build.toml |
| `--target=T` | Cross-compile OS: `windows`/`macos`/`linux`/`ios`/`android`/`wasm` (the value of `PLATFORM`). `wasm` reads its headers from `$WASI_SDK_PATH`'s sysroot (else `$WASI_SYSROOT`), links an 8 MiB stack placed first with std's C library (Wasm C library below), and strips at link time; `windows` links with an 8 MiB main-thread stack, so every target's main thread has the stack of Linux and macOS. A cross build needs the target's sysroot for its headers and libraries (`--sysroot=DIR`, else discovered) |
| `--arch=A` | Cross-compile arch: `x86_64`/`aarch64`/`wasm32` (the value of `ARCH`) |
| `--sysroot=DIR` | The target's C library tree, its headers and libraries (`src/bindgen/ctarget.spc`). Default: the SDK `SDKROOT`, `DEVELOPER_DIR` or xcrun names on Apple targets; on Linux the running system's `/usr/include`, for another instruction set only through its multiarch directory; the NDK of `ANDROID_NDK_HOME`; mingw-w64's tree beside a mingw `gcc` or `clang` in PATH; the WASI sysroot on wasm. Without one a build stops with "no sysroot found for <triple>" |
| `--emit-c` | `build`/`release`: write the program's C tree (`__units`, `__cflags`, `__ldflags`; on wasm32, `__units_nobuiltin`; with `std::crypto::secret`, `__sc_ct.o`; Generated Output in [generated-output.md](generated-output.md)) and compile or link nothing |
| `--target-feature=L` | CPU features, a comma list of `+name`/`-name` applied after build.toml's `target-features` (see CPU features above) |
| `--target-cpu=L` | x86_64 level (`x86-64`, `x86-64-v2`, `x86-64-v3`, `x86-64-v4`) applied before every feature list; replaces build.toml's `target-cpu` |
| `--simd-width=W` | Vector width the planner prefers on AVX-512: `256` (default) or `512` |
| `--simd-dispatch=L` | x86_64: the levels of the run-time copies of vector code and of the scalar copies (comma list of `x86-64-v2` .. `x86-64-v4`, default `x86-64-v3` at opt-level 2 or more, `off` below and for a script without `--profile`), or `off`, which also turns off Linux arm64's LSE, RCPC and CSSC copies and its start-up SVE test; replaces build.toml's `simd-dispatch` |
| `--bootstrap-tags` | Enable `@platform` bootstrap tag gating; accept unknown attributes, and a std `@intrinsic` this compiler does not know (its declaration and the std bodies that call it go unchecked; emitting such a body fails); a manifest build also skips build.toml sections and keys this compiler does not know (a previous release building newer source) |
| `--no-lint` | Disable lint pass |
| `--const-eval-steps=N` | Cap compile-time evaluation steps (~2M default) |
| `--const-eval-memory=SIZE` | Cap compile-time evaluation memory (~96 MiB default) |
| `--lib` | Build as library instead of binary (an error without build.toml). The own archiver writes a static library for every target (`link::ar`) |
