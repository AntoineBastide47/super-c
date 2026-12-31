# Fixpoint Verification Protocol

Clean-room protocol for verifying the byte-identical two-generation fixpoint.
`sh ci/gate.sh` runs the full contract (`--core` skips `check.sh` and profile builds; CI
partitions `--core` across parallel jobs with `--fixpoint`, `--opt-cache`, and `--strict-c`),
including one-worker versus every-core identity checks under each `SC_TASK_DELAY` seed
(`ci/contract.sh`).

The gate keeps the per-TU cache on and excludes only `CONTRACT_NONDET_FILES` (`.tu_cache`,
`.opt_cache`, `.ws_image`, `.ws_objs`, `.ws_dirty`) in `same_tree`. The manual form below disables
all caches and compares the two binaries directly.

Both generations must use the same source, output, `std/`, and `ffi/` paths. Place the
bootstrap binary beside the copied `std/` and `ffi/` directories so executable-relative library
lookup stays identical.

## Steps

Run from the repository root with a rebuilt `./super-c`:

```sh
set -eu
fix_dir=$(mktemp -d /tmp/super-c-fix.XXXXXX)
rsync -a --exclude=build src std ffi build.toml "$fix_dir/"
cp ./super-c "$fix_dir/bootstrap-bin"

export SC_NO_CACHE=1
export SC_NO_EMIT_CACHE=1
export SC_NO_TU_CACHE=1

# Both generations link under the same name: the binary records its output path.
(cd "$fix_dir" && ./bootstrap-bin build --profile=test)
mv "$fix_dir/build/test/super-c" "$fix_dir/gen1-bin"
rm -rf "$fix_dir/build"
(cd "$fix_dir" && SC_BC_VALIDATE=1 SC_TYPE_VALIDATE=1 ./gen1-bin build --profile=test)
cmp "$fix_dir/gen1-bin" "$fix_dir/build/test/super-c"
```

For fast local C-tree diffs between optimization steps, compare `<out-dir>/<profile>/raw`
from two compilers run in the same checkout with `--jobs=1` and every core
(`SC_NO_CACHE=1 SC_NO_TU_CACHE=1`); the emitted tree does not depend on `--out-dir`.

To compile an emitted C tree (`--emit-c`), use `ci/cc_tree.sh`, never a loop over every `.c`
file: pack/unity files include their members, and wasm32's `__units_nobuiltin` need
`-fno-builtin`.

## Paths in the Emitted Tree

Include paths in `__sc_fwd.h` are relative when the included file and the tree lie below the
working directory, and absolute otherwise (`include_name`); `__sc_manifest` hashes follow them.
Every std TU that spells an assertion location also embeds the std path. A bootstrap binary
outside the temporary tree can pick a different `std/` and `ffi/`. Run both generations inside
one tree with matching library roots; never normalize or exclude path diffs.

## Do Not Trust the Cache

Disable build-record, emit-stamp, and per-TU caches with the three variables above, and start
each generation without a `build/` directory. `touch` does not invalidate content-hash caches.

The per-TU cache header and `.opt_cache` hash `tuc_id()` (`header_hash` in `src/driver/tuc.spc`,
`compiler_source_hash()` in `src/driver/util.spc`, falling back to `compiler_id()` when unstamped;
`compiler_id()` also falls back to `compiler_source_hash()` on Wasm where `exe_path()` is unavailable),
and `.opt_cache` hashes optimizer settings. Setting `SC_NO_TU_CACHE=1` prevents writing them so the
diff needs no exclusions.

## Common Breakages and Prevention

| Symptom | Cause |
|---------|-------|
| Non-deterministic symbol order | Hash map iteration order leaked into output |
| Different interning IDs | New interning entries from changed code |
| Missing or extra function | Dead code elimination changed |
| Different constant values | Compile-time evaluation order dependency |
| Different line/column in emitted comments | Formatter or emitter position tracking changed |
| Path-only diffs in `__sc_fwd.h`, `__sc_manifest` | Compilers selected different `std/`/`ffi/` roots outside cwd |
| Only `.tu_cache`, `.opt_cache`, or `.ws_*` differs | Incremental cache not disabled or excluded |
| `super_rt.h` static assertion on `CHAR_MIN` | `-funsigned-char` missing from C compile |

Prevention:
- Never leak hash map iteration order into emitted output; use sorted or insertion-order iteration.
- Prefilter in-place without reordering so interning and emit order stay identical.
- Run the full fixpoint gate once after the complete change; use focused checks while editing.
