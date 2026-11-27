# Byte-Identical Fixpoint Verification

The self-hosting contract requires that the compiler, when compiled by itself, produces
byte-identical output across two generations. Every optimization must be verified against
this contract.

## The Protocol

`sh ci/gate.sh` runs the contract (`sh ci/gate.sh --core` skips `check.sh` and the
profile builds). The manual clean-room form is
[fixpoint-verification.md](../../super-c-self-hosting/references/fixpoint-verification.md)
in the self-hosting skill.

The emitted C tree is `gen_root`: `<root>/build/<profile>/raw` for a bare build,
`<out-dir>/<profile>/raw` for a manifest build, which the C compile reads too; compare `raw`.

The gate's form (`ci/gate.sh`, `ci/contract.sh`):

1. Copy `src`, `std`, `ffi` and `build.toml` into a clean tree, and the compiler beside
   them, so `std`/`ffi` resolve inside the copy.
2. Gen-1: `./super-c build --profile=test` in the tree; keep the resulting compiler.
3. Remove `build/`. Gen-2: the gen-1 binary, copied into the tree root, builds again
   at the same output path with the same options.
4. Compare the two native binaries with `cmp`. Generation two then runs the worker-count
   identity checks for C emission and native objects. Tree comparisons exclude only
   `CONTRACT_NONDET_FILES` (`.tu_cache`, `.opt_cache`).

The per-TU cache header hashes the running compiler's content (`header_hash` in
`src/driver/tuc.spc`, `compiler_id` in `src/driver/util.spc`), so `.tu_cache` differs
between two generations by construction; so does the optimizer's cache beside it
(`.opt_cache`, its settings hash). Exclude them, or set `SC_NO_TU_CACHE=1` for both
generations: then the files are not written and the diff needs no exclusion. Any other
difference is a semantic regression unless the contract itself is intentionally changed.

## Absolute Paths in the Emitted Tree

The include paths in `__sc_fwd.h` are
relative when the included file and the tree lie below the working directory, and absolute
otherwise (`include_name`); the content hash of `__sc_fwd.h` in `__sc_manifest` follows them.

- **Gen-1 vs gen-2, or an A/B of two compilers, in one tree:** diff everything (minus
  `.tu_cache` and `.opt_cache` when the TU cache is on). The out-dir does not change the emitted tree.
- **Two copies of the repository:** `std`/`ffi` lie inside each copy, so the trees are equal. A
  `std`/`ffi` outside the working directory is named by its absolute path: compare such builds
  only with the same `std`/`ffi` root.

## Common Fixpoint Breakages

| Symptom | Cause |
|---------|-------|
| Non-deterministic symbol order | Hash map iteration order leaked into output |
| Different interning IDs | New interning entries from optimization code |
| Missing or extra function | Dead code elimination changed by optimization |
| Different constant values | Compile-time evaluation order dependency |
| Different line/column in emitted comments | Formatter or emitter position tracking changed |
| Only `.tu_cache` or `.opt_cache` differs | Per-TU cache on and not excluded |
| Path-only diffs in `__sc_fwd.h`, `__sc_manifest` | Builds used different `std`/`ffi` roots outside the working directory |

## Prevention

- Never leak hash map iteration order into emitted output. Use sorted iteration or a
  deterministic insertion-order map.
- Prefilter without reordering: if you skip items during emission, skip them in-place
  rather than copying to a new container.
- Run the full fixpoint gate once after the complete change; use focused checks while editing.

## The Bootstrap Command

The `build.toml` shortcut runs the full two-stage bootstrap:

```sh
super-c command bootstrap
```

This builds stage-1 with bootstrap tags, then uses stage-1 to build stage-2, and removes
stage-1. The output is the verified compiler binary.
