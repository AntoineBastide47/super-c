# Output Layout: Headers, Shards, and Ownership

Source of truth: assembly/write-out in `src/driver/emit/`, definition chunks in
`src/emit/tu.spc`, and mangling/edges in `src/emit/mangle.spc`.

## Identifier Escaping

`Mangler::ident` appends `_` to C keywords and standard header macros (`I`, `errno`, `EOF`,
`E*`/`SIG*`/`FE_*`/`INT*_MAX`). Unprefixed file-scope symbols colliding with libc names
(`C_LIB_NAMES`, `pthread_*`, `int*_t`) also gain `_`; trailing-underscore collisions gain one
more `_` so escaping stays injective. Extern names escape C keywords only.

## Generated Tree (`gen_root`)

Default `<root>/build/<profile>/raw` (or `<out-dir>/<target-dir>/raw` for manifest builds).
Each profile owns its tree, manifest, per-TU cache, and orphan pruning.

- **Native (default) build:** `<mod>.o`, `<mod>__inst.o`, `__sc_registry_n.o`, `__sc_native`,
  `__sc_native_keys`, `__sc_hfacts`, `__ldflags`, `.tu_cache`, `.ws_image`, `.ws_objs`,
  `.ws_dirty`, `.opt_cache/`, minimal `__sc_manifest`. Writes no C.
- **`--emit-c` build:** relative `#include` paths (no `-I` flag); definition headers in stem
  order, then prototype headers in module order:

| File | Content |
|---|---|
| `__sc_fwd.h` | Runtime/standard includes, dyn fat types, `@emit_macro`, assert helpers, `__sc_wrap`, headerless extern prototypes needing no def header, dyn/ZST decls |
| `__sc_t/__scx<k>.h` | Scoped `extern "C" "<header>"` wrappers (in dependency order): header include, `#define __sc_x_<name> <name>` aliases, layout/const checks |
| `__sc_t/<stem>.h` | One definition header per emitted type: embedded-type includes, `typedef`, definition, `_Static_assert` size/align checks. Stem = C name (<= 40 B) else 23 B + `_` + FNV-64 hex (forced on case-folding collisions) |
| `<mod>.h` | Module interface for external C callers: result-carrier includes, `_ret` typedefs, cross-TU prototypes, constant/descriptor decls (not included by generated `.c` units) |
| `<mod>.c`, `__p<k>.c` | Forward + needed def headers, pointer-only typedef copies, cross-TU decls spelled by text (`XDecls`), module bodies sharded by `stable_item_hash(sym) % count` (default 1 shard / 256 KiB; `[shards]` overrides) |
| `<mod>__inst.c`, `__inst__p<k>.c` | Owned generic instances, free glue, constants, descriptors, dyn tables (same policy; `[instance-shards]` overrides) |
| `__sc_registry.c` | External defs of inline `super_rt.h`/`__sc_fwd.h` helpers (`SC_RT_EXTERNS`), ZST sentinels, sorted `@reflect` root table + constructor |
| `__sc_unity.c` / `__sc_pack<k>.c` | Unity include for small trees (< 2 MiB) or packs for units < 64 KiB (units pulling `__scx` headers or wasm libc compile standalone; wasm libc goes to `__units_nobuiltin` with `-fno-builtin`) |
| `__sc_shards` / `__sc_manifest` | Previous shard/pack/PCH counts (`__sc_shards`) and content-hashed file/policy inventory (`__sc_manifest`) |

## Ownership and Include Contracts

- **Types & array-pointer wrappers:** every defined type owns one `__sc_t/<stem>.h`. Pointers to
  arrays of defined aggregates spell as wrapper structs `<elem>__a<N>` defined after the element
  in its header (converted via `__sc_wrap` for strict aliasing).
- **Forward decls & type needs (`Mangler::tneed`):** each TU includes `__sc_t/<stem>.h` only for
  types needed complete (by-value, deref, field/index, sizeof, array element); pointer-only uses
  receive copied `typedef` lines. Never record a spelling edge during an existence query
  (causes worker-count diffs); keep `Mangler::no_edges` set when reserving local names.
- **Scoped headers (`__scx<k>.h`):** non-`super_rt.h` extern headers (and `std/rt/base.spc`
  headers) stay out of `__sc_fwd.h` to prevent macro pollution (`<windows.h>`). Items spell via
  `__sc_x_<name>` aliases so identifier scans stay exact; Core IR inlining skips callees using
  scoped headers.
- **Externs & TLS:** headerless externs outside libc/runtime get prototypes in `__sc_fwd.h`;
  `malloc`/`calloc`/`realloc`/`free` outside runtime map to `sc_lk_*`. `@thread_local` statics
  use `_Thread_local` with per-unit `static noinline` accessors (`(*sym__tls())`); C emission drops
  `inline`/`always_inline` on functions that access a `@thread_local` static (`body_uses_tls`, C11
  6.7.4p3; LIR still honors them). Module-level
  `asm` emits `__asm__(...)` in the module's first unit and keeps the module live.
- **Carriers, vectors, dyn:** multi-return uses tuple structs; array returns use shared
  `__sc_ret*` carriers. Vectors define `__sc_v<N>_<lane>` in their own header with `__sc_lane`
  helpers. Dyn vtables (`<stem>__vt`) hold `__free`, `tid`, interface + BFS superinterface
  methods (including one closed-world slot per observed generic-method specialization in
  `Package::dyn_gslots`), and `__super_<stem>` pointers for upcasts. By-value `self: Self` slots
  are null in non-owning vtables and use allocator-keyed move+dealloc thunks in owning vtables;
  erasable `Self` returns convert through thunks (`cemit.spc` and `lir/lower/unit.spc`).
- **Owner placement:** generic instances -> generic's module; free glue -> type's owner;
  constants -> declaring module; `Reflect::type_info` -> described type's owner (`core` for builtins);
  dyn tables -> receiver's owner (else interface's module).
- **Publishing:** `publish_file` (`publish_batch`, up to 4 workers) writes only changed files;
  `prune_orphans` removes stale outputs not in the build's `keep` list.

## Shard Policy and Caches

- `[shards]` and `[instance-shards]` in `build.toml` are part of the manifest schema; changing a
  count logs a migration on stderr and rewrites that module's shards.
- **Per-TU cache (`.tu_cache`):** keys each module on source, CTFE reads/values, transitive item
  shape hashes (`fin_edges`/`pre_edges`), proved bounds checks, `Package::dyn_gdigest` (when
  generic `dyn` slots exist), and (under LIR opt) reachable
  instance hashes. Replays chunks, header/type-need/symbol edges, wrappers, carriers, and held
  LIR records (`lir::hold`). Must stay byte-identical to `SC_NO_TU_CACHE=1`
  (`tests/cli/cli_test.spc`).
- **Workspace incremental image (`.ws_image`, `.ws_objs`, `.ws_dirty`):** `driver::ws_image`
  (`src/driver/ws_image.spc`) and `try_fast_package` (`src/driver/emit/ws_fast.spc`) snapshot workspace
  type/sig hashes, cross-module inline/prover/CTFE read sets, held LIR defs (including data
  alignment), and `.o` hashes so surgical native edits skip full workspace parsing/typecheck/emit
  while staying byte-identical to cold builds (`tests/cli/ws_image_test.spc`).
- **LIR optimizer cache (`.opt_cache/`):** caches per-job LIR optimization results keyed by body,
  referenced symbols/rodata, inlined callees, and `ocache::Reads` ([lir.md](lir.md)). Verify
  with `SC_OPT_CACHE_VERIFY=1` and `sh ci/gate.sh`.
