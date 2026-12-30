# Leak Detection

Every compiled binary links the built-in leak tracker (`std/rt/base.spc`):

```sh
SC_LEAK_CHECK=1 ./app           # report leaks at exit with allocation site
SC_LEAK_CHECK=fatal ./app       # report + exit 23 on leaks (CI gate)
```

The emitter routes extern `malloc`/`calloc`/`realloc`/`free` through `sc_lk_*`
(`Mangler::tracked_alloc`), and `Global` calls `sc_lk_free_sized` (verifying that a free names
no more bytes than the block holds) plus `sc_lk_aligned_alloc`/`sc_lk_aligned_free` for
over-aligned blocks. The native slab allocator stays on under the tracker, and a tracked block
returns to its slab only when it leaves the freed history. It detects:
- Allocations surviving to exit.
- **Double frees** with both allocation and free stacks (bounded retired-address history).
- **Use-after-free** on `realloc` of a freed pointer.
- Works on every platform, including Apple Silicon.

## CI Integration

```sh
SC_LEAK_CHECK=fatal super-c test --quiet
```

`cli::run_with` sets `SC_LEAK_CHECK=fatal` on every subprocess a harness helper spawns unless
overridden (`run_bin_env`, `compile_flags_env`, `compile_and_run_env`). Only leaks in the test
process itself require the outer gate.

## Lint-Based Leak Detection (`missing-free`)

```sh
super-c lint
```

`missing-free` (error-level by default) flags non-generic unions with an owning field (excluding
pointers, references, and bare type parameters) and no `Free` conformance
(`tc_lint_missing_free` in `src/typechecker/typechecker/decls.spc`). General runtime leaks are caught
by `SC_LEAK_CHECK`; tests that intentionally leak call `forget(..)`.

A lint test importing sibling fixture files must run from the fixture root
(`cli::superc_env_in(root, ..)`), or use a prelude-loaded ffi module such as `stdio`.
