---
name: super-c-ffi
description: "Super-C C interop: extern blocks, headers, opaque/header types, @link, ffi/ modules, str vs C strings, unsafe, and bindgen."
allowed-tools: Bash Read
---

# Super-C C FFI

`extern "C"` maps directly to C symbols with no wrapper or mangling.

## Agent checklist

- Confirm the C symbol, header, ownership, and NUL-termination contract (`str` is not NUL-terminated; use `String::cstr()`).
- Keep every extern call inside `unsafe` unless its `@unsafe(...)` lists `safe`.
- Declare `@link` once on the binding module, not every importer.
- Validate opaque (`type X;`) and header structs against the real C header; pass reordered Super-C structs directly in the `extern "C"` call or mark `@ordered`.

## Reference files

Read only the file the task needs:

- [bindings.md](references/bindings.md): basic/header bindings, C libraries, `@link`.
- [types.md](references/types.md): opaque types, `@layout`, `@value`, header types, field order, constants, C widths, macros, TLS, array pointers.
- [functions.md](references/functions.md): memory annotations, variadics, `str`/C strings, symbol pinning, `@unsafe(safe, const)`.
- [conventions.md](references/conventions.md): `ffi/` convention, common mistakes, attributes summary, `bindgen`, atomics, platform C pitfalls.
