---
name: super-c-language
description: "Super-C language syntax, types, generics, ownership, proofs, inference, SIMD, attributes, and style for .spc files."
allowed-tools: Bash Read
---

# Super-C Language

Statically-typed systems language compiling to native code (or C11 via `--emit-c`). Source files
are `.spc`; format with `super-c fmt` (width 120, 4-space indent). Not Rust-compatible: check
[syntax-cheatsheet.md](references/syntax-cheatsheet.md) before writing `.spc` from scratch.

## Agent checklist

- Preserve mutability, ownership, and borrow rules; check type/syntax references before adding patterns.
- Use `@platform` / `@arch` for target selection and keep generated C portable.
- Format changed `.spc` files with `super-c fmt`.

## Reference files

Read only the file the task needs:

- [syntax-cheatsheet.md](references/syntax-cheatsheet.md): Rust habits vs Super-C forms quick table.
- [basics.md](references/basics.md): bindings, mutability, functions, constant-time (`Secret`, `@constant_time`), structs, methods, enums, pattern matching.
- [contracts-and-specs.md](references/contracts-and-specs.md): contracts (`requires`/`ensures`/`decreases`/`panics if`), `@prove_exhaustive`, ghost code (`spec fn`, `lemma`, `calc`, `int`/`nat`), specs (`forall`/`old`/`Seq`), struct invariants.
- [types.md](references/types.md): scalars, literals, struct layout, pointers/refs, enums, pattern types, tuples, unions, aliases.
- [generics-and-interfaces.md](references/generics-and-interfaces.md): generics, const generics, keyed/blanket extends, operators, closures, fn types, interfaces, `@derive`, `dyn`.
- [ownership.md](references/ownership.md): RAII, moves, references, borrowing, `unsafe`.
- [heap-proofs.md](references/heap-proofs.md): proved heap ownership (`owns`, memory invariants, `@counter`, `pre_of`, static invariants).
- [operations.md](references/operations.md): integer, float, conversion, pointer, atomic, and control semantics.
- [inference.md](references/inference.md): local inference, literals, conversions, joins, generic/const inference, closures, overloads.
- [slices-and-arrays.md](references/slices-and-arrays.md): `[]T`/`[]mut T` views and `[T; N]` arrays.
- [modules.md](references/modules.md): imports, directory modules, visibility (`pub(module)`, `pub(package)`).
- [compile-time.md](references/compile-time.md): `const fn`, CTFE, build constants, `@platform`, `@arch`, `@when`.
- [attributes.md](references/attributes.md): attribute table, branch hints, `@unsafe`, module-level `asm`.
- [simd.md](references/simd.md): `Simd<T, N>`, `Mask<N>`, lane/mask/math/matrix ops, `@target_feature`, `detect::dispatch`.
- [style.md](references/style.md): naming, layout, methods, formatting, buffer loops, imports, platform code.
- [std-and-interop.md](references/std-and-interop.md): std highlights and pointers to FFI, testing, and concurrency skills.
