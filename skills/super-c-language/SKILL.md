---
name: super-c-language
description: "Covers the Super-C language syntax, semantics, and style conventions: types, ownership, generics, closures, interfaces, FFI, testing, const-eval, and the canonical formatting and naming rules. Use when writing, reviewing, or explaining Super-C source files (.spc)."
allowed-tools: Bash Read
---

# Super-C Language

## Agent checklist

- Preserve binding mutability, ownership, and borrow rules.
- Check syntax and semantics in the type references before adding patterns.
- Use `@platform` for target selection and keep generated C portable.
- Format changed `.spc` files with `super-c fmt`.

Super-C is a statically-typed systems language compiling to native code (and readable C11 with
`--emit-c`). Source files use `.spc`; the canonical formatter is `super-c fmt` (Wadler, width
120, 4-space indent).

## Rust Habits and the Super-C Form

Super-C is not Rust-compatible. Write the Super-C form from the start:

| Rust habit | Super-C form |
|------------|--------------|
| `fn f(x: i32) -> i32` | `fn f(x: i32) i32` |
| `fn f() -> (A, B)`, `return (a, b)` | `fn f() (A, B)`, `return a, b;`, `let (a, b) = f();` |
| `trait Shape { .. }` | `interface Shape { .. }` |
| `impl Shape for Circle { .. }` | `extend Circle as Shape { .. }` (not `extend Circle: Shape`) |
| `impl Circle { .. }` | `extend Circle { .. }` |
| `#[derive(Clone, Eq)]`, empty `impl I for T {}` | `@derive(Clone, Eq)` on the declaration; never an empty `extend T as I {}` |
| `#[test]`, `#[inline]` | `@test`, `@inline` |
| `match x { .. }` | `switch x { .. }`, as a statement or value |
| `[4]i32` | `[i32; 4]` |
| `&[T]`, `&mut [T]` | `[]T`, `[]mut T` |
| `a.len()`, `a.as_slice()` on `[T; N]` | length is `N`; pass `a` directly where `[]T` is expected (`sum(a)`) |
| `v.as_slice()` on `Vector` | `&v` converts to `[]T` at a call (`sum(&v)`) |
| `for x in xs.iter() { .. *x .. }` | `for x in xs { .. x .. }`: each element by value |
| `&str`, `s.as_bytes()` | `str` (view, passed by value), `s.byte_at(i)`, `s.bytes()` |
| `String::from("x")` | `String::from_str("x")` |
| `Vec<T>`, `vec![..]` | `Vector<T>`, `Vector::<T>::new()` and `push` (no macros) |
| `println!("{}", x)` | `println("{}", x)` |
| `use a::b;`, `mod m;` | `import a::b;`, `import a::b as c;`, `import a as *;`; a file is a module |
| `static X: T = v;` | `const X: T = v;`; `static mut X: T = v;` for mutable globals (`unsafe`) |
| `let y = x as i64;` (lossless widening) | `let y: i64 = x;` (lint rejects unnecessary cast) |
| `let h = thread::spawn(..)` | `launch || { .. };` (statement, no handle) |

## Reference files

Read only the file the task needs:

- [basics.md](references/basics.md): bindings, mutability, functions, contracts, ghost code and specs (`forall`, `old`, `Seq`), constant-time code (`Secret`, `@constant_time`), structs, enums, pattern matching.
- [types.md](references/types.md): full type system (scalars, structs, enums, pattern types, generics, interfaces, `@derive`, closures, `dyn`, tuples, unions, aliases).
- [ownership.md](references/ownership.md): ownership and RAII, references and borrowing, `unsafe`.
- [heap-proofs.md](references/heap-proofs.md): proved heap ownership (`owns`, memory invariants, `@counter` counted shares, `pre_of` handoffs, static invariants).
- [operations.md](references/operations.md): normative semantics of integer, float, conversion, pointer, atomic, and control operations.
- [inference.md](references/inference.md): local type inference, literal defaults, safe conversions, branch joins, generic/const inference, closures, overloads.
- [slices-and-arrays.md](references/slices-and-arrays.md): `[]T` / `[]mut T` views and `[T; N]` arrays.
- [modules.md](references/modules.md): import forms, directory modules, visibility (`pub(module)`, `pub(package)`).
- [compile-time.md](references/compile-time.md): `const fn`, compile-time evaluation, build constants, `@platform`, `@arch`, `@when`.
- [attributes.md](references/attributes.md): attribute table, branch hints, `@unsafe` placement, module-level assembly.
- [simd.md](references/simd.md): `Simd<T, N>`, `Mask<N>`, lane/mask/math/matrix ops, `@target_feature`, `detect::dispatch`, architecture modules.
- [style.md](references/style.md): naming, file layout, methods, formatting, buffer loops, imports, platform code.
- [std-and-interop.md](references/std-and-interop.md): standard library highlights and pointers to FFI, testing, and concurrency skills.
