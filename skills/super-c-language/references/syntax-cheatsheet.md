# Super-C Syntax Cheatsheet (Rust Habits vs Super-C Forms)

Super-C is not Rust-compatible. Write the Super-C form directly:

| Rust habit | Super-C form |
|---|---|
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
