# Appendix C: Coming from C, C++, and Rust

Switching languages is 20% learning new concepts and 80% unlearning muscle memory. Here is your cheat sheet for translating your brain's autopilot straight into idiomatic Super-C.

## Coming from C and C++

| C / C++ Habit | Super-C Equivalent | Why it's better |
|---|---|---|
| `#include "foo.h"` + header guards | `import mypkg::foo;` | Real module graph, cached `.tu_cache`, zero duplicate header parsing |
| `#ifdef _WIN32` | `@platform(windows)` or `if PLATFORM == Platform::Windows` | Syntax-checked even in untaken branches; zero macro soup |
| `NULL` / `nullptr` | `Option<T>` (`Some(v)` / `None`) | Safe code has no null pointers; raw `*mut T` uses `null` inside `unsafe` |
| `malloc` / `free` / `std::unique_ptr` | RAII owning values (`Vector`, `String`, `Box`) + `Free::free` | Deterministic LIFO drops, built-in `SC_LEAK_CHECK=fatal`, proved `Allocator::owns` |
| `char*` strings | `str` (non-NUL `{ptr, len}` view) & `String` (`.cstr()` for C) | O(1) `.len()`, zero buffer overreads, zero accidental copies |
| `struct Foo` layout | Reordered by default; add `@ordered` for C ABI | Smaller structs by default, explicit C compatibility when needed |
| `const` pointers + `restrict` | `&T` (shared) and `&mut T` (exclusive, non-aliasing) | Compiler-checked aliasing freedom + zero data races |
| `std::vector<T>` / `std::unordered_map` | `Vector<T, A>` / `Map<K, V, A>` (allocator-parameterized!) | Swap `Global` for `alloc::Stack` or `alloc::Arena` effortlessly |
| `assert(...)` / UBSan / Valgrind | `requires`/`ensures`/`invariant` + `SC_LEAK_CHECK=fatal` | Mathematical compile-time proofs with zero runtime cost |
| CMake + clang + clang-format + clang-tidy + perf | `build.toml` + `super-c build / test / fmt / lint / hotspot / inspect` | One zero-dependency binary |

## Coming from Rust

Super-C shares Rust's love for RAII ownership, exclusive `&mut` borrowing, and zero-cost abstractions, **but it is NOT Rust syntax!** Watch out for these ten muscle-memory traps:

| Rust Habit | Super-C Form | Watch out! |
|---|---|---|
| `fn f(x: i32) -> i32 { x + 1 }` | `fn f(x: i32) i32 { return x + 1; }` | **No `->`** in `fn` signatures; **explicit `return expr;`** in function bodies! |
| `match x { ... }` | `switch x { ... }` | Keyword is `switch`, not `match` |
| `trait Foo` / `impl Foo for T` | `interface Foo` / `extend T as Foo` | Inherent methods use `extend T { ... }` |
| `impl Drop for T { fn drop(&mut self) }` | `extend T as Free { pub fn free(self: &mut Self) }` | Receiver is explicit `self: &Self` / `self: &mut Self` / `self: Self` |
| `&[T]` / `&mut [T]` / `&str` | `[]T` / `[]mut T` / `str` | Slices and `str` are already borrowed fat views (`str<'a>` when naming lifetimes) |
| `Vec<T>` / `HashMap<K, V>` | `Vector<T>` / `Map<K, V>` (both in prelude!) | Allocator defaults to `Global` (`Vector<T, alloc::Stack>` to swap) |
| `println!("{}", x)` / `vec![1, 2]` | `println("{}", x)` (no `!`!) | No macro `!` bang; reflection + `inline for` replace proc macros |
| `#[derive(Debug, Clone)]` | `@derive(Copy, Clone, Eq, Format)` | Attributes start with `@`, not `#[...]` |
| `char` (4-byte Unicode scalar) | `char` is **1-byte unsigned ASCII** (`0..=255`) | Use UTF-8 `str` / `String` for Unicode text |
| `async fn` + `.await` + Tokio | `launch \|\| { ... };` | Stackful M:N coroutines: zero function coloring, automatic teardown on exit, built-in `select`, `TaskGroup`, `parallel for` |
| `unsafe` trusted by humans | `Global::owns`, `@counter`, `@constant_time` | Heap safety and constant-time crypto are verified even across `unsafe` and `-O3`! |
