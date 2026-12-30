# extern "C", Headers, and @link

Super-C was born in C's neighborhood, speaks C's calling convention natively, and refuses to make you write a glue crate, a `build.rs` script, and a prayer just to call `cos(x)` or `zlib`.

Calling a C function in Super-C takes three lines, with **zero wrapper overhead and zero name mangling**.

## Calling Standard C Functions

Because Super-C auto-includes the C standard library headers (and links libc on native targets), you can bind any standard C symbol directly in an `extern "C"` block:

```superc
extern "C" {
    fn abs(x: i32) i32;
    fn strlen(s: *const char) usize;
}

pub fn main() i32 {
    let a = unsafe abs(-42);
    let len = unsafe strlen("super-c".ptr() as *const char);
    println("abs(-42) = {}, strlen(\"super-c\") = {}", a, len);
    assert_eq(a, 42);
    assert_eq(len, 7usize);
    return 0;
}
```

Notice two crucial details:

1. **Every `extern "C"` call requires `unsafe`** (unless you explicitly attest it is safe with `@unsafe(safe)`). That keeps FFI boundaries visible to both humans and `super-c audit`.
2. **String literals are NUL-terminated** in Super-C, so `"super-c".ptr() as *const char` is a valid C string! (Non-literal `str` slices are **not** NUL-terminated; we'll cover the safe way to pass them in the next section.)

## Binding Headers and Linking Libraries (`@link`)

When you call into a system or third-party C library, name its header on the `extern "C"` block and attach `@link(...)` **once** on the binding module:

```superc,no_run
@link("m")
extern "C" "math.h" {
    fn hypot(x: f64, y: f64) f64;
}

pub fn distance(dx: f64, dy: f64) f64 {
    return unsafe hypot(dx, dy);
}
# pub fn main() i32 { return 0; }
```

Look how clean `@link` is:

- `@link("m")` passes `-lm` to the linker automatically (you only declare it once in your binding module; callers importing your module inherit the link requirement automatically!).
- `@link("-Lvendor/lib -lfoo")` passes custom library paths and flags.
- `extern "C" "dirent.h"` emits `#include <dirent.h>` under `--emit-c`; `extern "C" "./local.h"` emits `#include "local.h"`.

## Symbol Pinning (`@import` and `@export`)

What if the C library exports a hideous name like `legacy_v2_do_init_ex`, and you want to call it `init` in Super-C? Put `@import("exact_c_name")` on the `fn` inside the `extern "C"` block:

```superc,ignore
extern "C" "legacy.h" {
    @import("legacy_v2_do_init_ex")
    fn init(flags: u32) i32;
}
```

Going the other direction, exposing a Super-C function so C, Python `ctypes`, or Swift can call it? Tag it with `@export("exact_c_symbol")` (and remember: C cannot pass `Simd<T, N>` directly across the ABI, so stick to C scalars, pointers, and `@ordered` structs).

## The `ffi/` Directory Convention

Keep your codebase clean by placing raw `extern "C"` bindings in `ffi/<lib>.spc` (with `@link` and `@platform` gates) and writing safe, idiomatic Super-C wrappers in `src/`. That way `super-c audit` shows a tidy, auditable boundary instead of `extern` blocks sprinkled across forty files.

## Summary

- `extern "C"` binds directly to C symbols with zero wrappers and zero name mangling.
- Declare `@link("lib")` once on the binding module; every importer links it automatically.
- Use `unsafe` at `extern "C"` call sites, `@import("c_name")` to rename C symbols, and `@export("c_name")` to expose Super-C symbols to C.
