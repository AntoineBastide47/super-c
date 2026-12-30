# Strings, Opaque Types, and Layout Safety Across FFI

Ninety percent of FFI bugs come from two sneaky mismatches between a modern language and C:

1. Passing a non-NUL-terminated string slice to a C function that keeps reading until it finds a `0` byte (and prints half your heap).
2. Passing a struct whose fields the compiler reordered for tighter packing to a C function expecting declaration order.

Super-C gives you crisp, explicit tools to defeat both.

## `str` vs NUL-Terminated C Strings

Remember from Chapter 4: **`str` is a `{ ptr, len }` slice, NOT a NUL-terminated C string.** (Only string *literals* like `"hello"` happen to carry a trailing NUL.)

| What you want | Right way | Wrong way (buffer overread!) |
|---|---|---|
| Pass a `str` to `printf` | `"%.*s"`, `s.len() as i32`, `s.ptr()` | `"%s"`, `s.ptr()` |
| Pass a `str` to a C API expecting `const char*` | Materialize `let mut own = s.to_string();` then `own.cstr()` | `s.ptr()` directly |
| Wrap a C `const char*` returned by C | `unsafe str::from_cstr(p)` | Direct cast |
| Wrap a fixed C char buffer you own | `str::from_cbuf(buf)` (stops at NUL or end!) | `strlen` + raw slice |

```superc
extern "C" {
    fn strlen(s: *const char) usize;
}

fn c_length(view: str) usize {
    // `view` might be a sub-slice with NO trailing NUL!
    // Materialize a `String` and call `.cstr()` to guarantee a trailing '\0'.
    let mut owned = view.to_string();
    return unsafe strlen(owned.cstr());
}

pub fn main() i32 {
    let full = "hello world";
    let sub = full.slice(0, 5); // "hello", followed in memory by ' ' NOT '\0'!
    let n = c_length(sub);
    println("c_length(\"{}\") = {}", sub, n);
    assert_eq(n, 5usize);
    return 0;
}
```

If `c_length` had foolishly passed `sub.ptr() as *const char` straight to `strlen`, C would have walked right past `"hello"` and returned `11` instead of `5`!

## Opaque C Types (`type FILE;`)

Many C libraries return handles to structs whose internals are private (`FILE*`, `sqlite3*`, `SSL*`). Declare them as opaque types inside `extern "C"`:

```superc,no_run
extern "C" {
    type FILE;
    fn fopen(path: *const char, mode: *const char) *mut FILE;
    fn fclose(f: *mut FILE) i32;
}

pub fn touch_read(path: str) bool {
    let mut owned = path.to_string();
    let f = unsafe fopen(owned.cstr(), "r".ptr() as *const char);
    if f == null {
        return false;
    }
    let _ = unsafe fclose(f);
    return true;
}
# pub fn main() i32 { return 0; }
```

Because `FILE` is opaque, Super-C lets you hold `*mut FILE` pointers safely while forbidding you from taking `sizeof(FILE)` or dereferencing it by value.

## Struct Layout Across FFI (`@ordered`)

By default, Super-C is free to **reorder** a regular struct's fields to eliminate wasted alignment padding (just like Rust's `repr(Rust)`). That makes your pure Super-C structs smaller and faster, *but* a C function expects fields in **exact declaration order**.

Whenever a struct crosses an `extern "C"` boundary (or matches a wire/hardware layout), mark it **`@ordered`**:

```superc
@ordered
struct CPoint {
    pub x: i32,
    pub y: i32,
    pub tag: u8,
}

static_assert(sizeof(CPoint) == 12, "C ABI layout with trailing padding");

pub fn main() i32 {
    let p = CPoint { x: 3, y: 4, tag: 1 };
    println("CPoint({}, {}, tag={}) size={}", p.x, p.y, p.tag, sizeof(CPoint));
    return 0;
}
```

Even better: if you declare a C header struct directly inside `extern "C" "foo.h" { struct Foo { ... } }`, Super-C verifies its field offsets and size against the real C header!

## One Last Rule: `char` Is Unsigned Everywhere

In C, whether plain `char` is signed or unsigned depends on the CPU architecture (signed on x86-64, unsigned on ARM Linux), a notorious source of portability bugs. In Super-C, **`char` is always unsigned `0..=255` on every target** (`-funsigned-char`), so `200 as char as i32` is `200` on macOS, Linux, Windows, and WebAssembly alike.

## Summary

- `str` is not NUL-terminated; call `String::cstr()` before passing text to `const char*` C APIs, and `unsafe str::from_cstr(p)` or `str::from_cbuf(buf)` on the way back.
- Declare opaque C handles with `type Handle;` inside `extern "C"`.
- Mark C-ABI structs `@ordered` so field layout matches C's declaration order verbatim.
