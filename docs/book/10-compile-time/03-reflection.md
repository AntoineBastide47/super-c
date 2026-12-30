# Compile-Time Reflection and Generative Types

Every language eventually faces the *boilerplate crisis*: JSON serialization, CLI flag parsing, database schema mapping, builder structs, debug printers. Some languages punt to slow runtime reflection. Others invent a second, cryptic macro language that makes IDE autocomplete cry.

Super-C's answer is **compile-time reflection (`Reflect::`) + `inline for`**. You write normal, statically typed Super-C code that inspects types, fields, variants, and custom attributes at compile time, and the compiler unrolls it into plain, zero-overhead native code.

## Inspecting Types and Fields with `Reflect::`

`Reflect::type_info::<T>()` returns compile-time metadata about any type (its name, qualified name, size, alignment, fields, variants, and custom attributes). Pair it with `inline for` over `Reflect::fields(&val)` to iterate over a struct's fields with full static typing per field:

```superc
struct User {
    pub id: u64,
    pub name: str<'static>,
    pub active: bool,
}

fn dump_layout<T>(val: &T) {
    let info = Reflect::type_info::<T>();
    println("{} ({} bytes):", info.name, info.size);
    inline for f in Reflect::fields(val) {
        println("  field '{}' (offset {}, {} bytes)", f.name, f.offset, f.size);
    }
}

pub fn main() i32 {
    let u = User { id: 7, name: "Ada", active: true };
    dump_layout(&u);
    return 0;
}
```

Pause and appreciate what just happened. That `inline for` loop is **unrolled completely at compile time**! Zero runtime reflection tables. Zero dynamic boxing.

In an optimizing build (`-O2`), Super-C goes even further. Because `info.name`, `info.size`, `f.name`, `f.offset`, and `f.size` are all compile-time constants, constant print folding evaluates all four `println` format strings at compile time with zero runtime formatting and zero stack print buffer. Then **adjacent constant print coalescing** merges the four consecutive `stdout` writes inside the basic block into a **single** write of the pre-formatted 124-byte string. Run `super-c inspect --asm --fn=main -O2` on the program above and `main` compiles to just 9 instructions on AArch64:

```asm
main:
  0000:  stp x29, x30, [sp, #-16]!
  0004:  mov x29, sp
  0008:  adrp x0, #0  ; .str.a5b81a0d6eac5a9e.125
  000c:  add x0, x0, #0  ; .str.a5b81a0d6eac5a9e.125
  0010:  mov x1, #124
  0014:  bl #0  ; sugar_write_out
  0018:  mov w0, #0
  001c:  ldp x29, x30, [sp], #16
  0020:  ret
```

The entire `dump_layout(&u)` call (header plus all three fields) became one `sugar_write_out` call over a single static `.asciz` constant. That scales directly to large structs: a 100-field struct still emits one write call instead of 101, while keeping coalescing basic-block-local and strictly respecting output-stream boundaries (`stdout` vs. `stderr`), intervening calls, memory accesses, or potentially trapping operations, and a 4 KiB per-constant cap.

## Custom Attributes (`@attribute`)

Want to attach your own typed metadata to structs, fields, or functions (like `@Route(method = "GET", path = "/health")` or `@Column(name = "user_id")`)? Declare an `@attribute` schema! It is a normal Super-C struct checked by the type checker:

```superc
@attribute(targets = [Field])
struct Column {
    pub name: str<'static>,
    pub skip: bool,
}

struct Account {
    @Column(name = "acct_id", skip = false)
    pub id: u64,
    @Column(name = "email_addr", skip = false)
    pub email: str<'static>,
    @Column(name = "internal_cache", skip = true)
    pub cache_hits: u32,
}

fn print_columns<T>(sample: &T) {
    inline for f in Reflect::fields(sample) {
        if f.has_attr::<Column>() {
            let col = f.attr::<Column>().unwrap();
            if !col.skip {
                println("field '{}' -> SQL column '{}'", f.name, col.name);
            }
        }
    }
}

pub fn main() i32 {
    let a = Account { id: 1, email: "ada@example.org", cache_hits: 0 };
    print_columns(&a);
    return 0;
}
```

Because `@Column` is a real struct, misspelling `@Column(nam = "x")` or passing an integer where `str` is expected is a **compile error**, and your LSP even autocompletes the attribute's field names!

## Reflection-Powered Default Interface Methods (How `Eq` and `Hash` Work)

Ever wondered how `@derive(Eq, Hash)` (or an empty `extend MyType as Eq {}`) works in Super-C without any compiler-baked derive macro? The standard library implements `Eq::eq`, `Ord::cmp`, `Hash::hash_into`, and `Clone::clone` as ordinary **default interface methods** backed by `Reflect::`!

You can use the exact same pattern for your own interfaces. Here is a `Same` interface (modeled directly on `std`'s `Eq`) that walks struct fields in lockstep via `Reflect::fields(a, b)` and enum payloads via `Reflect::variants(a, b)` + `Reflect::payloads(v)`:

```superc
interface Same {
    fn same(self: &Self, other: &Self) bool {
        if Reflect::type_info::<Self>().kind == TypeTag::Enum {
            let mut ok = true;
            inline for v in Reflect::variants(self, other) {
                if v.is_active {
                    if !v.other_active {
                        ok = false;
                    } else {
                        inline for p in Reflect::payloads(v) {
                            if !same_field(&p.value, &p.other) {
                                ok = false;
                            }
                        }
                    }
                }
            }
            return ok;
        }
        inline for f in Reflect::fields(self, other) {
            if !same_field(&f.value, &f.other) {
                return false;
            }
        }
        return true;
    }
}

fn same_field<V: Same>(x: &V, y: &V) bool {
    return x.same(y);
}

extend i64 as Same {
    pub fn same(self: &i64, other: &i64) bool {
        return *self == *other;
    }
}

struct Point {
    pub x: i64,
    pub y: i64,
}

enum Shape {
    Circle(i64),
    Rect(i64, i64),
}

// Empty conformances inherit the compile-time reflection default!
extend Point as Same {}
extend Shape as Same {}

pub fn main() i32 {
    let a = Point { x: 3, y: 4 };
    let b = Point { x: 3, y: 4 };
    let c = Point { x: 3, y: 5 };
    println("Point a==b: {}, a==c: {}", a.same(&b), a.same(&c));

    let s1 = Shape::Rect(10, 20);
    let s2 = Shape::Rect(10, 20);
    let s3 = Shape::Circle(10);
    println("Shape s1==s2: {}, s1==s3: {}", s1.same(&s2), s1.same(&s3));
    return 0;
}
```

Look closely at two tricks the standard library uses right alongside this pattern:

- **Compile-time branch pruning:** For `Point`, `Reflect::type_info::<Point>().kind == TypeTag::Enum` evaluates to `false` at compile time, so the enum branch disappears completely and `Point::same` compiles down to `self.x == other.x && self.y == other.y`.
- **Compile-time coherence guards:** `std`'s `Hash::hash_into` default method adds `static_assert(Reflect::type_info::<Self>().method("eq").is_none(), "a type that defines its own 'eq' must define 'hash_into'");`. If a type overrides `Eq::eq` with custom semantics (say, case-insensitive strings) and forgets to override `Hash::hash_into`, the compiler rejects it at compile time instead of letting hash tables silently break!

## Generative Structs and `extend` Blocks

Now for the real magic trick. Inside a `struct` body (or an `extend` block), you can use `inline for f in Reflect::fields_of::<T>()` to **generate real struct fields and methods at compile time**!

Imagine a `Patch<T>` struct where every field of `T` automatically becomes `Option<f.type>`: a classic pattern for partial HTTP updates or config overrides, written once for *every struct in existence*:

```superc
struct Config {
    pub timeout_ms: u64,
    pub port: u16,
    pub workers: u32,
}

struct Patch<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}

pub fn main() i32 {
    let p = Patch::<Config> {
        timeout_ms: None,
        port: Some(9090u16),
        workers: Some(8u32),
    };
    println("port patch = {}, workers patch = {}", p.port.unwrap_or(80), p.workers.unwrap_or(1));
    return 0;
}
```

You didn't write a single proc-macro crate, didn't parse a token stream, and didn't add five seconds to compile time. `Patch<Config>` is a plain, statically checked struct whose fields are `timeout_ms: Option<u64>`, `port: Option<u16>`, and `workers: Option<u32>`.

## Cross-Module Discovery (`Reflect::annotated` & `Reflect::annotated_fns`)

Building a web router, CLI command registry, or plugin table? `Reflect::annotated::<MyAttr>()` discovers every top-level item carrying `@MyAttr` across all loaded modules at compile time, and `Reflect::annotated_fns::<MyAttr, fn(...)>()` collects typed function pointers to every matching annotated function, eliminating manual registration lists that developers always forget to update.

## Summary

- `Reflect::type_info::<T>()`, `Reflect::fields(&v)`, `Reflect::fields(&a, &b)`, `Reflect::variants(&a, &b)`, and `Reflect::fields_of::<T>()` expose complete compile-time metadata.
- `inline for` unrolls field and variant loops into zero-overhead, statically typed code, and constant print folding + adjacent constant print coalescing collapse consecutive compile-time prints into a single write call.
- Default interface methods (like `Eq`, `Ord`, and `Hash`) use reflection + `static_assert` so types opt in with empty `extend` blocks or `@derive(...)` with zero boilerplate.
- `@attribute(targets = [...])` defines typed custom annotations with full LSP autocomplete.
- Generative `struct` and `extend` blocks let you synthesize structs and methods directly from another type's fields, with no macro language required.
