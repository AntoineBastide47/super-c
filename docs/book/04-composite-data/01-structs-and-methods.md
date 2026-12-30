# 4.1 Structs, Layout, and extend Methods

Primitives are great until you need to represent something more interesting than a lonely `i64`, like a spacecraft, an HTTP header, or a mildly suspicious dungeon goblin. That is where `struct` and `extend` come in.

## Defining Structs and Methods

A `struct` declares fields (private to the file by default; mark `pub` to expose them). Methods live in an `extend` block right below:

```superc
struct Rect {
    pub width: f64,
    pub height: f64,
}

extend Rect {
    pub fn square(side: f64) Rect {
        return Rect { width: side, height: side };
    }

    pub fn area(self: &Self) f64 {
        return self.width * self.height;
    }

    pub fn scale(self: &mut Self, factor: f64) {
        self.width *= factor;
        self.height *= factor;
    }
}

pub fn main() i32 {
    let mut r = Rect::square(5.0);
    println("Before: area = {}", r.area());
    r.scale(2.0);
    println("After:  area = {}", r.area());
    return 0;
}
```

Notice the three method receiver forms:

- **Associated function** (no `self` parameter): called with `Rect::square(5.0)`.
- **Read-only method** (`self: &Self` or `self: &Rect`): borrows immutably; callable on both `let` and `let mut`.
- **Mutating method** (`self: &mut Self`): borrows mutably; requires a `mut` binding.
- **Consuming method** (`self: Self`): takes ownership by value.

## Struct Update Syntax (`..base`) and Zero-Fill Defaults

Want to copy most fields from an existing struct and override one? End the literal with `..base`:

```superc
struct Config {
    pub host: str<'static>,
    pub port: u16,
    pub tls: bool,
}

pub fn main() i32 {
    let defaults = Config { host: "localhost", port: 8080, tls: false };
    let prod = Config { port: 443, tls: true, ..defaults };

    println("{}:{} tls={}", prod.host, prod.port, prod.tls);
    return 0;
}
```

For structs whose omitted fields are visible and valid as zero bytes (scalars, arrays, `str`, `String`, `Vector`), omitting a field zero-fills it automatically, while omitting a field that *cannot* be zero (like a `&T` or `Box<T>`) is a compile-time error.

## Automatic Field Reordering vs `@ordered`

In C, declaring `{ u8 a; u64 b; u8 c; }` wastes 14 bytes of padding unless you manually sort fields by alignment. Super-C **automatically packs fields to minimize padding** by default! If you ever need exact C-style declaration order (for binary protocols, hardware registers, or FFI), add `@ordered` (and `@packed` or `@align(N)` when needed):

```superc
struct PackedByCompiler {
    pub a: u8,
    pub b: u64,
    pub c: u8,
}

@ordered
struct DeclaredOrder {
    pub a: u8,
    pub b: u64,
    pub c: u8,
}

pub fn main() i32 {
    println("Compiler-reordered size: {} bytes", sizeof(PackedByCompiler));
    println("@ordered size:           {} bytes", sizeof(DeclaredOrder));
    return 0;
}
```

`PackedByCompiler` is 16 bytes; `DeclaredOrder` is 24 bytes: same fields, 33% less memory for free.

## Break It on Purpose

Calling a `&mut Self` method on an immutable binding fails at compile time:

```superc,compile_fail
struct Counter { pub n: i32 }
extend Counter {
    fn inc(self: &mut Self) { self.n += 1; }
}

pub fn main() i32 {
    let c = Counter { n: 0 };
    c.inc();
    return 0;
}
```

## Summary

- Group data in `struct` and methods in `extend Type { ... }`; fields are file-private unless marked `pub`.
- Use `..base` to build updated copies of structs.
- Super-C reorders struct fields to eliminate wasted padding automatically; add `@ordered` when exact memory layout order matters.
