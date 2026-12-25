# Super-C

Super-C is a small, statically typed systems language that compiles to native code and to readable
C11.

The compiler builds native binaries and WebAssembly modules with its own x86-64, AArch64, and
wasm32 code generators and its own Mach-O, ELF, PE/COFF, and wasm linkers. No external C compiler
or linker is required. Pass `--emit-c` to emit portable C11 instead. The compiler is written in
Super-C and bootstraps itself to a byte-identical two-generation fixpoint.

## Highlights

| Area | Capabilities |
| --- | --- |
| **Memory safety without GC** | Ownership, borrow checker, deterministic `Free` and `defer`, and a built-in leak and double-free checker (`SC_LEAK_CHECK`) |
| **Formal verification & crypto** | Kernel-checked `requires`/`ensures`/`invariant` contracts, constant-time `Secret<T>` barriers, and proved `std::crypto` primitives |
| **Concurrency & parallelism** | M:N work-stealing coroutines (`launch`), multi-channel `select`, `parallel for`, async I/O, and compile-time `Send`/`Sync` checks |
| **Portable SIMD & math** | Bit-exact `Simd<T, N>` vectors, 3 vector math accuracy tiers, runtime AVX2/AVX-512 dispatch, and SME matrix multiply |
| **Zero-wrapper C FFI** | Direct `extern "C" "header.h"` calls, compile-time header layout verification, and `super-c bindgen` |
| **Batteries-included toolchain** | `build`, `test`, `bench`, `fmt`, `lint`, `doc`, `lsp`, `hotspot`, `audit`, `api`, and `vendor` in one binary |

## Installation

**macOS (Apple Silicon) and Linux (x86-64):** install the latest release into `~/.super-c` and add
`~/.super-c/bin` to your `PATH` (zsh and bash):

```sh
curl -fsSL https://raw.githubusercontent.com/AntoineBastide47/super-c/main/install.sh | sh
```

**Windows (x86-64):** download `super-c-windows-x86_64.zip` from
[GitHub Releases](https://github.com/AntoineBastide47/super-c/releases), extract it, and add the
`super-c-windows-x86_64` directory to your `PATH`.

**WebAssembly (WASI):** each release ships `super-c-wasm32-wasip1.tar.gz`. Pass the current
directory, the unpacked directory `D`, and `D/super-c.wasm` as `argv[0]` so the module locates
`std/`:

```sh
wasmtime run --dir=. --dir="$D" --argv0 "$D/super-c.wasm" "$D/super-c.wasm" lint app.spc
```

Super-C reads target C headers for `extern "C"` blocks and links against the target C library
(system libc on Linux, Xcode/CLT SDK on macOS and iOS, mingw-w64 on Windows, NDK on Android,
wasi-sdk on wasm); pass `--sysroot=DIR` to override that tree. The binary locates `std/` and `ffi/`
beside itself or up to two directories above; set `SC_STD_DIR` if you move the binary away from
them.

## Quick Start

```sh
# Create and run a new project
super-c new hello && cd hello && super-c run

# Build a single file natively, or emit readable C11
super-c build app.spc -o app
super-c build --emit-c app.spc

# Test, format, and lint (including doc comments and intra-doc links)
super-c test
super-c fmt
super-c lint --docs

# Generate static HTML docs (guides + API), client-side search, and llms.txt in build/doc/
super-c doc std --std --guides=docs --llms-txt
```

## A Taste of Super-C

### Ownership, structs, and pattern matching

```superc
enum Shape {
    Circle(i32),
    Rect { w: i32, h: i32 },
}

struct Canvas {
    shapes: Vector<Shape>,
}

extend Canvas {
    fn new() Canvas {
        return Canvas { shapes: Vector::<Shape>::new() };
    }

    fn add(self: &mut Canvas, s: Shape) {
        self.shapes.push(s);
    }

    fn total_area(self: &Canvas) i32 {
        let mut sum = 0;
        for i in 0..self.shapes.len() {
            sum += switch self.shapes[i] {
                Shape::Circle(r) => r * r * 3,
                Shape::Rect { w, h } => w * h,
            };
        }
        return sum;
    }
}

fn main() i32 {
    let mut canvas = Canvas::new();
    canvas.add(Shape::Circle(2));
    canvas.add(Shape::Rect { w: 4, h: 5 });

    let area = canvas.total_area();
    assert_eq(area, 32);
    println("area = {:>4}", area);
    return 0;
} // `canvas` and its `Vector` free automatically at scope exit
```

### Portable SIMD and bit-exact vector math

```superc
import std::simd;
import std::simd::math as vm;
import std::simd::math::fast as fast;

fn dot(a: []f32, b: []f32) f32 {
    let mut acc = f32x4::splat(0.0);
    let n = a.len() - a.len() % 4;
    let mut i = 0usize;
    while i < n {
        acc = simd::load::<f32, 4>(a, i).fma(simd::load::<f32, 4>(b, i), acc);
        i += 4;
    }
    let mut s = simd::reduce_add_ordered(acc);
    for j in n..a.len() { s += a[j] * b[j]; }
    return s;
}

fn main() i32 {
    let a: [f32; 6] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
    let b: [f32; 6] = [1.0, 1.0, 1.0, 1.0, 1.0, 1.0];
    assert_eq(dot(a, b), 21.0);

    let v: f32x4 = [0.0, 1.0, 2.0, 3.0];
    let e = vm::exp(v);                          // precise: <= 1 ULP
    let f = fast::exp(v);                        // fast: <= 2^-11 relative error
    let m = v.greater_than(f32x4::splat(1.5));   // Mask<4>: lanes 2 and 3
    assert(e[1] > 2.718 && e[1] < 2.719);
    assert(f[1] > 2.71 && f[1] < 2.73);
    assert_eq(m.count(), 2);
    return 0;
}
```

## Compiler Pipeline

```text
Super-C source (.spc)
  -> lexer & parser       (UTF-8 tokens -> AST; LL grammar, no backtracking)
  -> platform filter      (@platform, @arch, and @when gating)
  -> resolver & HIR       (name resolution; lowers launch, select, and parallel for)
  -> typechecker          (types, generics, compile-time evaluation, generative structs)
  -> borrowck & drops     (Core IR lowering, move/loan checks, deterministic drop elaboration)
  -> prover & checks      (kernel-checked contracts, recursion, always-panics, lints)
  -> Core IR passes       (monomorphization, inlining, bounds-check elimination, heap-to-stack)
  -> LIR & ct check       (SSA optimization, vectorization, Secret<T> constant-time check)
  -> codegen & linkers    (x86-64, AArch64, wasm32 objects -> Mach-O, ELF, PE/COFF, wasm)
  -> native binary or WebAssembly module

  --emit-c (in place of native objects):
  -> C11 emitter          (portable C11 with target SIMD intrinsics and layout assertions)
```

## Documentation

| Document | Contents |
| --- | --- |
| [User Guide Index](docs/guide/README.md) | Overview and reading order for the Super-C guides |
| [Language Tour](docs/guide/language-tour.md) | Syntax, types, ownership, proofs, FFI, attributes, and CTFE |
| [Standard Library & Concurrency](docs/guide/stdlib-and-concurrency.md) | Collections, `std::crypto`, `Simd<T, N>`, `launch`, channels, and async I/O |
| [CLI & Build System](docs/guide/cli-and-build.md) | `build.toml`, profiles, targets, CPU features, testing, and tooling |
| [Environment Variables](docs/guide/env-vars.md) | Toolchain, cache, compiler-debug, LSP, and runtime variables |
| [Architecture Decision Records](docs/adr/README.md) | Cross-cutting compiler and `std` design records (ADR 0001–0006) |
| [Compiler API & SDK](docs/compiler-api/README.md) | Native SDK (`src/api/`), C ABI (`libsuperc.h`), and `tool-server` protocol |
| [VS Code Extension](editors/vscode/README.md) | Editor setup and settings for `super-c lsp` |

Generate local HTML, Markdown, and `llms.txt` documentation (guides, ADRs, and `std` API):

```sh
super-c doc std --std --guides=docs --markdown --llms-txt -o build/doc
```

## Status & Roadmap

Super-C is self-hosting with a byte-identical two-generation bootstrap fixpoint, native x86-64,
AArch64, and wasm32 backends, a C11 backend, 4,200+ automated tests (run under
`SC_LEAK_CHECK=fatal`), and formally verified `std::crypto` primitives.

Next priorities:

1. **Concurrency benchmarks:** benchmark the coroutine and parallel runtime against Go, Rust, and
   C, and close performance gaps.
2. **Self-contained standard library:** replace C-backed file and console I/O with direct Super-C
   platform implementations.
