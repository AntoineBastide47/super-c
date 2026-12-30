# 1.1 Installation and Toolchain

Every systems programming language makes the same grand promise on its homepage: *"Fast as C, safe as a padded room, and so ergonomic you'll weep tears of joy."* Most of them then ask you to install four package managers, two C++ compilers, a 14-gigabyte LLVM distribution, and a small goat before you can print `"hello"`.

Super-C takes a slightly more minimalist approach. The entire toolchain (native compiler, borrow checker, compile-time proof solver, linker, formatter, test runner, linter, hotspot analyzer, assembly inspector, documentation generator, and Language Server) lives inside **one single binary**: `super-c`. It is self-hosted, compiles itself to a byte-identical fixpoint, and depends only on `libc`.

If you are reading this online, you don't even have to install anything yet: every runnable snippet in this book has a **Run** button that compiles and executes Super-C right below the code block via WebAssembly, plus an **Edit** button to open it in the full browser playground. When you are ready to run it on real metal, here is how you get set up.

## Installing `super-c`

Grab the prebuilt release archive for your platform (`macos-arm64`, `linux-x86_64`, `linux-aarch64`, `windows-x86_64`, or `wasm32-wasip1`), unpack it, and put the binary on your `PATH`. Keep the bundled `std/` and `ffi/` directories right beside the `super-c` binary (or one or two parent directories up; the compiler checks those automatically, or you can point `SC_STD_DIR` at another copy).

```sh
super-c --version
```

If you cloned the source repository instead, you can verify or rebuild the compiler from source using an existing `super-c` binary:

```sh
./super-c release
```

## One Binary, Many Hats

Rather than scattering ten awkwardly named executables across `/usr/local/bin`, Super-C bundles the daily workflow into subcommands:

| Command | What it does |
|---|---|
| `super-c run` | Compiles and runs your project (or a single `.spc` file) |
| `super-c build` | Builds a native debug executable or library |
| `super-c release` | Builds an optimized, stripped release executable or library |
| `super-c test` | Discovers and runs every `@test` function with leak checking |
| `super-c fmt` | Formats `.spc` files (4-space indent, 120-column width, zero arguments) |
| `super-c lint` | Catches style traps, unnecessary casts, slow patterns, and doc issues |
| `super-c inspect` | Shows unoptimized LIR, optimized LIR, and target assembly (local Godbolt) |
| `super-c hotspot` | Statically estimates Big-O complexity and flags allocations inside loops |
| `super-c audit` | Reports `unsafe` sites, `extern "C"` boundaries, and `panic` paths |
| `super-c doc` | Generates a static HTML docs site (with search and embedded playground) |
| `super-c lsp` | Runs the Language Server for editor completion, hovers, inlay hints, and go-to-definition |

Notice what is *not* in that list: a 400-line CMake file.

## Editor Support

Super-C ships a first-class Language Server built directly into the compiler (`super-c lsp`), plus a VS Code extension that speaks to it out of the box. You get:

- Real-time diagnostics from the exact same typechecker, borrow checker, and prover that build your binary.
- Inline type hints for inferred bindings (and *only* inferred bindings: if you already wrote `Vector::<String>`, the editor does not insult your eyesight by repeating it).
- Go-to-definition, hover docs, and context-aware completions.

## Quick Sanity Check

Let's make sure the compiler agrees with basic arithmetic before we trust it with pointers:

```superc
pub fn main() i32 {
    let answer = 6 * 7;
    println("Toolchain online. The answer is still {}.", answer);
    return 0;
}
```

If that prints `Toolchain online. The answer is still 42.`, congratulations: you have a working native compiler, borrow checker, and theorem prover sitting in one binary. Let's dissect our first real program in the next section.
