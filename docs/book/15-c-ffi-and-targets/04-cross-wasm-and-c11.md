# Cross-Compilation, WebAssembly, and --emit-c

Most compilers treat cross-compilation like an arcane ritual: install a 4 GB toolchain, download three sysroots, set seven undocumented environment variables, and pray the linker doesn't reject your object format.

Because Super-C ships its **own native code generators (`x86_64`, `aarch64`, `wasm32`) and its own linkers (Mach-O, ELF, PE/COFF, Wasm)** inside one binary, cross-targeting is just a pair of CLI flags.

## Supported Targets

| `--target` | `--arch` | Object / Linker | Notes |
|---|---|---|---|
| `macos` | `aarch64` | Mach-O (`src/link/macho.spc`) | Apple Silicon native |
| `linux` | `x86_64`, `aarch64` | ELF (`src/link/elf.spc`) | Static or glibc/musl |
| `windows` | `x86_64`, `aarch64` | PE/COFF (`src/link/pe.spc`) | Native Win32 |
| `wasm` | `wasm32` | Wasm + WASI (`src/link/wasm.spc`) | Runs in browsers, `wasmtime`, and edge runtimes |
| `ios` / `android` | `aarch64` | Mach-O / ELF | Mobile targets |

## Compiling to WebAssembly (`--target=wasm`)

Want to run your Super-C program inside `wasmtime`, or directly inside a web browser like the interactive Super-C Playground?

Build a release WASI WebAssembly module:

```sh
super-c release app.spc --target=wasm -o app.wasm
```

Run it with `wasmtime`:

```sh
wasmtime run app.wasm
```

In fact, Super-C compiles **itself** to WebAssembly! The browser playground on the Super-C website isn't sending your code to a remote cloud server: it runs the real Super-C compiler, LSP, linter, formatter, hotspot analyzer, and `inspect` disassembler right inside your browser tab via `super-c.wasm`.

## Inspecting Cross-Arch Assembly Without a Sysroot

Want to check how your hot loop compiles for Windows x86-64 AVX2 while sitting on a macOS ARM64 laptop? You don't even need a Windows sysroot:

```sh
super-c inspect app.spc --target=windows --arch=x86_64 --target-feature=+avx2 -O3
super-c inspect app.spc --target=linux --arch=aarch64 -O3
super-c inspect app.spc --target=wasm --arch=wasm32 -O3
```

`super-c inspect` runs completely in memory, so cross-architecture disassembly works out of the box everywhere.

## Portable C11 Fallback (`--emit-c`)

What if you need to deploy to an exotic embedded RISC-V chip, an audited C-only build farm, or a platform that insists on compiling through a certified C11 compiler?

Pass `--emit-c`:

```sh
super-c build --emit-c app.spc
```

Super-C emits clean, self-contained, `-pedantic-errors`-clean C11 source files into `build/` (with zero runtime dependencies outside libc and `-funsigned-char`) that you can drop straight into any C11 toolchain on Earth.

## Summary

- Super-C includes native backends (`x86_64`, `aarch64`, `wasm32`) and native linkers (Mach-O, ELF, PE/COFF, Wasm) in a single binary.
- Run `super-c release --target=wasm` to build fast WebAssembly / WASI release builds.
- Pass `--emit-c` whenever you need portable C11 output for external C toolchains or embedded targets.
