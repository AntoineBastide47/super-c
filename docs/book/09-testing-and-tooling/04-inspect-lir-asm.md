# X-Ray Vision: super-c inspect

Every systems programmer eventually reaches the moment of truth: *"Wait, did the compiler actually fold that loop, eliminate that bounds check, and emit the SIMD instruction I wanted, or did it emit forty lines of panic glue?"*

Traditionally, answering that question meant pasting a cut-down reproducer into Compiler Explorer (Godbolt), fighting with missing headers, or running `objdump -d` and scrolling past 40,000 lines of standard library startup code.

Super-C builds Compiler Explorer straight into the CLI: **`super-c inspect`**.

## One Command, Three Views, Any Architecture

`super-c inspect` compiles your code **once in memory** (no linker, no sysroot, no temporary files cluttering your repo) and shows you your choice of:

- `--lir`: raw unoptimized Low-level IR right out of lowering
- `--opt-lir`: optimized LIR after inlining, constant folding, BCE, loop optimizations, and dead-code elimination
- `--asm`: real disassembled machine code (the default)

And you can target **any** supported architecture from **any** host machine, even inside the browser WebAssembly playground:

Disassemble your program for your current machine (defaults to `--asm`):

```sh
super-c inspect app.spc
```

Inspect ARM64 macOS release assembly for one function:

```sh
super-c inspect app.spc --target=macos --arch=aarch64 -O3 --fn=sum_fast
```

Inspect x86-64 Linux with AVX2 enabled, showing both optimized LIR and assembly:

```sh
super-c inspect app.spc --target=linux --arch=x86_64 --target-feature=+avx2 -O3 --opt-lir --asm
```

Inspect WebAssembly bytecode:

```sh
super-c inspect app.spc --target=wasm --arch=wasm32 -O3
```

Compare `-O0` against `-O3`:

```sh
super-c inspect app.spc -O0
super-c inspect app.spc -O3
```

## What You See (and What Stays Out of Your Way)

Take a small loop that sums the numbers `1..=10` (click **Inspect** to view its Assembly, Opt LIR, and LIR across targets and profiles right here):

```superc,inspect
fn triangle(n: i64) i64 {
    let mut sum: i64 = 0;
    for i in 1..=n {
        sum += i;
    }
    return sum;
}

pub fn main() i32 {
    println("sum = {}", triangle(10));
    return 0;
}
```

When you run `super-c inspect -O3` on this file (matching release builds):

1. **User functions only by default.** Standard library and runtime shims are hidden unless you pass `--std`. The compiler's synthetic CRT entry wrapper is hidden too, and your entry point is displayed cleanly as `main`.
2. **Transitively referenced data sections appear right below the code.** Only the string literals and constant tables your functions *actually reference* are emitted (`.asciz`, `.quad`, etc.), with no leftover dead strings that the constant folder eliminated!
3. **At `-O3`, `triangle(10)` vanishes into the constant `55`.** Instead of a loop, `main` loads the pre-formatted string `"sum = 55\n"` and makes a single `write` call.

## Experimenting with Compiler Flags

Because `super-c inspect` understands all standard compiler optimization flags, you can poke the optimizer like a scientist in a lab coat:

Disable inlining to see `triangle` as its own function:

```sh
super-c inspect app.spc -O3 -fno-inline
```

Disable auto-vectorization to compare scalar vs SIMD loops:

```sh
super-c inspect app.spc -O3 -fno-vectorize
```

Emit structured JSON with source-line to instruction mappings (used by the Playground):

```sh
super-c inspect app.spc --json -O3
```

## Why This Matters Earlier Than You Think

You don't need to be writing an OS kernel to benefit from `super-c inspect`. Whenever you wonder:

- *"Is `Option<i64>` really zero-cost here?"*
- *"Did my `requires` contract actually delete the bounds check?"*
- *"Is this generic function monomorphized without dynamic dispatch?"*

Don't guess. Don't start a forum argument. Run `super-c inspect` and read the instructions with your own eyes.
