# Inline Assembly (asm)

Ninety-nine times out of a hundred, Super-C's native backend, `Simd<T, N>`, and `Atomic<T>` emit better machine code than hand-rolled assembly. For that glorious 1% (reading `cpuid` / `xgetbv`, calling a bare-metal syscall, swapping coroutine stack frames, or writing a custom `naked` entry stub), Super-C gives you **inline `asm(...)`**, **`@unsafe(naked)`**, and **module-level `asm(...)`**.

## Inline `asm(...)` Inside `unsafe`

Inline assembly uses clean colon-separated GCC-style constraints (`"template" : outputs : inputs : clobbers`) inside an `unsafe` block, gated by `@arch(...)` so each architecture compiles its own native instructions:

```superc,inspect
@arch(aarch64)
@noinline
pub fn double_via_asm(x: u64) u64 {
    let mut out: u64 = 0;
    unsafe {
        asm("add %0, %1, %1" : "=r"(out) : "r"(x));
    }
    return out;
}

@arch(x86_64)
@noinline
pub fn double_via_asm(x: u64) u64 {
    let mut out: u64 = 0;
    unsafe {
        asm("leaq (%1,%1,1), %0" : "=r"(out) : "r"(x));
    }
    return out;
}

@arch(wasm32)
@noinline
pub fn double_via_asm(x: u64) u64 {
    return x + x;
}

pub fn main() i32 {
    let ans = double_via_asm(21);
    println("double_via_asm(21) = {}", ans);
    assert_eq(ans, 42u64);
    return 0;
}
```

Look how cleanly `@arch(...)` pairs with inline `asm`: every architecture gets its exact instruction, while WebAssembly falls back gracefully without a single `#ifdef`.

Need a compiler memory barrier (preventing loads/stores from crossing a point without emitting a hardware fence instruction)? Add `"memory"` in the clobber list: `unsafe { asm("" : : : "memory"); }`.

## Module-Level `asm` and `@unsafe(naked)`

Sometimes you don't want the compiler emitting a function prologue or epilogue at all; for instance, Super-C's own coroutine context switcher (`ffi/sc_runtime.spc`) saves callee-saved registers and swaps stack pointers directly in assembly:

- **`@unsafe(naked)`:** marks a function whose body contains only basic `asm("...");` statements (no operands, no clobbers, no compiler-generated prologue/epilogue).
- **Module-level `asm("...");`:** places raw assembly straight into the object file's `.text` section (combine with `M"(...)"` multi-line raw strings and `@platform`/`@arch` gates!). Remember that Apple Mach-O symbols carry a leading underscore (`_my_sym`), while ELF symbols do not (`my_sym`).
- **`@unsafe(link_section = "...")`:** pins a function or `static mut` into a custom linker section (used for boot tables, interrupt vectors, and init arrays).

Every `asm` block and `@unsafe(...)` attribute shows up automatically in `super-c audit`, keeping your low-level surface easy to review.

## Summary

- Write architecture-gated inline assembly with `unsafe { asm("..." : outputs : inputs : clobbers); }`.
- Use `@unsafe(naked)` for prologue-free assembly functions and module-level `asm("...");` for raw object-file routines.
- Gate every platform-specific assembly block with `@arch` / `@platform` and provide a portable fallback when targeting `wasm32`.
