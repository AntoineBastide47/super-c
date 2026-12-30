# 16.3 Native Codegen, Greedy RA, Custom ABIs, and the Built-In Linker

Once LIR is optimized, Super-C does not hand off to LLVM, `clang`, or `ld`. **It lowers LIR straight into ARM64, x86-64, or WebAssembly machine code in memory, builds ELF / Mach-O / COFF / Wasm objects directly, and links them with its own built-in linker.**

Owning the whole backend cuts build times and unlocks calling-convention optimizations that C compilers cannot use.

## Backend & In-Memory Linker Pipeline

```text
  Optimized LIR
       │
       ▼  1. Liveness + Ext-TSP block layout (src/codegen/live/)
             Hot traces contiguous in I-cache; cold/panic blocks pushed to end
             Non-overlapping locals share stack bytes (Live::place_slots)
       │
       ▼  2. Virtual-Register MIR + Pre-RA Peepholes
       │
       ▼  3. Greedy Register Allocator (src/codegen/greedy_ra/, up to 64 regs)
             Coalescing, rematerialization, spill folding, live-range splitting
             Strict refusal on unknown shapes; verified by SC_CG_VERIFY=1
       │
       ▼  4. Target Machine Peepholes & Encoding (a64gen / x64gen / wasmgen)
       │
       ▼  5. In-Memory Linker (src/link/macho.spc, elf.spc, pe.spc, wasm.spc)
             Section GC -> Safe ICF -> CallBuckets Ext-TSP -> Ad-hoc Mach-O signing
       │
       ▼
  Ready-to-run Native Binary or .wasm (zero disk .o round-trips)
```

## Custom Internal ABIs: Shrink-Wrapping, `preserve_most`, and 4-Reg Returns

### 1. Shrink-Wrapping + `preserve_most` Cold Calls

Under the C ABI, putting a `panic(...)` or `Vector::__grow_for(...)` call inside a hot loop forces the compiler to save callee-saved registers at function entry and spill live scratch registers before the cold branch. Super-C eliminates both:

```text
  Standard C ABI                          Super-C Shrink-Wrap + preserve_most
  ┌─────────────────────────┐             ┌─────────────────────────┐
  │ save 6 CSRs (EVERY call)│             │ fast path: 0 CSR saves! │
  └────────────┬────────────┘             └────────────┬────────────┘
               ▼                                       ▼
  ┌─────────────────────────┐             ┌─────────────────────────┐
  │ hot loop (spills live   │             │ hot loop (all values    │
  │ regs before cold call)  │             │ stay in registers!)     │
  └────────────┬────────────┘             └────────────┬────────────┘
               │ rare                                  │ rare
               ▼                                       ▼
       call __grow_for()                 ┌───────────────────────────┐
                                         │ save CSRs on cold edge    │
                                         │ call __grow_for()         │
                                         │ (callee saves scratch!)   │
                                         └───────────────────────────┘
```

- **Shrink-wrapping (`warm_sp`):** pushes CSR saves/restores onto cold edges entering framed blocks (with exact DWARF CFI and Win64 `.pdata`/`.xdata`).
- **`preserve_most`:** package-internal `@cold`, rare-only, and growth helpers save extra scratch registers themselves (`x2..x15`/`q8..q29` on ARM64; `rcx`/`rsi`/`rdi`/`r8..r11` + `xmm` on x64), leaving hot loops spill-free.

### 2. Wide 4-Register Aggregate Returns (`sc_conv`)

The C ABI forces structs larger than 16 bytes (8 bytes on Win64) through a hidden stack pointer (`sret`). Internal Super-C functions (`sc_conv`) return up to **32 bytes directly in 4 registers** (or Wasm multi-value returns):

```text
  C ABI (32-byte Rect > 16 B)             Super-C sc_conv (32-byte Rect)
  caller allocates 32B on stack           caller passes (x0..x3)
  passes hidden sret pointer (x8/rdi)     callee returns in (x0..x3 / rax,rdx,rcx,r8)
  callee stores 4 fields to RAM           ZERO stack frame, ZERO memory traffic!
  caller reloads 4 fields from RAM
```

Need to pass a function pointer to an internal `sc_conv` function across C FFI? `native::prepare` automatically synthesizes an object-local `.cabi`/`.msabi` bridge thunk.

## Target-Specific Polish & Linker Craft

| Backend / Linker | Key optimizations |
|---|---|
| **ARM64** (`a64gen/` + `a64mir/`) | Flat-array machine-word optimizer at `-O2`/`-O3`: `ldp`/`stp` pairing with STLF hazard guards, pre/post-index folding, `ccmp` chaining, 1-byte rodata jump tables, local list scheduling, hardware `PSTATE.DIT` for `@constant_time` |
| **x86-64** (`x64gen.spc` + `x64mir_emit/`) | Short 2-byte jump relaxation (`Code::relax`), zero-reloc jump tables, memory-operand folding (`FOLD_LDOP`), AVX-512 `{1toN}` broadcasts (`evex_rm_bcst`), `vzeroupper` transition guards, 16-byte hot loop alignment |
| **WebAssembly** (`wasmgen/` + `link/wasm.spc`) | CFG structuring, inline SIMD128 `memcpy`/`memset` up to 128 B, inline 64-bit checked mul, `return_call` tail calls, post-link LEB128 unpadding & local compaction |
| **In-Memory Linkers** (`src/link/`) | Section GC (`-dead_strip`), Safe ICF (`--icf=safe`), Ext-TSP `CallBuckets` hot clustering (avoids 4 KiB page crossings on ARM64), built-in macOS ad-hoc SHA-256 Mach-O code signing (no `codesign` spawn) |

## Try It: Inspect a 32-Byte Register Return + `@cold` Slow Path

Click **Inspect** below to see `make_rect` return all four `i64` fields in registers (`x0..x3` on ARM64 / `rax, rdx, rcx, r8` on x86-64) with zero stack traffic:

```superc,inspect
struct Rect {
    x: i64,
    y: i64,
    w: i64,
    h: i64,
}

@noinline
fn make_rect(x: i64, y: i64, w: i64, h: i64) Rect {
    return Rect { x: x, y: y, w: w, h: h };
}

@cold
@noinline
fn report_empty(area: i64) {
    println("empty rect (area = {})", area);
}

pub fn main() i32 {
    let r = make_rect(10, 20, 30, 40);
    let area = r.w * r.h;
    if area == 0 {
        report_empty(area);
    } else {
        println("rect ({}, {}) area = {}", r.x, r.y, area);
    }
    return 0;
}
```

Notice on ARM64 that `make_rect` compiles to a **single `ret` instruction**: its four arguments arrive in `x0..x3`, and `sc_conv` returns the 32-byte `Rect` in those exact same registers `x0..x3`, while `report_empty` is pushed into a cold tail block after `main`'s `ret`.

Next up: how does Super-C make *incremental* builds instantaneous AND prove that 16 worker threads produce the exact same bytes as 1?
