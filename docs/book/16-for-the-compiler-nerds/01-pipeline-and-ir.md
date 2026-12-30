# 16.1 The Pipeline: Dense Arenas, Core IR, the Freeze Contract, and Zero LLVM

Welcome to **Part IV: For the Compiler Nerds**! If you have ever watched `super-c release` finish before you could take a sip of coffee and wondered *"where is LLVM, why was that so fast, and how is the output this tight?"*, grab a fresh cup. We are popping the hood.

Instead of strapping a frontend onto a 100+ MB C++ LLVM dependency, **the entire Super-C compiler, optimizer, register allocator, assembler, object writer, and linker live in one self-hosted Super-C binary that depends only on `libc`.** No LLVM. No Flex or Bison. No external assembler or linker required.

## One Pipeline, Three IRs

Here is the path your `.spc` source takes inside `src/driver/emit.spc` (`run_package`):

```text
  .spc source
       │
       ▼  1. Parse + @platform/@arch filter + Resolve
  Resolved AST ──▶ HIR (in-place move desugar: launch, select, parallel for, |>)
       │
       ▼  2. Item-parallel Typecheck + Generative Structs (Patch<T>, SoA)
  Frozen Facts (Ast::facts)  ◀── Freeze Contract: decision tables become read-only
       │
       ▼  3. Borrow Check + Drop Elaboration + Tail-Call Lowering
  Core IR (CoreBody)         ◀── Dense u32 arenas, lowered ONCE and kept in irl::Keep
       │                           shared by Borrowck, CTFE, Prover, and Emission
       ▼  4. CTFE + SMT Prover + Monomorphization (InstGraph)
  LIR (SSA, 16-byte insns)   ◀── Block params (no phi nodes), machine types + proof assumes
       │
       ▼  5. Parallel SCC-Ordered LIR Optimizer + Constant-Time Taint Check
  Optimized LIR
       │
       ▼  6. Native Codegen (Virtual-Reg MIR -> Greedy RA -> Machine Peepholes)
  In-Memory Objects (Mach-O / ELF / COFF / Wasm)
       │
       ▼  7. Built-in Linker (GC + Safe ICF + Ext-TSP Call-Graph Layout)
  Native Executable (or --emit-c for clean C11)
```

## Dense `u32` Arenas vs Pointer Soup

Traditional compilers allocate AST and IR nodes as trees of heap pointers (`Box<Expr>`). Super-C stores AST nodes, Core IR (`CoreBody`), and LIR (fixed **16-byte** instructions in `src/lir/ir.spc`) in flat, append-only vectors indexed by `u32`:

```text
  Pointer-chasing IR (cache misses)       Super-C Dense u32 Arena (L1 linear sweep)
  ┌──────┐    ┌──────┐    ┌──────┐        ┌────────┬────────┬────────┬────────┐
  │ Add  ├───▶│ Load ├───▶│ Var  │        │ [0]    │ [1]    │ [2]    │ [3]    │
  └──┬───┘    └──────┘    └──────┘        │ 16 B   │ 16 B   │ 16 B   │ 16 B   │
     ▼  (random heap pages)               └────────┴────────┴────────┴────────┘
  ┌──────┐                                  contiguous in memory, u32 indices
  │Const │
  └──────┘
```

Three design choices keep the frontend lean:
- **In-place HIR desugar (`src/hir/lower.spc`):** lowers `launch`, `select`, `parallel for`, `|>`, and `matches` **by move** inside the same arena right after resolution. Downstream stages never see those sugar nodes.
- **One Core IR lowering per body:** lowering to `CoreBody` runs **once** at borrowck entry, stays in `irl::Keep`, and feeds CTFE, always-panics, the SMT prover, and `InstGraph` emission directly.
- **Lazy prelude loading:** `prelude_stage` maps a cached binary prelude image (`.prelude`) in parallel with `load_user`, and `bc_std_closure` lowers only the `std` items your program actually reaches.

## The Freeze Contract and Stage-by-Stage Memory Reclamation

Keeping every parse tree and typecheck table alive until link time burns RAM and thrashes caches. Super-C enforces **the Freeze Contract** (`src/ast/facts.spc`): once type checking ends, every semantic decision table becomes **read-only**, so earlier stages can be freed deterministically and returned to the OS (`Global::trim()`):

```text
  Stage:        Parse   Typecheck  Borrowck   Lints    Emit/LIR   LIR Opt & Codegen
                 │          │          │        │         │              │
  Source/AST     ████████████████████████████████████████░  freed at syntax_done
  Body nodes     ██████████████████████░                    freed after borrowck/emit
  Method/seeds   ██████████████████████████████░            freed after lints
  Frozen Facts              █████████████████████████████░  read-only (SC_FACTS_CHECK=1)
  LIR & Objects                                           █████████████████████████
```

Run `SC_FACTS_CHECK=1` to snapshot every module's semantic watermarks after typecheck and fail immediately if any later pass mutates a frozen table.

## Seeing the Pipeline Live with `super-c inspect`

Click **Run** or **Inspect** below (or run `super-c inspect --lir --opt-lir --asm -O3` locally) to watch a checked loop and formatted print shrink across all three backend stages:

```superc,inspect
fn sum_bounded(xs: []i64) i64 {
    let mut total: i64 = 0;
    for i in 0..xs.len() {
        total = total.wrapping_add(xs[i]);
    }
    return total;
}

pub fn main() i32 {
    let nums = [10i64, 20, 30, 40];
    println("total = {}", sum_bounded(nums));
    return 0;
}
```

- **Unoptimized LIR:** explicit bounds check (`icmp`/`panic`) and `sugar_println` formatting calls.
- **Optimized LIR:** loop folded, bounds check erased, and `println` collapsed into one constant write.
- **Assembly:** a few instructions and a single `.asciz "total = 100\n"` in rodata.

Next up: how does the LIR optimizer pull off tricks like that? Let's dive into Chapter 16.2.
