# 16.2 How the LIR Optimizer Turns Safe Code Into Bare Metal

Most languages force an awkward trade-off: pay runtime bounds checks, overflow checks, and heap allocations everywhere, or disable checks in release builds and risk undefined behavior.

Super-C's LIR optimizer (`src/lir/`) keeps the checks semantically real, feeds every proof and type fact into SSA IR, and lets a parallel optimizer prove them redundant and delete them.

## Two-Pass Call-Graph Optimization (Top-Down + Parallel Bottom-Up SCC)

LIR (`src/lir/ir.spc`) uses **basic-block parameters** instead of `phi` nodes (like MLIR and Cranelift), making jump threading, loop rotation, and dead-argument elimination clean and fast.

Instead of optimizing functions in random order, `src/lir/run.spc` runs two coordinated sweeps over the call graph:

```text
  Pass 1: Top-Down Fact Push (fast, single sweep)
  ┌──────────────┐
  │    main()    │  pushes uniform scalar, slice-len & nonnull O_ASSUME facts DOWN
  └──────┬───────┘  and tags rare/init-only callees (pre_rare_callees)
         ▼
  ┌──────────────┐  ┌──────────────┐
  │  helper_a()  │  │  helper_b()  │
  └──────┬───────┘  └──────┬───────┘
         │                 │
  Pass 2: Bottom-Up Tarjan SCC Levels (parallel across CPU cores)
         ▲                 ▲
         └────────┬────────┘  returns BodySum UP: int range, rel0/rel1, nonnull, purity
  ┌───────────────┴───────────────┐
  │  leaf_kernel()  (runs first)  │
  └───────────────────────────────┘
```

Because callees finish before callers, every call site sees exact post-optimization `BodySum` facts (return ranges, return-to-parameter relations, nonnull/bool flags, and memory effects) before the caller is optimized.

## The Prover-to-Optimizer Bridge

Contracts (`requires`, `ensures`, `invariant`) and slice lengths do not vanish after type checking. They flow straight into LIR's abstract domains:

```text
  requires / invariant / slice.len()
                 │
                 ▼  src/lir/lower/
  O_ASSUME + Body.field_ranges + Body.field_rels
                 │
                 ▼  Single-body GVN (src/lir/opt/)
  ┌──────────────────────────────────────────────────────┐
  │  Tnum known bits  +  Signed/Unsigned Intervals       │
  │  Relational srel  +  StridedCong alignment           │
  └──────────────────────────┬───────────────────────────┘
                             ▼
   • Bounds checks erased (all_guards_assumed)
   • Checked addo/subo -> single-cycle add/sub (prove_bounded_addo)
   • Monotone loops -> O(1) closed-form math (final_values)
```

Super-C keeps integer overflow checks **on** in release builds by default; `prove_bounded_addo` strips them only where the range proof guarantees overflow is impossible.

## Erasing Allocations and Folding Strings at Compile Time

The biggest speedups in real systems code come from deleting entire allocations and formatting loops:

```text
  println("Hello from {}!", "Super-C")
         │
         ▼  eval_const_loops       (runs bounded pure stack loops in src/lir/eval.spc)
         ▼  fold_string_builders   (collapses local String builders into static rodata)
         ▼  fold_print_bufs        (turns PrintBuf pushes into one direct slice write)
  sugar_write_out("Hello from Super-C!\n", 20)   ◀── zero malloc, zero free, zero format fragments
```

Three companion memory passes eliminate dynamic overhead around hot loops:
- **Heap-to-stack (`dead_allocs` / `ir::h2s`):** promotes non-escaping heap allocations (even bounded dynamic allocations and `realloc`) straight onto the stack frame.
- **No-grow `Vector::push` (`prove_nofull`):** proves `Vector::with_capacity(n)` followed by `<= n` pushes never reallocates, stripping the growth branch from the loop.
- **Producer-consumer fusion (`fuse_adjacent`):** merges back-to-back fill-and-consume loops and deletes the intermediate buffer.

## Narrowing, Dual Vectorizers, and Loop Transforms

For numerical and systems kernels, `narrow.spc`, `loops/`, and `slp.spc` stack five targeted passes:

| Pass | Location | What it wins |
|---|---|---|
| **Integer narrowing** | `src/lir/narrow.spc` | Shrinks wide loop accumulators and private arrays (`i64` -> `i32`/`i16`/`u8`) via interval + `Tnum` tightening for 2x to 8x more SIMD lanes |
| **Loop vectorization** | `src/lir/loops/` | Counted loops, conditional reductions, early-exit loops, masked SVE/AVX-512 tails, and 8x-interleaved `VOP_VDOT` (`udot`/`sdot`/`vpdpbusd`/`relaxed_dot`) |
| **Bottom-up SLP** | `src/lir/slp.spc` | Packs straight-line scalar code (graphics math, struct updates, `fdiv`/`fsqrt` chains) into SIMD ops |
| **Reciprocal hoisting** | `hoist_div_reciprocal` | Hoists Granlund-Montgomery multiply-shift setup for loop-invariant runtime divisors out of loops |
| **Cache tiling & prefetch** | `nest_memory_opt`, `prefetch_indirect` | Interchanges and blocks 2D loops into 32x32 tiles; adds clamp-free 24-iter lookahead prefetch on x86-64 and non-Apple ARM64 |

## Watch the Optimizer Fold Everything

Click **Inspect** below to see what remains of `triangle_sum` and `println` after LIR optimization:

```superc,inspect
fn triangle_sum(n: i64) i64
    requires n >= 0 && n <= 10_000
    ensures |r| r >= 0
{
    let mut acc: i64 = 0;
    let mut i: i64 = 0;
    while i <= n
        invariant i >= 0 && i <= n + 1 && acc >= 0 && acc <= i * 10_000
    {
        acc += i;
        i += 1;
    }
    return acc;
}

pub fn main() i32 {
    let label = "Gauss";
    println("{} says 1..=100 = {}", label, triangle_sum(100));
    return 0;
}
```

In release builds:
- `triangle_sum(100)` folds completely to `5050`, and `prune_own_internal` deletes the private function body before codegen.
- `println` collapses into one `.asciz "Gauss says 1..=100 = 5050\n"` string and one `sugar_write_out` call, with zero dead format fragments in rodata.

Now let's see how Super-C turns optimized LIR into razor-sharp machine bytes without touching an external assembler or linker.
