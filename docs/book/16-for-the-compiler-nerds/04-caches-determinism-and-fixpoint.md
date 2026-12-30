# 16.4 Caches, Determinism, Standalone LIR, Validation, and the Fixpoint

Compiling fast from scratch is great. Not having to recompile things that didn't change, while guaranteeing **zero stale cache bugs and 100% bit-for-bit reproducible builds**, is even better.

This final compiler-nerd chapter covers the four secret weapons that make Super-C fast on Tuesday morning edits, trustworthy in production, and reusable as a backend in its own right: **the 5-layer content-addressed cache stack**, **strict parallel determinism**, **continuous self-verification**, and **standalone LIR (`super-c lir` and `api::lir`)**.

## The 5-Layer Content-Addressed Cache Stack

When you run `super-c build`, `super-c release`, `super-c test`, or `super-c inspect`, five independent caches cooperate across projects, branches, and git worktrees. Every entry is keyed by a **128-bit content hash (`src/lir/chash.spc`)** of its exact semantic inputs, never timestamps:

```text
  ┌─────────────────────────────────────────────────────────────────────┐
  │  1. .prelude/    Pre-resolved, pre-typechecked std prelude image    │
  ├─────────────────────────────────────────────────────────────────────┤
  │  2. .tu_cache/   Item-level dependency digests + held LIR summaries │
  ├─────────────────────────────────────────────────────────────────────┤
  │  3. .prove/      SMT solver verdicts per function / spec key        │
  ├─────────────────────────────────────────────────────────────────────┤
  │  4. .opt_cache/  Per-body optimized LIR + BodySum (ocache::Reads)   │
  ├─────────────────────────────────────────────────────────────────────┤
  │  5. .obj/ &      Content-keyed SCO2 LZ4 objects + IPRA masks        │
  │     .inspect/    and cross-arch inspect snapshots (shared globally) │
  └─────────────────────────────────────────────────────────────────────┘
           │                                             │
           ▼                                             ▼
    Instant branch switches &                   Pre-staged into browser
    shared git worktree hits                    play/cache-bundle.json
```

In CI, `SC_OPT_CACHE_VERIFY=1` re-runs every cached optimizer job against a cold optimization (over 19,000 compiler bodies!) and asserts **identical bytes**.

## Parallel Determinism: `--jobs=1` == `--jobs=14`

Super-C treats **any** byte difference between `--jobs=1` and `--jobs=N` as a hard compiler bug:

- **Canonical IDs:** `NodeId`, `ItemId`, `DefId`, `TypeId`, and `ModuleId` follow source/Core IR order, never thread-completion order.
- **Zero hash-order or host leaks:** deterministic iteration everywhere, zero timestamps, and normalized debug `comp_dir`.
- **Jitter-tested in CI:** `ci/gate.sh` builds the compiler at `--jobs=1` and `--jobs=14` across **three randomized `SC_TASK_DELAY` seeds** and asserts `cmp` returns **0** on every single seed and object.

## Trust, But Verify: Translation Validation and the Self-Hosting Fixpoint

Four independent verification nets guard the optimizer and backend:

1. **Structural LIR Verifier (`src/lir/verify.spc`):** checks SSA dominance, block-parameter arity/types, slot bounds/alignment, TBAA tags, CFG reducibility, and extern summaries.
2. **Runtime Axiom Checker (`super-c lir --check-axioms`):** lowers every `O_ASSUME`, entry/return axiom, and extern summary into real cold `O_PANIC` traps (`src/lir/axioms.spc`).
3. **Alive2-Style Translation Validator (`SC_LIR_TV=1`, `src/lir/tv.spc`):** verifies pass equivalence via concrete fast-check, F2-linear/bilinear/wide-SIMD checkers, and bit-blasted SAT (`prove::sat`) for scalar-integer bodies.
4. **Two-Generation Byte-Identical Self-Hosting Fixpoint:**

```text
  bootstrap ──▶ compiles src/ ──▶ gen1 ──▶ compiles src/ ──▶ gen2 ──▶ compiles src/ (no cache) ──▶ gen3
                                                               │                                     │
                                                               └────────── cmp gen2 gen3 ────────────┘
                                                                        MUST BE 0 BYTES DIFF
```

If a single register-allocation glitch, peephole edge case, cache-key omission, or nondeterministic sort sneaks in, the fixpoint catches it immediately.

## Standalone LIR: Using Super-C as a Portable Backend

You might wonder why Chapter 14.3 covers inline `asm(...)` but not "inline LIR" inside `.spc` functions. That is deliberate: `.spc` functions already lower through Core IR into LIR, and mixing raw untyped SSA blocks into borrow-checked source code would bypass ownership and drop elaboration. Instead, Super-C exposes LIR as a **first-class standalone compilation target**, complete with a versioned textual format (`lir v1`), a dedicated CLI compiler (`super-c lir`), a programmatic API (`api::lir`), and a JSON RPC capability (`tool-server`).

That gives you two practical superpowers:
- **ISA-independent low-level kernels:** write a `.lir` module once, compile it to native object files for `x86_64`, `aarch64`, or `wasm32`, and call it from `.spc` via `extern "C"`.
- **A zero-LLVM backend for other languages and JITs:** feed textual or programmatically built LIR straight into Super-C's verifier, optimizer, interpreter, and native codegen.

### Textual LIR (`lir v1`) and Proof Axioms

Every standalone `.lir` file begins with a header (`lir v1 ptr 8 vec 0`), symbol declarations (`sym @name fn global`), optional external effect summaries (`summary @ext ...`), and SSA basic-block bodies using block parameters (`b0(v0: i64, v1: i64):`) instead of phi nodes.

Even better, standalone `.lir` accepts the **exact same proof axioms** that Super-C's own contract prover forwards to the optimizer: parameter ranges (`range`), parameter relations (`rel`, where `0`=`==`, `1`=`!=`, `2`=`<`, `3`=`<=`), return facts (`retseed`), totality (`total`), pointer alias hints (`ref p0 8 noalias`), inline `assume <cond>` guards, and pure/range/nonnull `summary` annotations on `ext` symbols.

Here is a complete `checked_div.lir` module whose axioms declare `10 <= p0 <= 100`, `p0 < p1`, and `total`:

```lir
lir v1 ptr 8 vec 0
sym @checked_div fn global
fn @checked_div
  sig (i64, i64) -> i64
  range p0 s 10 100
  rel p0 p1 s 2
  total
b0(v0: i64, v1: i64):
  v2 = iconst.i64 10
  v3 = icmp.slt v0, v2
  br v3, b1, b2
b1:
  panic "range failed"
b2:
  v4 = icmp.sge v0, v1
  br v4, b3, b4
b3:
  panic "rel failed"
b4:
  v5 = sub.i64 v1, v0
  v6 = sdiv.i64 v0, v5
  ret v6
```

Look at what happens when you hand `checked_div.lir` to `super-c lir`:

Parse and run the full structural and axiom verifier without emitting code:

```sh
super-c lir --verify-only checked_div.lir
```

Optimize at `-O3` and print the resulting LIR:

```sh
super-c lir -O3 --emit-lir checked_div.lir
```

Because the axioms guarantee `10 <= v0 <= 100` and `v0 < v1`, the optimizer deletes both `panic` blocks, collapses five blocks into one, proves both operands of the division are strictly positive, and even strengthens signed `sdiv.i64` into unsigned `udiv.i64`:

```lir
fn @checked_div
  sig (i64, i64) -> i64
  range p0 s 10 100
  rel p0 p1 s 2
  total
b0(v0: i64, v1: i64):
  v2 = sub.i64 v1, v0
  v3 = udiv.i64 v0, v2
  ret v3
```

Not sure your frontend's axioms are actually sound? Lower every `range`, `rel`, `assume`, and extern summary into real cold `panic "axiom violated: ..."` runtime checks before optimizing:

```sh
super-c lir -O0 --check-axioms --emit-lir checked_div.lir
```

And when you are ready for machine code, cross-compile straight to an object file (or add `--target-cpu`, `--target-feature`, `--whole-program`, `--pic`, and `--jobs=N`):

```sh
super-c lir -O2 --target=linux --arch=x86_64 checked_div.lir -o checked_div.o
```

Note that `-O0` also cleanly strips `assume` instructions during codegen, so unoptimized debug objects never choke on proof-only hints.

### Programmatic LIR (`api::lir`) and `tool-server`

If you are building a compiler, DSL, or JIT inside Super-C itself, `api::lir` (`src/api/lir.spc`) gives you the entire LIR pipeline as a library:

| Entry point | What it does |
|---|---|
| `Program::parse(text)` / `Program::new(ptr_bytes)` | Parse textual `lir v1` or start an empty program (`of_program` lowers a `.spc` file into a `Program`) |
| `begin_fn` / `FnBuilder` / `finish_fn` | Construct blocks, SSA ops (`iconst`, `binop`, `icmp`, `load`, `store`, `call`, `br`, `ret`), and axioms (`add_range`, `add_rel`, `assume_cond`, `set_ref_param`, `set_ext_summary`) programmatically |
| `verify()` / `check_axioms()` | Run the structural verifier or materialize every axiom into runtime traps |
| `optimize(&OptOptions)` | Run the full LIR optimizer for host (`OptOptions::for_host`) or cross targets (`OptOptions::for_target`) |
| `evaluate(name, args)` | Execute a function directly inside Super-C's built-in LIR interpreter without invoking a linker |
| `object(os, isa)` / `load()` | Emit raw ELF/Mach-O/COFF/Wasm object bytes in memory, or link and `dlopen` a native shared library into the current process |

External tools written in other languages do not even have to link against Super-C: `super-c tool-server` (`--stdio` or `--socket=PATH`) exposes a gated `"lir"` capability with four JSON RPC methods: `lir.verify`, `lir.check_axioms`, `lir.optimize`, and `lir.object` (streaming back the raw compiled object bytes as a binary payload).

## Trying the Compiler's Own Verification Flags

Want to peek at Super-C's caches and determinism yourself? Here are the real flags and environment variables the compiler developers use every day:

See per-module native codegen status and `.obj` cache hit rate:

```sh
SC_NATIVE_STATS=1 super-c release
```

Emit a sorted JSONL report of every vectorization, inlining, and BCE decision:

```sh
super-c release --opt-report=opt.jsonl
```

Emit a sorted JSONL report of every struct's size, alignment, padding holes, and cache-line crossings:

```sh
super-c release --layout-report=layout.jsonl
```

Verify register allocation and stack-slot invariants during codegen:

```sh
SC_CG_VERIFY=1 super-c release
```

Run Alive2-style translation validation on LIR optimization passes:

```sh
SC_LIR_TV=1 super-c build
```

Verify every optimizer cache hit against a fresh cold optimization:

```sh
SC_OPT_CACHE_VERIFY=1 super-c release
```

And here is a quick runnable demonstration of deterministic 64-bit FNV-1a content hashing in pure Super-C, the exact same design principle behind content-keyed compilation caches:

```superc
const fn fnv1a_64(s: str) u64 {
    let mut h: u64 = 14695981039346656037u64;
    for i in 0..s.len() {
        h ^= s[i];
        h = h.wrapping_mul(1099511628211u64);
    }
    return h;
}

const KEY_A: u64 = fnv1a_64("module:math|opt:3|target:arm64");
const KEY_B: u64 = fnv1a_64("module:math|opt:3|target:arm64");
const KEY_C: u64 = fnv1a_64("module:math|opt:2|target:arm64");
static_assert(KEY_A == KEY_B);
static_assert(KEY_A != KEY_C);

pub fn main() i32 {
    println("cache key A == B: {} ({})", KEY_A == KEY_B, KEY_A);
    println("cache key A != C: {} ({})", KEY_A != KEY_C, KEY_C);
    return 0;
}
```

Now that you know how both the language *and* the compiler work under the hood, let's put everything together in **Part V**: our capstone verified, concurrent, SIMD-accelerated log scanner!
