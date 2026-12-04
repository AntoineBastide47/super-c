# Optimization Phases

Work through these phases in order. Each phase grounds the next.

## Phase 0: Profile (Grounded Proof)

Never guess what to optimize.

```sh
# Build the lane alone (keeps concurrency cancellation probes out of compiler code)
super-c bench --no-run --filter=self_transpile

# Headless multi-run samply capture (10 to 15 runs; --in-process avoids fork loss on macOS)
for i in $(seq 1 15); do
  samply record --save-only --unstable-presymbolicate \
    -o "prof-$i.profile.json.gz" build/bench-bin --in-process --filter=self_transpile
done

# Aggregate across runs (ranks by runs-present, then total samples)
python3 skills/super-c-compiler-optimization/scripts/samply_top.py prof-*.profile.json.gz
```

Notes:
- Always build a single lane (`--filter=self_transpile` or `self_compile`): coroutine
  cancellation reachability is package-wide, so including concurrency benchmarks injects
  cancellation ticks and probes into compiler loops.
- Profile the `bench` binary (never `debug`; `release` strips symbols), and make the binary
  `samply`'s root process (no `env` or `sh` wrapper).
- Read the emitter's region table before sampling:
  `SC_CEMIT_STATS=1 SC_BUILD_STATS=- SC_BUILD_MEM=1 build/<release-compiler> build --jobs=1`.

## Phase 1: Hotspots and Allocation Elimination

Attack the top profiled hotspots and `malloc`/`realloc`/`calloc` sites first:
- **Preallocate and pool scratch:** hoist per-call `Vector`/`String`/`Map` allocations onto the
  pass context and `.clear()` between units (see Scratch Pool Pattern in
  [compiler-patterns.md](compiler-patterns.md)).
- **Bounded stack buffers:** use `[T; N]` / `Array<T, N>` only for grammar- or domain-bounded
  data (not user-input-bounded or > 4 KB; avoid fixed arrays for mostly-empty snapshots like
  `FlowState`).
- **Out-parameters and in-place spelling:** write directly into a `&mut` destination buffer
  rather than building temporary `String`s past the 23-byte inline capacity, preserving render
  order ([compiler-patterns.md](compiler-patterns.md), Spell in place without reorder).

## Phase 2: Compact Hot Structs

Target the next lower power of 2 in bytes.
1. Measure with `static_assert(sizeof(T) == N, "...")` or grep emitted `_Static_assert`s in
   `build/<profile>/raw/` (never hand-compute).
2. Pack flags/discriminants into bitfields, replace pointers with 32-bit pool indices, and
   manually order fields only in `@ordered`/`@packed`/header/C-reachable structs (the compiler
   already orders other structs by alignment).
3. Do not unpack already-packed hot types (`Token` is a packed `u64` in `src/lexer/token.spc`;
   `Node` is 32 bytes align 4 with overflow payloads in `NodeExt`).

## Phase 3: Reduce Algorithmic Complexity

Focus on compiler-specific quadratic risks:
- Reuse existing string/type/symbol interning tables instead of adding secondary hash maps.
- Profile **overload resolution** and **instance propagation** specifically on generic-heavy
  inputs where quadratic loops hide.
- Prefer in-place `retain` or swap-remove over filtering copies (preserving emit order where
  observable).

## Phase 4: Analyze Generated Assembly

When higher-level causes are exhausted:

```sh
super-c release
objdump -d build/super-c | grep -A 100 '<function_name>'
```

- Build with `--opt-report[=PATH]` (JSONL for vectorization, inlining, and bounds checks without
  changing compiled bytes) or `SC_VEC_REPORT=1` to see why hot loops stayed scalar, calls did not
  inline, or bounds checks stayed; write explicit `std::simd` only when the vectorizer cannot take
  a proven hot loop.
- Check for redundant loads across aliased pointers (cache in a local), unnecessary 32/64-bit
  extensions, register spills, and cold error-formatting blocks inside hot loops.

## Phase 5: Compiler-Specific Patterns and Duplicate Work

Apply the codebase-proven patterns and check the measured rejected levers in
[compiler-patterns.md](compiler-patterns.md) before experimenting. Before adding any new walk,
hash, file read, or analysis, apply `super-c-task-discipline`
([duplicate-analysis.md](../../super-c-task-discipline/references/duplicate-analysis.md)) and check
[analyses.md](../../super-c-compiler-internals/references/analyses.md).
