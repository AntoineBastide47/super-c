# 0002: Deterministic Parallel Pipeline and Caching

Status: Accepted

## Context

The compiler parallelizes parsing, typechecking, IR optimization, native codegen, and linking across
CPU cores while caching checked preludes, translation units, optimization summaries, and proof
results. At the same time, two-generation fixpoint checks and reproducible builds require identical
output bytes regardless of worker count (`--jobs=1` vs `--jobs=N`) or scheduling order.

## Decision

1. **Worker-count invariance:** Every parallel stage partitions work into deterministic slots,
   accumulates per-unit results locally, and merges outputs in canonical module/item order.
2. **Mode C grouped-DAG typecheck:** Modules are scheduled by dependency waves so independent
   groups typecheck concurrently while preserving deterministic diagnostic and instantiation order.
3. **Content-addressed caches:** Checked prelude images (`src/driver/prelude_image.spc`),
   translation-unit caches (`src/driver/tuc.spc`), optimization caches, and `__sc_prove` proof
   caches key on compiler/input hashes (`src/ir/chash.spc`) so stale entries are never reused
   across compiler or source edits.
4. **Process-tree jobserver:** Parallel compilation and testing coordinate concurrency across
   nested invocations via `src/driver/sched.spc` and `src/driver/taskctl.spc`.
5. **Deterministic linking and safe ICF:** Object inputs, section chunks (`SEC_CHUNKS`), symbol
   tables, and identical-code-folding (ICF) merges sort canonically before layout across ELF,
   Mach-O, PE/COFF, and WebAssembly outputs.

We rejected shared mutable worklists with completion-order emission because scheduling jitter would
change symbol order, object bytes, and two-generation fixpoint hashes.

## Consequences

- Compiler builds stay byte-identical across `--jobs=1` and `--jobs=N`.
- Cache key changes must include every flag, target property, and semantic input that can affect
  emitted code or proofs.
- Linker passes carry an explicit sorting/canonicalization step before section assignment.

## Invariants

- `--jobs=1` and `--jobs=N` produce byte-identical compiler outputs and object files (`src/driver/emit.spc`, `src/driver/sched.spc`).
- Cache keys cover all semantic inputs and target flags (`src/driver/tuc.spc`, `src/driver/prelude_image.spc`, `src/ir/chash.spc`).
- `SEC_CHUNKS` layout and ICF folding order depend only on canonical input indices and content hashes, never thread completion order (`src/link/util.spc`, `src/link/link.spc`, `src/link/elf.spc`, `src/link/macho.spc`, `src/link/pe.spc`, `src/link/wasm.spc`).
