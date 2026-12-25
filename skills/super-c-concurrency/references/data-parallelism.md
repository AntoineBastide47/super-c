# Data Parallelism

```superc
// Parallel for loop
parallel for i in 0..1000 {
    process(i);
}

// Parallel iteration over a slice (range-index a Vector to get one)
parallel::each(v[0..n], fn(x: &i64) { process(x); });
parallel::each_mut(v.index_range_mut(0..n), fn(x: &mut i64) { *x += 1; });

// Reduce: identity is a closure (a copied init would double-free owning accumulators)
let total = parallel::reduce(v[0..n], fn() i64 { return 0; },
    fn(a: i64, x: &i64) i64 { return a + *x; },
    fn(a: i64, b: i64) i64 { return a + b; });

// Ordered monoid reduction: forces `Schedule::Static` for non-commutative associative monoids
let summary = parallel::reduce_monoid(v[0..n], fold_fn);
let mapped = parallel::map_reduce_monoid(v[0..n], map_fn);
```

`parallel for` lowers to `std::parallel::data::range(...)` (`import std::parallel::data as
parallel;`, `usize` index). The `fn(..) + Send + Sync` bound rejects data races because a
mutated capture is `&mut`, which is not `Sync`.

## Provably Disjoint Writes in `parallel for` (`std::parallel::disjoint`)

`lower_parallel_for` (`src/hir/lower.spc`) proves disjoint element writes to captured mutable
containers implementing `DisjointBuf` (`SliceMut<T>`, `Vector<T, A>`, `Array<T, N>`,
`StaticVector<T, N>`) and lowers proven writes through a hoisted `DisjointWrite<T>` handle so
borrowck accepts race-free parallel mutation while still rejecting aliasing borrows:

- **Affine / strided:** `buf[a * i + b]` with loop-invariant `a > 0` and disjoint residues `b` (including reverse `n - 1 - i`).
- **Tiled nested loops:** `for j in 0..W { buf[i * S + j] = ...; }` where `0 <= W <= S` (proven constant or identical invariant variable).
- **Distinct witness (`Distinct<usize>`):** `buf[idx[i]]` where `idx` is a verified `Distinct<usize>` (`Distinct::check` validates uniqueness in O(n log n) while preserving input order).
- **Disjoint ranges (`DisjointRanges<usize>`):** `let (lo, hi) = rs[i]; for j in lo..hi { buf[j] = ...; }` where `rs` is a verified `DisjointRanges<usize>`.
- **Combinators:** `disjoint::scatter`, `disjoint::for_ranges`, and `disjoint::for_tiles` expose the same patterns as library helpers.

Also available: `parallel::Monoid` (`empty()` and `combine(self, other)`), ordered chunked
`parallel::reduce_monoid`/`map_reduce_monoid` (and `*_with`, which force `Schedule::Static` so
non-commutative associative monoids match sequential left-to-right folds bit-for-bit),
`parallel::chunks_mut`, `parallel::sections` (fork-join via `Sections::add`),
and `*_with` variants taking `Options` (`grain_size`, `schedule`, `max_workers`, plus
`Options::physical_cores()` and `Options::llc_blocked(bytes_per_elem)`). `Static` splits into at
most 4 chunks per worker (`Dynamic` and `Guided` into at most 1 chunk per worker) and 1 chunk per
16 units (or per `grain_size` when non-zero; set `grain_size: 1` for a few heavy units). Chunk 0
runs inline on the caller while remaining chunks dispatch via a stack-allocated job buffer (up
to 64 submitted jobs) and a lockless task-aware latch. `chunks_mut` uses 1 window per grain;
`sections` claims 1 section per chunk.

## `inline for`

```superc
inline for i in 0..4 {
    process(i);   // unrolled at compile time to 4 copies
}
```

Requires a const-foldable closed range. `break`/`continue` targeting it are rejected. Each
iteration emits `{ const T i = k; <block> }`.
