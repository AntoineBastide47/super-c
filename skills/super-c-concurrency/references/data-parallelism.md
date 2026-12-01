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
```

`parallel for` lowers to `std::parallel::data::range(...)` (`import std::parallel::data as
parallel;`, `usize` index). The `fn(..) + Send + Sync` bound rejects data races because a
mutated capture is `&mut`, which is not `Sync`.

Also available: `parallel::chunks_mut`, `parallel::sections` (fork-join via `Sections::add`),
and `*_with` variants taking `Options` (`grain_size`, schedule). Calls split into at most 4
chunks per worker and 1 chunk per 16 units (or per `grain_size` when non-zero; set
`grain_size: 1` for a few heavy units). `chunks_mut` uses 1 window per grain; `sections`
claims 1 section per chunk.

## `inline for`

```superc
inline for i in 0..4 {
    process(i);   // unrolled at compile time to 4 copies
}
```

Requires a const-foldable closed range. `break`/`continue` targeting it are rejected. Each
iteration emits `{ const T i = k; <block> }`.
