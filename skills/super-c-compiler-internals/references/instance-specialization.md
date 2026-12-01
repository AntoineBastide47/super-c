# Instance Specialization and Re-Lowering

Generic bodies lower once and share that lowering across instances, except when shape depends
on the concrete instance. For full `InstGraph` and reachability mechanics, see
[monomorphization.md](monomorphization.md).

## Per-Instance Re-Lowering Rules

A template body re-lowers under a concrete demand environment (`Lowerer::lower_fn`, before
inlining and drop elaboration) only when marked with:
- **`CoreBody.has_reflect`** (and `has_lists`): unexpanded reflection binder (`inline for`
  over symbolic `fields`/`variants`/`payloads`, const-bound `inline for`, or parameter-indexed
  vector list) -> re-lowers once per instance.
- **`CoreBody.has_zst_cond`**: unfolded `sizeof(T) <op> <const>` branch with unbound `T` ->
  re-lowers once per distinct zero-size argument signature (`lw_cache`, keyed by
  `Mangler::chain_zst_bits`).

No symbolic generic IR is used; both categories stay on per-instance re-lowering.

## Width-Generic Discovery Closure Bound

Speculative `InstGraph` walks (`expand_signatures`, the demand cross product, and expansions of
speculative records) must NOT create aggregate records through computed const arguments
(`folds_const`: `{N + 1}`, `{BITS * 2}`; bare identity `{N}` is allowed). Otherwise
width-generic types (`UInt<{BITS * 2}>`, `Vec<T, {N + 1}>`) chain until the 64M-unit walk
budget exhausts. Demanded bodies that explicitly name a width still create their record.

## Census and Probes

`SC_CEMIT_STATS=1` prints the instance discovery and re-lowering census (`src/emit/probe.spc`,
`driver::emit::cemit_relower_census`):
- `cemit-stage collect: <ms> ms, <n> records (...), <n> bodies walked in <n> rounds` (appends
  `, budget exhausted` on a budget stop).
- `relower-refl` and `relower-zst` regions + per-template instance, re-lowering, identical, and
  retained-KiB counts.
- `SC_BUILD_STATS=-` includes `"relower":{"reflect":N,"zst":N}`.
