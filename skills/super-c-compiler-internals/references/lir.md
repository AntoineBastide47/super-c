# LIR

`src/lir/` is the SSA IR below Core IR that feeds the native backends: block parameters (no
phi instructions), machine types only (integers, floats, pointers, vectors of 2 to 64 lanes),
stack slots, calls above the C ABI (aggregates by address with layout records in the body's
pool), 16-byte instructions, and dense `u32` IDs.

## File Map (`src/lir/`)

Inspect individual `.spc` files for pass-level details and constants.

| File | Responsibility |
|---|---|
| `ir.spc` | Core LIR records (`Package`, `Body`, `Sym`, `BodySum`, `Cpu`, `Package.ext_sums`, `TEXT_VERSION`), opcode table and packed 256-byte `OP_FORMS`/`op_form`, block/memory/vector flags (`pkg_internal`, `rare_callee`, `MEM_NONTEMPORAL`, `BLOCK_TILED`, `BLOCK_PREFETCHED`), `SYS_PREFETCH_*`/`SYS_SFENCE`, `zero_one`, builder API |
| `lower.spc` | Core IR to LIR (`Lower::body`, `Lower::glue`), RPO lowering, `tidy`, `forward_slots`, vector lowering, TBAA tags, direct inline lowering of `CP_BOUNDS` stdlib calls (`lower_std_bounds_call`), unconditional slice/`Vector` length range seeding + zero-instruction `Body.field_ranges`/`field_rels` (including multi-limb `UInt<N>`/`Int<N>` upper-limb facts) + `O_ASSUME` (including pure proved `CT_INVARIANT` loop assumptions)/nonnull/noalias/arith/float flags, `-fblock-counts`, `-fbranch-hint-check`, `SC_PROFILE_USE` odds, guarded devirtualization |
| `verify.spc` | Structural verifier (`Verifier::check`: dominance, block-param arity/types, slot bounds/alignment, TBAA tags, reducibility, `pflags`/`seed_ret_*`, `check_ext_summaries`, `check_calls`) and stack-protector analysis (`protected`) |
| `print.spc`, `parse.spc` | Round-trip LIR text printer and parser (optional `lir v1` header, `summary @name` extern summaries; print, parse, print is byte-identical) |
| `config.spc` | Shared LIR target-knob configuration (`configure_target`, `cpu_facts_for`, `inline_budget`, `loop_budgets`, `mark_pkg_internal`, `optimize_package`) used by driver emission, `api::lir`, and `super-c lir` |
| `axioms.spc` | Runtime axiom-checking pass (`check_package`) lowering `O_ASSUME`, entry/return axioms, and extern summaries to cold `O_PANIC` traps and clearing lowered axiom metadata |
| `eval.spc` | Byte-addressed LIR interpreter (`int_fold`, `int128_fold`, `float_op`, C heap/libm/crypto models); shared folding oracle with `opt.spc` |
| `run.spc` | Parallel optimizer job graph (`Run`), Tarjan SCC dependency `levels`, pre-job top-down `pre_rare_callees` and `prop_top_down`, post-opt `BodySum` collection, `strip_post_opt` / `prune_owned`, `trim_tables` (dead dyn table words), `outline_cold`, `const_slots`, `zero_fill_bodies`, `dead_args`, `mark_rare_callees`, `profile_use` |
| `opt.spc` | Single-body dominator-tree GVN, load/store forwarding, join-block load carrying, cold-diamond load PRE, cold-call-aware loop scalar promotion (`promote_places` across `BLOCK_RARE` calls), private-slot/TBAA/`@owned` alias classes, range/order/full `Tnum` (`known_zero`/`known_one`/`tnum_add`)/`StridedCong` alignment/bounds-check coalescing, constant division, ARM64 nibble-mask bitscans (`fold_mask_bitscans`), transparent enum tail forwarding (`forward_tail_enum`), `>= 64 B` `DestField`/`DestBuf` emplacement (`emplace_ext_slot`), if-conversion, jump threading (including `int_bounds`/`nonzero_int` range-aware zero-check threading), static cold-branch inference (`infer_cold_branches`, `FX_SLOW`), dead store/alloc elimination, `heap2stack` promotion (`dead_allocs`, fixed-size and proven upper-bounded dynamic allocations, `phi`/`O_SELECT`, multi-free, `call_no_escape`, bounded `realloc`), dynamic-size read-only heap copy forwarding (`heap_fwd`), `post_loop_cleanup`, `compute_summary`, `dead_args`, `merge_funcs_jobs` (exact + 1-const-diff), `outline_cold_args`, `internalize_and_prune` |
| `inline.spc` | LIR inliner (replaces Core IR inliner in optimizing native builds), level budgets (`SHRINK`/`SIZE`/`SPEED`/`FAST`, plus tighter `X64_SPEED`/`X64_FAST` on `x86_64`, with `X64_FAST` matching `FAST` `sole_loop` ceilings and adding a compact non-loop `leaf_ok` gate), frame-size-guarded (`slot_bytes`) `IL_SOLE` (sole-caller slot/generic/loop limits, higher `-O3` ceilings when combined frame slots stay `<= 2048 B`), lazy `mark_loops`, `slot_params`, `site_assumes` (forwarding call-site scalar/range/relation `O_ASSUME` facts into inlined callees), dispatch-check stripping |
| `promote.spc` | Scalar replacement, partitioned partial SROA, and mem2reg of private slots (`Promoter`), `<= 32 B` aggregate register promotion, slot copy merging |
| `loops.spc` | Loop transforms: `fuse_adjacent` (cross-loop producer-consumer fusion eliminating exclusive stack/fresh intermediate buffers), `final_values`, dead finite-loop elimination, countdown elision, DAG linearization, `prove_nofull` (counted-loop no-grow `Vector::push` proof), `hoist_div_reciprocal` (loop-invariant runtime-divisor Granlund-Montgomery reciprocal hoisting), `normalize_converging` (converging two-pointer `while i < j` normalization and `VK_RADDR` aligned-block early exits), `nest_memory_opt` (loop interchange + 32x32 2D cache blocking/tiling, including BCE-versioned outer nests via monotone guard hoisting), `prefetch_indirect` (24-iteration clamp-free lookahead software prefetch for scalar indirect gather/scatter loops, gated by `Package.sw_prefetch`: on for x86-64 and non-Apple AArch64, off for Mach-O AArch64 and wasm32), full/partial unrolling and small triangular outer-loop peeling (`peel_small_outer`; `exposed` triggers `post_loop_cleanup`), loop vectorization (`vectorize`, `VOP_VDOT` widening byte/`i16` dot reductions with 8x interleave, `VDR_HALF16` blocked split-16 `u32 -> u64` and conditional widening reductions, early-exit vectorization, masked SVE and AVX-512 predicated tails, lane-count reductions), target-specific `loop_budgets` (`x86_64` caps `interleave`/`version_checks`/`unswitch` in `src/lir/config.spc`), bounds-check versioning/elimination and bounded-`O_ADDO` elision using proved `Body.rels`/`field_ranges`/`field_rels` and `O_ASSUME` facts (`prove_bounded_addo`, `all_guards_assumed`, `assumed_rel_holds`), unswitching, rotation, `pointer_ivs` (with `carry_forward`), `bump_loop_ptrs`, `down_counts`, `wide_ivs` |
| `slp.spc` | Bottom-up SLP vectorizer (`Slp::plan`, `emit`) over 8–64-bit lanes for consecutive stores (with coupled-group batching), loads, insert chains, conversion ops, arithmetic/bitwise/integer `min`/`max` reduction trees, and independent `fdiv`/`fsqrt` roots (`fdiv_seeds`), using register gathers (`<= 8` lanes), 8–64 B register permutations, and `O_VEXTRACT` scalar lane extraction (`extract_lanes`) |
| `narrow.spc` | Range-driven integer narrowing (`Narrow`, `Opt::narrow_ints`): 64-bit-bounded RPO interval analysis (`T_I8..T_I128`) with `Tnum` reduced-product bitwise tightening (`tnum_from_urange`), `REF_INNER` view-length and `MEM_RANGE` seeding, unsigned/signed/cross-sign and `T_I128` narrowing, loop accumulator narrowing for wider SIMD lanes, private stack-slot array/`memset` shrinking, `O_SECRET`/ABI/trap guards |
| `pairs.spc` | 128-bit integer lowering to word pairs (`split_pairs`) with proof lemmas against `eval::int128_fold` |
| `wide.spc` | Legalization splitting of vectors wider than `Cpu.vector` into register-wide parts (`split_wide`) |
| `switches.spc` | Switch lowering: linear tables and sub-byte bitmaps (`<= 4`-bit entries) before `switch_lookup`, wider bitmaps (`<= 64`-bit) as fallback, jump-table (including sparse small-span `<= 256` compact tables) and decision-tree helpers |
| `ct.spc` | Constant-time taint verifier (`Check::violations`, error 558) and secret-mark stripping (`Check::strip`) |
| `tv.spc` | Opt-in (`SC_LIR_TV=1`) Alive2-style LIR pass translation validator (`tv::validate`, wired in `run.spc`): concrete `fast_check` pre-filter (acyclic and bounded cyclic scalar bodies), F2-linear/F2-bilinear/lane-uniform wide-SIMD equivalence checkers (`check_f2_linear`, `check_f2_bilinear`, `check_lane_uniform`), and `prove::terms` + `prove::blast` + kernel-checked `prove::sat` for bounded acyclic pure scalar-integer bodies |
| `chash.spc` | 128-bit content hashing (`sym_ref`, `sym_hash`, `body_hash`, `data_hash`) for native keys and optimizer cache |
| `hold.spc` | Per-TU cached held records (facts, `BodySum` summaries, `rare_callee`/`pm_calls`, inlinable optimized bodies via inline payload or `HELD_OC_BODY` reference into `.opt_cache/pack`, free data; `defs`/`add_defs` preserving `used`/`ext`/`pkg_internal`/`cold`/section at `-O0`) so replayed units match cold builds |
| `ocache.spc` | Cross-build optimizer result cache (`.opt_cache/pack`, `index`, `VER = 11`: shared string pool, presence-bitmask `Body`/`Ent` wire format, string-pool GC compaction, read-only `View` for `hold.spc`), dependency tracking via `Reads` (including post-opt `BodySum`), verified by `SC_OPT_CACHE_VERIFY=1` |

Optimization reporting (`--opt-report[=PATH]` / `SC_OPT_REPORT`) collects vectorization, inlining,
and bounds-check outcomes into `src/utils/opt_report.spc` (sorted JSONL, zero change to compiled bytes).
Struct layout reporting (`--layout-report[=PATH]` / `SC_LAYOUT_REPORT`) emits sorted JSONL struct size,
alignment, hole, cache-line crossing, and field-offset records via `src/utils/layout_report.spc` before
`syntax_done` (zero change to compiled bytes).

## Pipeline and Backend Switch

- `cbe::backends_of` assigns `BK_C` and/or `BK_LIR` per module (`BK_LIR` for every module in a native build, or modules named by `SC_LIR`).
- `cemit_package` lowers LIR alongside emission planning using shared liveness, emit order, `InstGraph`, and `Package.lines`.
- `lir_stage` (`src/driver/emit.spc`) runs after `syntax_done`:
  1. Whole-package internalization and dead-body pruning (`lopt::internalize_and_prune`) marks executable-internal symbols (`Sym.pkg_internal`) before optimization.
  2. LIR optimizer (`Run::new`, parallel `Run::job`, `Run::finish`) when `opt-level > 0` (`SC_LIR_OPT` overrides).
  3. Held-record capture (`hold.spc`) into the per-TU cache image.
  4. Constant-time check and secret-mark strip (`ct.spc`) when `std::crypto::secret` is loaded (under `--emit-c`, `@constant_time` bodies compile natively into `__sc_ct.o`).
  5. `SC_LIR` verification/evaluation checks.

## Optimizer Job Order (`Run::new`, `Run::job`, and `Run::finish`)

0. `Run::new` (pre-job top-down pass over `Calls`): `pre_rare_callees` marks `pkg_internal` rare-only callees in `Run.pre_rare` so `Run::job` skips speed-mode unrolling, vectorization, and aggressive inlining on cold callees; `prop_top_down` propagates uniform caller scalar, length, and non-null `O_ASSUME` facts into `pkg_internal` callees.
1. Load lower-level callee summaries through `ocache::Reads` (`load_sums`), then `estimate` (mark `BLOCK_COLD` / `BLOCK_UNLIKELY` rare paths, including `infer_cold_branches` via `call_fx`).
2. Inlining (reusing `Opt::known_acyclic()` for lazy `mark_loops`), `forward_tail_enum`, `Opt::run`, `warm_copies` (second inlining of calls exposed in non-rare blocks), `direct_known` (devirtualized/constant-table calls), and post-inline `dead_allocs` (`heap2stack` while `O_ASSUME` bounds are still live).
3. `return_slot`, `results_in_place` (call-slot copy elision + `>= 64 B` `DestField`/`DestBuf` emplacement), `forward_tail_enum`, `tail_self`, `peel_self`, `narrow_ints`, `split_pairs`, `split_wide`.
4. Loop rounds (`loops.spc`), deferred `post_loop_cleanup` when unrolling exposes slots/branches, rotation, second `split_wide` if needed, `schedule_fp_chains` (hoisting ready `fdiv`/`fsqrt` chains before SLP), `slp`, `unroll_slp_loops` (`LoopOpt::unroll_slp`: post-SLP partial unrolling of small single-block vector loops, with vector tap-load packing on post-increment NEON targets), `promote_places`, `dead_allocs`, `heap_fwd`, fallback `return_slot`, `pointer_ivs` (with `carry_forward`), `bump_loop_ptrs`, `down_counts`, `wide_ivs`, `reassociate` (post-`Opt::run` fold-preserving, latency-aware `O_ADD`/`O_MUL`/`O_AND`/`O_OR`/`O_XOR`/`min`/`max` tree balancing at `nl >= 3` with loop-carried recurrence weighting, upfront `O_ICONST` folding, `FOLD_SHOP`/`FOLD_NOT`/`FOLD_MADD`/`FOLD_ROT`/`FOLD_BFI` preservation, and an `O(N)` fast pre-check), `split_exits`, `schedule_fp_chains`, final `estimate`, and post-opt `compute_summary` (`BodySum` return range, separate return-to-parameter relations `rel0`/`rel1`, nonnull/bool/effect facts).
5. `Run::finish`: `const_slots`, `symbol_tables`, `zero_fill_bodies`, `direct_calls`, `dead_args` (dead-argument elimination on `pkg_internal` callees), and `mark_rare_callees` (tags `pkg_internal` rare-only callees with `Sym.rare_callee`). In `src/driver/emit.spc`, `outline_cold_jobs` is followed by `outline_cold_args` (partial-constant cold calls) and `merge_funcs_jobs` (TUC-safe exact and 1-constant-diff merging).

Bodies in modules with module-level assembly are `sealed` and inline only within their own
module. Jobs read other jobs' outputs exclusively through `ocache::Reads` so the optimizer
cache records every cross-body dependency.

## Constant-Time Check (`ct.spc`)

Runs after optimization when `std::crypto::secret` is loaded:
- Propagates `O_SECRET` taint to a fixpoint across block parameters (cleared only by `O_PUBLIC` / `declassify`).
- Reports error 558 on any secret-dependent branch/switch, memory address/size (including `O_VASTART`/`O_VAARG`/`O_VAEND`), division/remainder, float op (including float-lane `O_VCMP`), atomic, non-plain vector op, syscall, inline assembly (`O_ASM`), indirect call, wide select, secret-mask `O_PANIC`, call to an unverified callee or non-DIT intrinsic, or secret returned outside `Secret` memory.
- Rejects secret reads outside `@constant_time` bodies and any call/address of a C function taking a `Secret` (`Sym.sec`).
- Strips all `O_SECRET`/`O_PUBLIC` markers before codegen.
