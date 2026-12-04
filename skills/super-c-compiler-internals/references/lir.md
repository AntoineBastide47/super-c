# LIR

`src/lir/` is the SSA IR below Core IR that feeds the native backends: block parameters (no
phi instructions), machine types only (integers, floats, pointers, vectors of 2 to 64 lanes),
stack slots, calls above the C ABI (aggregates by address with layout records in the body's
pool), 16-byte instructions, and dense `u32` IDs.

## File Map (`src/lir/`)

Inspect individual `.spc` files for pass-level details and constants.

| File | Responsibility |
|---|---|
| `ir.spc` | Core LIR records (`Package`, `Body`, `Sym`, `Cpu`), opcode table, block/memory/vector flags, `zero_one`, builder API |
| `lower.spc` | Core IR to LIR (`Lower::body`, `Lower::glue`), RPO lowering, `tidy`, `forward_slots`, vector lowering, TBAA tags, `-fblock-counts`, `SC_PROFILE_USE` odds, guarded devirtualization |
| `verify.spc` | Structural verifier (`Verifier::check`: dominance, block-param arity/types, slot bounds/alignment, TBAA tags, reducibility, `check_calls`) and stack-protector analysis (`protected`) |
| `print.spc`, `parse.spc` | Round-trip LIR text printer and parser (print, parse, print is byte-identical) |
| `eval.spc` | Byte-addressed LIR interpreter (`int_fold`, `int128_fold`, `float_op`, C heap/libm/crypto models); shared folding oracle with `opt.spc` |
| `run.spc` | Parallel optimizer job graph (`Run`), dependency levels, `trim_tables` (dead dyn table words), `outline_cold`, `const_slots`, `zero_fill_bodies`, `profile_use` |
| `opt.spc` | Single-body dominator-tree GVN, load/store forwarding, join-block load carrying, cold-diamond load PRE, private-slot/TBAA/`@owned` alias classes, range/order/bounds-check coalescing, constant division, if-conversion, jump threading, dead store/alloc elimination |
| `inline.spc` | LIR inliner (replaces Core IR inliner in optimizing native builds), level budgets (`SHRINK`/`SIZE`/`SPEED`/`FAST`), `slot_params`, dispatch-check stripping |
| `promote.spc` | Scalar replacement and mem2reg of private slots (`Promoter`), slot copy merging |
| `loops.spc` | Loop transforms: `final_values`, full/partial unrolling, loop vectorization (`vectorize`, masked SVE/predicated tails, lane-count reductions), bounds-check versioning, unswitching, rotation, `pointer_ivs`, `down_counts`, `wide_ivs` |
| `slp.spc` | Bottom-up SLP vectorizer (`Slp::plan`, `emit`) over consecutive stores, loads, insert chains, and reduction trees |
| `pairs.spc` | 128-bit integer lowering to word pairs (`split_pairs`) with proof lemmas against `eval::int128_fold` |
| `wide.spc` | Legalization splitting of vectors wider than `Cpu.vector` into register-wide parts (`split_wide`) |
| `switches.spc` | Switch lowering and jump-table/decision-tree helpers |
| `ct.spc` | Constant-time taint verifier (`Check::violations`, error 558) and secret-mark stripping (`Check::strip`) |
| `chash.spc` | 128-bit content hashing (`sym_ref`, `sym_hash`, `body_hash`, `data_hash`) for native keys and optimizer cache |
| `hold.spc` | Per-TU cached held records (facts, inlinable optimized bodies, free data) so replayed units optimize identically to cold builds |
| `ocache.spc` | Cross-build optimizer result cache (`.opt_cache/pack`, `index`), dependency tracking via `Reads`, verified by `SC_OPT_CACHE_VERIFY=1` |

Optimization reporting (`--opt-report[=PATH]` / `SC_OPT_REPORT`) collects vectorization, inlining,
and bounds-check outcomes into `src/utils/opt_report.spc` (sorted JSONL, zero change to compiled bytes).

## Pipeline and Backend Switch

- `cbe::backends_of` assigns `BK_C` and/or `BK_LIR` per module (`BK_LIR` for every module in a native build, or modules named by `SC_LIR`).
- `cemit_package` lowers LIR alongside emission planning using shared liveness, emit order, `InstGraph`, and `Package.lines`.
- `lir_stage` (`src/driver/emit.spc`) runs after `syntax_done`:
  1. LIR optimizer (`Run::new`, parallel `Run::job`, `Run::finish`) when `opt-level > 0` (`SC_LIR_OPT` overrides).
  2. Held-record capture (`hold.spc`) into the per-TU cache image.
  3. Constant-time check and secret-mark strip (`ct.spc`) when `std::crypto::secret` is loaded (under `--emit-c`, `@constant_time` bodies compile natively into `__sc_ct.o`).
  4. `SC_LIR` verification/evaluation checks.

## Optimizer Job Order (`Run::job`)

1. `estimate` (mark `BLOCK_COLD` / `BLOCK_UNLIKELY` rare paths).
2. Inlining, `Opt::run`, `warm_copies` (second inlining of calls exposed in non-rare blocks), `direct_known` (devirtualized/constant-table calls).
3. `return_slot`, `results_in_place` (call-slot copy elision), `tail_self`, `split_pairs`, `split_wide`.
4. Loop rounds (`loops.spc`), rotation, second `split_wide` if needed, `slp`, `promote_places`, `dead_allocs`, fallback `return_slot`, `split_exits`, final `estimate`.

Bodies in modules with module-level assembly are `sealed` and inline only within their own
module. Jobs read other jobs' outputs exclusively through `ocache::Reads` so the optimizer
cache records every cross-body dependency.

## Constant-Time Check (`ct.spc`)

Runs after optimization when `std::crypto::secret` is loaded:
- Propagates `O_SECRET` taint to a fixpoint across block parameters (cleared only by `O_PUBLIC` / `declassify`).
- Reports error 558 on any secret-dependent branch/switch, memory address/size, division/remainder, float op, atomic, non-plain vector op, syscall, indirect call, wide select, call to an unverified callee or non-DIT intrinsic, or secret returned outside `Secret` memory.
- Rejects secret reads outside `@constant_time` bodies and any call/address of a C function taking a `Secret` (`Sym.sec`).
- Strips all `O_SECRET`/`O_PUBLIC` markers before codegen.
