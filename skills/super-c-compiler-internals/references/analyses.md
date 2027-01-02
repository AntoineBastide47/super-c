# Analysis Inventory

Durable, cross-pass, and reusable analyses across the compiler pipeline, where each result
lives, and what invalidates it. Read the relevant phase before adding a traversal, analysis,
table, or pass (`super-c-task-discipline`,
[duplicate-analysis.md](../../super-c-task-discipline/references/duplicate-analysis.md)). Keep this file focused on reusable facts
and update it when adding, moving, or removing one; inspect the `.spc` files for local
single-call helpers.

## frontend / driver / lint (before or outside `cemit_package`)

| Fact | Producer | Stored in | Valid until |
|---|---|---|---|
| `parallel for` disjoint-write proofs (`affine`/`tiled`/`distinct`/`ranges`) | `lower_parfor_disjoint` (`src/hir/lower.spc`) | rewritten HIR `DisjointWrite<T>` bindings | end of HIR lowering |
| TCB audit inventory (`unsafe`, `extern`, `@trusted`, `@unsafe`, `asm`, volatile) and package capability/trusted-code checks | `audit::run_audit`, `check_no_trusted_code`, `check_forbid_capabilities` (`src/driver/audit.spc`) | `AuditReport` / compile diagnostics | end of check or `audit` command |
| Concurrency lint checks (unbounded `Free::free` waits, cancel/close spin loops) | `lint_conc::check_module` (`src/driver/lint_conc.spc`) | module `Errors` warnings | end of `lint_package` |
| Unsafe pattern lint checks (non-escaping `as_ptr`/`as_mut_ptr` locals, inline raw-pointer slice access, `simd::load_unaligned`/`store_unaligned` on sliceables) | `lint_unsafe::check_module` (`src/driver/lint_unsafe.spc`) | module `Errors` warnings | end of `lint_package` |
| Stylistic lint checks (5000-line file cap and naming conventions for constants, functions, parameters, variables, modules, and types) | `lint_style::check_module` (`src/driver/lint_style.spc`) | module `Errors` warnings | end of `lint_package` |
| Canonical doc-comment extraction (module header, `///` blocks, lead-ins, intra-doc links, fenced Super-C blocks) and doc lints (`lint --docs`, `doc --check`) | `doc::extract::extract_decl_doc` / `extract_module_header` (`src/doc/extract.spc`), `lint_doc::check_module` (`src/driver/lint_doc.spc`) | `DocComment` / module `Errors` warnings | end of query or `lint_package` |
| Contract-aware public API snapshot and semver diff | `api_diff::dump`, `api_diff::diff` (`src/driver/api_diff.spc`) | JSON API dump / `DiffReport` | end of `api` command |

## borrow (`borrowck_all`, before `cemit_package`)

| Fact | Producer | Stored in | Valid until |
|---|---|---|---|
| Std modules imported only by prelude (`std::spec::seq`) | `Package::index_pl_deps` | `PkgIndex.pl_dep` | next index build |
| Reachable lazy std bodies | `bc_std_closure` | `irl::Keep` | end of `borrowck_all` |
| Move paths, CFG/RPO, body facts, loans, move/init dataflow, E0507-consumed `unsafe` spans | `BorrowCtx` (`src/borrowck/`) | `BorrowCtx` per body; `Ast.unsafe_e0507_used` per module | next body (`unsafe_e0507_used`: end of `lint_package`) |

## prove (`prove::check_kept`, after recursion check)

| Fact | Producer | Stored in | Valid until |
|---|---|---|---|
| Call-graph SCCs of kept bodies | `ir::recursion::kept_graph` | `Shared.scc` | end of `check_kept` |
| Core CFG, RPO, loop headers/blocks | `ir::facts::Facts` (reused) | `Prover`'s `Facts` per body | next body |
| Tracked/escaped locals, `&mut` slots, struct invariant locals, `@owned` pointers, `@counter` types | `Prover::scan_tracked`, `inv_scan`, `own_scan`, `counters_of` | `Prover` per body (`ctr_ty`, `cell_free`, `conf_memo` per prover) | next body (`*_ty`/`memo`: build) |
| Hash-consed terms, linear forms, choices, float shapes | `Terms::make` (`src/prove/terms/`) | `Prover.tm` | `Terms::clear` / next body |
| Proved checks, call bounds/no-panic, arith/float/dead-switch facts, parameter/invariant/wide-int facts | `Prover::note_check`, `ir::contracts::skip_contracts` / `extract_struct_inv` (cached per invariant in `emit.spc`), `note_kept_wide_ranges` (`src/driver/emit/prove.spc`) | `Prover.facts` (`PROVEN` twins, `Rvalue.pflags`, `Terminator.proved`, `body_flags`, `ret_flags`, `float_params` in `Keep`), `CoreBody` `entry_*`/`noalias_params`/`field_facts` | build / body (`check_kept` returns early when every module hits proof cache) |
| Raw-pointer-reading invariants and reached spec functions | `prove::omi_set_of` (`src/prove/prove/driver.spc`) | `Shared.omi` | end of `prove_cached` / `check_kept` |
| Module and per-item (`DefId`) proof keys, canonical Core IR body/contract/shell/non-fn hashes, CTFE value/eval deps, and body read dependencies | `ir::chash::body_hash` / `contract_hash` / `build_sym_map` / `nonfn_mod_hash` (`src/ir/chash.spc`), `prove_keys` / `std_full_keys` / `prove_cached` (`src/driver/emit/prove.spc`; `PROVE_CACHE_VERSION`, narrowed `is_prover_module`, `tuc::canon_module_hash` for non-std), `tuc::ce_mod_vals` / `body_evals`, `Prover::note_read` | `__sc_prove`, per-module `__sc_prove_items_<mh_id>`, `<cache>/.prove/`, and read-only bundled `prove/` (`SC_STD_PROVE_DIR` / `<std_root>/prove`, sealed with `!end <hash>`) | change of any listed input |
| LSP incremental proof reachability, cache, and resumable state | `lsp::analysis::prove_reach`, `prove_module` | `Package.prove_cache`, `prove_resume`, `prove_owed` | next module check or edit |

## lower (`cemit_package`, `B_PLAN` to `S_LOWERED`)

| Fact | Producer | Stored in | Valid until |
|---|---|---|---|
| Core CFG, RPO, idom, flat stdlib `SBK_*` table (shared by BCE and H2S) | `ir::facts::build_cfg`, `bce::run_track`, `h2s::run_with_fx`, `Bce::init_sbk` / `sbk_of` | `Facts` per body (handed off from BCE to H2S when CFG is unchanged); `Bce.sbk_mod_off` / `sbk_mod_len` / `sbk_flat` per worker | BCE folds an edge (`sbk_*`: package) |
| Parameter capture / return alias / returned view-length summaries (refs, pointers, and prelude views `Slice`/`SliceMut`/`str`) | `ir::capture::CaptureStore::build` | `Package.cap_store` | end of `cemit_package` |
| C control-flow shape (RPO, idom, postdom, loops) | `emit::cflow::build_into` | `CEmit.cf_ext` (C backend only) | next body |
| Training profile counts (`SC_PROFILE_USE`) | `lir::ir::profile_parse` | `Lower.prof` -> `lir::run::profile_use` | whole build |
| Live dyn table words and external `dyn` escapes | `Lower::dyn_use`, `lhold::add` | `Package::dyn_used`, `dyn_own`, `dyn_tabs` | `Package::trim_tables` |
| LIR lowering CFG, dominators, address exposure, arg modes | `Lower::cfg`, `dominators`, `scan` | `Lower` per body | end of `Lower::body` |
| Lowering type/field/enum/layout/`@owned`/frozen caches | `Lower::ty`, `fields_of`, `enum_of`, `layout_of`, `owned_of`, `frozen_top` | `DropCtx.lc` (`LCaches`) | whole build |
| Type layout service cache (size, align, offsets) | `ir::layout::Svc` | per `Svc` owner (`Mangler`, `Lowerer`, `Interp`) | whole build |
| Per-TU declaration shapes, canonical AST hashes (`dep_hash` signature early cutoff / `body_hash_sid`), Merkle reachability hashes, CTFE read/value deps | `tuc::shapes`, `tuc::canon_fn_hash`, `InstGraph::reach_hashes`, `Interp::note_read`/`val_note` | `Tuc.sh`, `Package.ce_reads`/`ce_vals` | end of `cemit_package` / build |
| Native object content keys and byte hashes | `nat_piece_key` (`lir::chash`) | `NatObj.key`, `__sc_native_keys` | input change |
| Per-body CPU feature facts and package max vector width | `CEmit::body_cpu`, `cemit` setup | `Body.cpu`, `lir::Package.vec_max` | body / build |

## optimize (`lir::opt` `Run`)

Per-package facts (`Run::new`, chunk-parallel collection with serial effect fixpoint):

| Fact | Producer | Stored in | Valid until |
|---|---|---|---|
| Call sites, identical instance body classes (`duplicates`), Tarjan SCC call-graph levels/job edges | `calls_of`, `duplicates`, `levels` | `Calls`, `Run.dup`, `Run.level`/`edges`/`order` | end of run / build |
| Interprocedural memory effects, escaping parameters, and post-opt return summaries (`BodySum`) | `effects`, `own_effects`, `own_escapes`, `Opt::compute_summary` | `Sym.fx`, `Sym.esc`, `Run.wargs`, `Package.sums` / `Reads::summary` | end of build (`dead_args` updates `wargs`) |
| Whole-package internal/rare-callee flags and top-down scalar/length arg facts | `internalize_and_prune`, `prop_top_down`, `mark_rare_callees` | `Sym.pkg_internal`, `Sym.rare_callee`, `Held.pm_calls`, entry `O_ASSUME` | end of build |
| Inliner shape, finished body facts, and precomputed loop symbol tags | `Run::new`, `il::facts` | `Run.shape`, `Run.ok`, `Run.sym_vec` / `sym_vfn` / `preempt_sym` / `cancel_sym` | end of build |
| Body-to-symbol owner table | `Package::body_owners` (`src/lir/ir.spc`) | `Vector<u32>` shared across `Run::finish` (`*_with_owners`) and `native.spc` | symbol/body detach |
| Optimizer cache symbol/body/output hashes | `lir::ocache::Cache` | `Run.oc`, `.opt_cache/pack` and `index` | next optimizing build |

Per-body `Opt` bitmask hierarchy (`Opt::tables(pk, b, want)` computes missing bits lazily; `kept`
uses `KB_CFG`/`KB_PREDS`/`KB_INSTS`/`KB_DOM`/`KB_NEST`/`KB_MEM`/`KB_SLOTS`; CFG mutations call
`forget`/`bump_ep` resetting `kept = K_NONE`, while instruction-only passes and CFG-preserving
`rebuild_with` call `forget_insts` to keep `KB_CFG | KB_PREDS | KB_DOM | KB_NEST` live;
`run_dirty`/`run_light`/`post_cfg_tail` gate post-walk phases by dirty kind; a pass returning
`false` leaves the body unchanged and stamps its `cl_*` epoch):

| Level / Fact | Producer | Stored in | Valid until |
|---|---|---|---|
| Body mutation epoch and per-pass no-op stamps | `Opt::bump_ep`, `forget`, `save_tables`/`restore_tables` | `Opt` (`ep`, `saved_ep`, `cl_prom`, `cl_places`, `cl_thread`, `cl_dedup`) | next body mutation (`bump_ep` / `forget`) |
| `K_CFG` (`KB_CFG`): CFG successors, RPO order, exact cycle flag (`cfg_cyclic`) | `Opt::cfg` | `Opt` (`succ_at`, `succs`, `order`, `rpo`, `cfg_cyclic`); reused by `estimate`, `graph`, `narrow_ints`, `split_pairs`, `split_wide`, `Inliner::plan` (`known_acyclic()`), `compute_summary` | CFG change (`forget_insts`, `walk`, CFG-preserving `rebuild_with`, and no-op `thread` keep live) |
| `K_GRAPH` (`KB_PREDS \| KB_INSTS`): predecessors, block map, operand CSR, reader counts, body op/ext bitmasks | `Opt::pred_lists`, `block_map`, `operands`, `Opt::readers` | `Opt` (`pred_at`, `preds`, `blk_of`, `ops*`, `icount`, `body_ops`, `body_ext`); reused by `narrow_ints` and O(1) pass pre-filters | instruction change (`KB_PREDS` survives `forget_insts`; `thread` updates in place) |
| `K_DOM` (`KB_DOM`): dominator tree pre/post numbers and `idom` | `Opt::dominators` | `Opt` (`dpre`, `dpost`, `idom`); reused by `narrow_ints` | CFG change (`forget_insts` and `post_loop_cleanup` keep live) |
| `K_NEST` (`KB_NEST`): loop nesting, preheaders, loop blocks | `Opt::nest` | `Opt` (`inner`, `lparent`, `preh`, `lb_at`, `lbs`); reused by `narrow_ints` | CFG change (`forget_insts` and `preheaders` keep live) |
| `K_MEM`: private slots, alias classes, `@owned`/scope roots, block/loop writes & tags, per-inst slot escape events (`sl_ev_*`) | `Opt::memory`, `Opt::privates` | `Opt` (`pder`, `sclass`, `okeys`, `obits`, `bw`, `bt`, `sl_ev_*`, ...) | any change (`rebuild_with` keeps across `live_walk`) |
| `K_SLOTS`: slot base, offset, escape (`slot_escapes` reuses `sl_ev_*`), copy writes | `Opt::slot_writes` | `Opt` (`sbase`, `soff`, `sl_*`; reused by `slot_read_val` during `live_walk`) | any change |
| Rare blocks and loop weights | `Opt::estimate`, `Opt::weigh` | `BLOCK_RARE` on body, `Opt` | block/edge change |
| Scoped order/range/`Tnum` (`known_zero` + `known_one` + carry-aware `tnum_add`)/`StridedCong` alignment/join facts and dominator-diamond `O_ICMP` jump-threading during walk | `Opt::order_facts`, `note_kzero`, `note_kone`, `tnum_add`, `tnum_of`, `implied_icmp`, `param_bounds`, `join_out`/`join_in` | `Opt` scoped tables (`rel`, `ub`, `kzero`/`kone`, `jfacts`) | scope / walk end |
| Slot read/dead-write liveness (`path_dead`) | `Opt::slot_reads`, `path_dead` | `Opt.sread`, `strk`, `suse` | next rebuild |
| Loop-transform shapes, latches, value read counts | `LoopOpt::shape`/`candidates`, `lu::loop_latches`, `lu::piv_count` | `LoopOpt` / pass locals | loop transform / pass |
| Constant-time taint (`lir::ct`, post-opt) | `Check::violations`, `Check::strip` | `Check.taint`, `Check.rep` | body end |

## codegen (`native_plan` to `S_GENERATED`)

| Fact | Producer | Stored in | Valid until |
|---|---|---|---|
| RPO, predecessors (CSR), loop nesting, frequencies, rare blocks, folds (`FOLD_VIEW`, `FOLD_ADC`, `FOLD_PAIR`, `FOLD_TRUNC_ONCE`), use counts | `Live::analyze` (`src/codegen/live/core.spc`) | `Live` | end of function (survives retries) |
| Block layout, live ranges, next-use cursors, folded operand CSR | `Live::relayout` (`layout`, `ranges`), `Live::layout_only` (`a64gen` before greedy RA, skips `ranges`), `place::partition_after` (shrink-wrap `after` retry without re-running `layout`) | `Live` (`pos`, `end`, `ua`/`un`/`uv`, `next`) | layout change (`after`) |
| Frame slot live spans and shared offsets | `Live::place_slots` | `Live.spans`, generator `slot_off` | body |
| Top-down call-register pressure & hotness avoidance masks (`ipra_avoid`) | `codegen::reggraph::compute` (`src/codegen/reggraph.spc`) | `Package.ipra_avoid`, copied into `Live.avoid` | module emission |
| Post-RA CFG physical-register liveness, spill forwarding/CSE, dead spill-store elim, const/symaddr CSE (`cse_mats`), partial spill-frame compaction (`plan_spill_compact`), dead pure copy elim, `used_regs`/`live_slots` summary | `codegen::postreg::solve`, `solve_with_new_csr`, `plan_spill_compact` (`src/codegen/postreg.spc`), called by `a64mir` | `PostBuf` (`l_in`/`l_out`, `sp_in`/`sp_out`, `act`, `used_regs`, `live_slots`) | before `finish` |
| Instruction-granular 64-register virtual-register Greedy RA (coalescing, splitting, remat, spill folding, eviction), acyclic hint-aware linear-scan fast path, and CFG lattice verification | `codegen::greedy_ra::solve`, `solve_with` + reusable `RaScratch` (`src/codegen/greedy_ra/solve.spc`, `fast.spc`), `verify`, called by `a64gen` (`a64vmir`) and `x64gen` (`x64mir`) | `RaFunc`, `RaResult` (`inst_rd`/`inst_wr`, `edits`, `slot_off`, `used_csr`), `RaScratch` | before `a64vmir_emit::apply_ra` / `x64mir_emit::apply_ra` |
| Post-emission CFG branch threading, trace block ordering, and tail-merge bucketing | `codegen::postcfg` (`resolve_fwd`, `plan_order`, `tail_bkey`/`tail_push` in `src/codegen/postcfg.spc`), called by `a64gen` and `x64gen` | ISA branch/tail buffers | end of `finish` |
| Narrow zero-extension CFG fixpoint (`clean_z`) | `place::Core::plan_clean_z` (`src/codegen/place.spc`) | `Core.clean_z` | body |
| Special op flags, stack canary, ABI call layouts, intrinsic templates, object symbols | `lv::op_flags`, `lver::protected`, `cc::classify`, `intrin::of_symbols`, `osym_of` | `Gen` (`place::Osyms` pooled per object) | body / object |
| Wasm structured control flow (idom, loop headers, forward edges) | `codegen::structure::Shape::run` | `Shape` | body |

## publish, sync, link

| Fact | Producer | Stored in | Valid until |
|---|---|---|---|
| Object bytes (in-memory or streamed) | `nat::object_with_scratch` | Disk builds stream `.o` directly (`NatObj.written`, `NatObj.bytes` empty) and evict LIR body code (`Body::release_code`); in-memory builds hold `NatObj.bytes` -> `lu::Mem` | link finishes |
| Per-TU cache image and optimizer cache | `driver::tuc`, `lir::ocache` | `.tu_cache`, `.opt_cache/` | next emitting/optimizing build |
| Workspace incremental image | `driver::ws_image` (`src/driver/ws_image.spc`) | `.ws_image`, `.ws_objs`, `.ws_dirty` | next incremental native build (validated by Gates 1 to 3) |
| Parsed objects, split sections, live/address-taken parts, ICF classes | linker `parse_object`, `split_sections`, `mark_live`/`collect`, `fold_code` | linker state (`ISec.fold`, `IFunc.fold`) | end of link |

## Known Recomputations

Do not copy these patterns into new code; remove each entry when fixed:

- **borrow / prove / lower**: contract-site blocks are re-marked by each reader (`ir::site_mark`).
- **lower**: native builds still render C text for constants/statics/aggregate definitions/extern checks and re-spell callee symbols per calling module; `dead_stores` scans back per storage end.
- **optimize**: `LoopOpt` re-analyzes rejected loops across rounds and has four exit-test decoders (`cf_test`, `trip`, `counted_by`, `checks`); `Slp::plan` builds its own in-edges; `return_slot` rebuilds operand lists after a rebuild; `only_use`/`only_in`/`only_step` scan whole bodies per query.
- **codegen**: `Live::rare_blocks` recomputes rare-block dominance when any reachable block carries `BLOCK_RARE` (fast-exits when none do); unowned package data (string literals) emits weak copies per object; `a64gen` and `x64gen` keep parallel copies of target-dependent register allocation helpers.
- **link**: linkers re-parse in-memory objects; the four linkers repeat `global` and `out_section`; `fold_code` re-resolves relocation targets for hash-colliding parts.
