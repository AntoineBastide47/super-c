# A Code Generator

A native backend turns verified, optimized LIR (`src/lir/ir.spc`, `src/lir/verify.spc`) into
`codegen::obj::Obj` (`src/codegen/obj.spc`). Both arm64 (`src/target/a64gen/`) and x86-64
(`src/target/x64gen.spc`) compile all bodies through a virtual-register pre-RA MIR +
instruction-granular Greedy RA pipeline (`src/codegen/greedy_ra/`; arm64: `a64vmir.spc`,
`a64vmir_isel/`, `a64vmir_emit.spc`, plus post-encode `a64mir/` at `opt >= 2`; x86-64:
`x64mir.spc`, `x64mir_isel/`, `x64mir_simd.spc`, `x64mir_emit/`), sharing
`src/codegen/live/` and `src/codegen/place.spc`. `src/target/wasmgen/` maps values to wasm
locals and structures control flow (`src/codegen/structure.spc`). Under `SC_CG_VERIFY`,
`src/codegen/verify.spc` validates stack-slot alignment/non-overlap, `greedy_ra::verify` validates
both arm64 and x86-64 MIR allocations with a hard refusal gate, and `Shape::verify_shape`
validates wasm CFG shapes. Read the header comment of the nearest backend before implementing a
new instruction set.

## Per-Body Pipeline

1. **Analysis (`Live::run` = `analyze` + `relayout`)**:
   - Backend sets `Live.fold_ops` (`FOLD_*` fusion flags), then runs `Live::analyze`: RPO,
     predecessors, loop nesting, static block frequencies (LLVM-style, rare edge 1/16, loop
     header 8x), rare blocks (`BLOCK_RARE`, skipped under `Live::in_place` for wasm),
     instruction folds, and exact per-value liveness.
   - `Live::relayout` orders blocks (Ext-TSP layout over static or PGO counts, contiguous loops,
     rare/late-frame blocks last) and records folded use lists (`uses_of`) and next-use cursors
     (`Live::advance` after each instruction; eviction prefers clean registers, then farthest next use).
2. **Frame layout (`Live::place_slots`)**:
   - Outgoing stack arguments, LIR slots (small slots `<= 64` B placed before large slots so small
     locals stay in short `[sp, #imm]` range; non-escaping slots with disjoint single-block or
     multi-block CFG live ranges share bytes), spill slots, then callee-saved registers and
     frame pointer.
3. **Virtual-register MIR and Greedy RA (`a64vmir` / `x64mir` + `greedy_ra::solve`)**:
   - Lowers LIR blocks in layout order into target virtual-register MIR (`a64vmir_isel/` or
     `x64mir_isel/`/`x64mir_simd.spc`), runs pre-RA peepholes and shrink-wrap splitting, and
     exports a target-agnostic `RaFunc` to `codegen::greedy_ra::solve` (up to 64 physical
     registers via `RaConfig.fp_base`).
   - `greedy_ra::solve` performs copy coalescing (respecting `RAF_NO_COALESCE` and `vreg_no_csr`),
     rematerialization, spill folding, live-range splitting, eviction, and CSR cost accounting,
     with CFG lattice verification under `SC_CG_VERIFY`.
4. **Post-RA lowering and emission (`a64vmir_emit` / `x64mir_emit`)**:
   - Applies RA edits, runs post-RA MIR peepholes (copy/const/symaddr CSE, store-to-load
     forwarding, dead spill-store elimination, spill-frame compaction, branch threading), and
     emits machine bytes.
   - Calls in rare blocks preserve live values via `greedy_ra` splitting/spilling or `preserve_most`
     cold conventions; safepoint ticks use register-preserving thunks (`place::tick_calls`,
     choosing GP-only thunks when no vector register is live and fusing paired ticks even when
     both return values are used).
   - At `opt >= 2`, arm64 additionally runs the flat-array machine-word pass (`a64mir/`) for
     `ldp`/`stp` pairing, pre/post-index folding, local list scheduling, and cold-only outlining.
5. **`finish` and retries**:
   - Resolve branch fixups, emit relocations, call-frame unwind rows (`OFrame`), and DWARF line
     rows (`OLine`). arm64 retries out-of-range conditional branches; failed shrink-wrap tries
     retry with a normal frame, reusing `Live::analyze` via `Live::relayout`.

**Refusal rule:** any unsupported LIR form must call `refuse` with a reason naming the
function. Never emit wrong machine code.

## Rare Code and Shrink-Wrapping

- `shrinkable` moves the prologue/epilogue onto edges entering/leaving framed blocks
  (`Live::after`, laid out last) when all calls lie in rare blocks or when framed-edge cost is
  cheaper than an entry frame (`Live::frame_half`/`frame_pays`/`frame_keeps`). `place::shrink_close_after`
  absorbs non-entry setup blocks that cannot reach a warm exit, and both arm64 and x86-64 retry
  once via `place::shrink_expand_homeless` when warm code runs out of scratch registers before
  falling back to an entry frame. On arm64 and x86-64 (SysV full, Win64 cold-exit-only), when
  warm code touches local stack slots without a frame pointer read, CSR-only shrink-wrap
  (`warm_sp`) keeps stack allocation at entry and defers callee-saved register saves/restores to
  framed edges (with DWARF CFI on SysV and multi-entry `.pdata`/`.xdata` on Win64).
- Disabled for bodies with stack canaries, slots aligned past 16 bytes, inline asm, return
  addresses, variadics, entry frame use, or arm64 PSTATE.DIT constant-time bodies.
- Microsoft x64 forbids edges from framed blocks back to warm code (unwinder epilogue rule).
- `@cold`, package-internal rare-only callees (`Sym.rare_callee`), and growth slow-path
  (`place::cold_abi`: `__grow_for`, `__rehash_to`) functions emit into cold text sections; rare
  zero-result constant-argument calls (such as panics) share object-local cold thunks
  (`const_call`).

## Values, Views, and Target Folds

- **Types in registers:** integers up to 64 bits and pointers in GP registers; floats and
  register-sized vectors (`vec_homes`) in vector registers; `i128` splits into word pairs
  (`split_pairs`), with multi-word carry chains fused via `FOLD_ADC`. Narrow integer upper bits
  are undefined unless tracked `Va.clean`.
- **Views (`FOLD_VIEW`):** bit-preserving conversions (truncations, ptr/int casts, same-size
  vector casts, zero extensions of `zero_above` values including 32-bit constant non-zero shifts)
  alias their operand (`Live::view`, `Live::seen`, `Live::arg`) with zero registers and zero
  emitted instructions. Reloads bind the full value; `Core::narrow` disables `clean` shortcuts on
  narrower views; `Live::wide` values extend at definition and store 8 bytes wide.
- **Inline block copies/fills (`mem_block`):** constant `memcpy`/`memset` up to 128 bytes
  (`place::MEM_INLINE`; 256 bytes on arm64 and x86-64 for `memset` and non-overlapping `memcpy`,
  128 bytes on wasm32 with SIMD128 `v128.store` or 64 bytes scalar `i64.store`) emit inline;
  overlapping copies (`memcpy.overlap`) load all chunks before storing (never copy overlapping
  enum fields chunk by chunk). Warm variable-size `memset`/`memcpy` call per-object shared SIMD
  leaf stubs in warm `S_TEXT` (`__sc_out.mset0`, `__sc_out.mset`, `__sc_out.mcpy`,
  `__sc_out.mmov`) up to 2048 bytes (`memset` on arm64/AVX2; 1024 bytes on SSE2 x86-64), 512 bytes
  (`memcpy`; 128 bytes SSE2), and 64 bytes overlap-safe (`memcpy.overlap`), falling back to libc
  above that limit. `__sc_out.mset0` takes `(dst, len)` without a zero-byte argument and preserves
  caller-saved GP scratch registers (`rcx, rdx, rsi, r8..r10` on SysV x86-64; `x1..x15` and `x18`
  on ELF arm64) by saving/restoring them around its rare libc `memset` fallback.
- **Hardened atomics (`CG_RELAXED_ACQUIRE`):** when `-frelaxed-acquire` / `-fno-weak-relaxed-atomics`
  or profile `relaxed-acquire = true` is active, LIR lowering (`Lower.relaxed_acquire` in
  `src/lir/lower/`) upgrades `O_ALOAD` (`MO_RELAXED` -> `MO_ACQUIRE`) and `O_ACAS` failure
  ordering (`0` -> `1`, keeping `so >= fo`) before target emission so all native backends emit
  acquire-ordered loads without per-backend special cases (`super_rt.h` applies the same rule for
  `--emit-c` via `SC_RELAXED_ACQUIRE`).
- **Memory values without copies:** a slot's load keeps the slot's bytes, a last-use argument
  passes its own bytes, and a parameter or result can stay in the caller's memory.

## Peephole Rules

- A comparison moves down next to its branch.
- **arm64 (`a64vmir` + `a64gen` + `a64mir`):** pre-RA virtual-register MIR (`a64vmir_isel/`:
  `tst` for power-of-two bounds, `eor` for the top bit, zero-register stores, CFG-wide narrow
  zero-extension elision via `Core::plan_clean_z`, IPRA `populate_mir_ipra`, flag/cmp/branch
  fusion, `pre_ra_opt`), 64-register Greedy RA (`greedy_ra/`), post-RA MIR peepholes
  (`a64vmir_emit.spc`: copy/const/symaddr CSE, STLF, dead spill-store elimination, spill-run
  `ldp`/`stp` pairing, branch threading), and at `opt >= 2` a flat-array machine-word optimizer
  (`src/target/a64mir/`: copy/zero prop with bitmask `copy_roots`/`copy32_srcs`,
  branch-narrowed `zbits`, dead-write elim, flag/branch/`ccmp` fusion, store-to-load fwd/CSE,
  packed `u64` `decode_*_ldst_packed` fast paths, store-fwd-guarded `ldp`/`stp` pairing incl.
  `[x29, #-off]`, pre/post-index folding, local list scheduling, per-CSR shrink-wrap, cold-only
  outlining skipping loop blocks).
- **x86-64 (`x64mir` + `x64gen`):** pre-RA virtual-register MIR (`x64mir_isel/`, `x64mir_simd.spc`:
  `preserve_most`, aggregate relay/`res_sroa`, direct reg-return SROA, jump tables, TSO atomics,
  SSE/AVX2/AVX-512 SIMD + `vinsert`/`vextract`, `T_I128` arithmetic, BMI1/BMI2,
  `MI_BT_RR`/`MI_BT_RI`, local-exec TLS, 2-LEA `ptradd`, tick thunks, IPRA `populate_mir_ipra`,
  load/cmp/test/select fusion + `FOLD_CMP_CROSS`, `z32` elision, `pre_ra_copy_prop`,
  `pre_ra_commute_swap`, pressure-bounded LICM, remat/`MI_LEA` sinking, scheduling, two-addr split,
  multi-entry `pre_ra_shrink_split`), Greedy RA (`greedy_ra/`: coalescing, `RAF_NO_COALESCE`,
  `vreg_no_csr`, remat, `MI_COPY`/ALU spill folding, lazy `build_split_cfg` splitting, eviction,
  CSR relocation, outlined slow passes, binary-search `ranges_overlap`, in-place `phys_assign`, CFG
  verifier), and post-RA MIR peepholes (`x64mir_emit/`: tied-reload retargeting, copy/const prop,
  `xmm_zero`, `lea` fusion, multi-pred/STLF fwd, dead spill-store elim, flag reuse & `setb -> adc/sbb`,
  Pass 2.9 copy retargeting, Pass 3 `and->test`/`sub->cmp`/load+movzx, Pass 3b edge `MI_MOVI` hoist,
  Pass 3.4 spill-RMW & `testw` LCP fix, `wide_live`, Pass 4 threading & loop-latch `post_ra_layout`,
  `cf_live` `incl`/`decl`, spill compaction, monotonic shrink-wrap / `warm_sp`, `noret_rels`).
- **Shared post-RA / post-emission:** redundant copy-backs are skipped; post-RA `codegen::postreg`
  (`src/codegen/postreg.spc`) runs CFG spill forwarding, constant/symbol-address CSE (`cse_mats`),
  and partial spill-frame compaction (`plan_spill_compact`) for `a64mir`;
  post-emission `codegen::postcfg` (`src/codegen/postcfg.spc`) runs branch threading/cleanup, trace
  block reordering, and within-function tail merging on both arm64 (`a64gen/`) and x86-64
  (`x64gen.spc`).

## Target-Specific Folds and Notes

Read the target `.spc` file for full tables:
  - **arm64 (`a64gen/`, `a64vmir_isel/asm_lower.spc`):** cold-block tail sinking (`sink_cold_blocks`, preserving shrink-wrap
    `after` partitions), load/store pairing (`pair_next`, up to 7 pure scalar ops) with
    partial-store forwarding hazard guards (`store_fwd_hazard`), compact 1-byte rodata word-offset
    jump tables (with wide-table retry), `VOP_VDOT` widening dot reductions (`udot`/`sdot`),
    `FOLD_XUSE`/`FOLD_XIDX` extended operands, `FOLD_CCMP`
    chains, `FOLD_FJOIN`, multi-use `FOLD_LANE_MUL` (scalar and lane-extract indexed `fmul`/`fmla`), SVE predicated `FOLD_PRED`, register-saved PSTATE.DIT save/set/restore for
    `@constant_time`, direct and indirect sibling tail calls (`b`, `br x16`, and `-fno-plt` GOT
    jumps; guaranteed in all profiles for `@tail_call`, refusing non-register arguments).
  - **x86-64 (`x64gen.spc`):** `Code::relax` short jumps + adaptive 1/2/4-byte zero-relocation
    rodata offset jump tables, `VOP_VDOT` widening dot reductions (`vpdpbusd` on AVX-VNNI/AVX-512-VNNI,
    `vpmaddubsw`/`pmaddwd` fallback on SSSE3/AVX2), `FOLD_LDOP` right
    memory operands, `FOLD_VLDOP` memory-source `vbroadcastss`/`vbroadcastsd`, AVX-512 `Live.evex_bcst`
    embedded `{1toN}` broadcasts (`evex_rm_bcst`), `FOLD_ZLANE`, `FOLD_VCMEM`, `FOLD_LEA`, AVX-512 predicated `FOLD_PRED`
    masked loop remainders up to 64 bytes (`vpred`), VEX encoding across all SSE ops and
    intrinsic templates in AVX2 bodies (`Code.vex` + `vzeroupper`), EVEX-safe float sign reads
    (`movq`/`movd`), innermost 16-byte loop alignment (including `@cold` functions), `Package.fit_lines` 64-byte line placement for small functions and call-bearing
    loops on ELF/COFF, direct and indirect sibling tail calls on SysV and Win64 (SEH-valid
    `REX.W jmp r64` on Win64; supports outgoing scalar/`i128`/float/pointer stack arguments on
    non-variadic calls when outgoing stack bytes `<=` caller incoming stack bytes; guaranteed in
    all profiles for `@tail_call`).
  - **Wasm32 (`wasmgen/`):** `VOP_VDOT` widening dot reductions
    (`i32x4.relaxed_dot_i8x16_i7x16_add_s` on `relaxed-simd`, `extadd_pairwise` on `simd128`),
    inline 64-bit checked multiply (`mulo64`, no `__mulodi4`/shadow-stack), `Isa.fill_inline`
    for constant-size `O_MEMSET`/`O_MEMCPY` up to 128 B with SIMD128 (64 B scalar) including
    overlap-safe `MEM_OVERLAP` copies via `fill_mem`/`copy_mem_ex` before `memory.fill`/`.copy`,
    and `@tail_call` direct/indirect returns via `return_call` (`0x12`) / `return_call_indirect`
    (`0x13`) with `+tail-call` in `wasmobj.spc`.
  - **Assembly (`src/target/assembler.spc`):** module-level and inline `O_ASM` assemble via
    the ISA tables; `.alt_entry` marks secondary function entries (`SF_ALT`).
  - **Scalar copy levels:** see `super-c-compiler-internals` (`references/simd-backends.md`).

## Calling Conventions

Convention modules (`src/target/sysv.spc`, `win64.spc`, `aapcs64.spc`, `wasmabi.spc`) fill
`src/codegen/abi.spc` layouts:
- Internal Super-C functions not C-reachable (`place::sc_conv`: not `ext`, not `@export`/`@used`,
  no custom section) use Super-C's own convention:
  - Across arm64 (AAPCS64), Linux x86-64 (SysV), and Windows x86-64 (Win64), non-variadic,
    non-`preserve_most` internal functions (`place::sc_wide_ret`) return 17 to 32 byte aggregates
    in up to 4 registers (`x0..x3` on arm64 for non-HFAs; `rax/rdx/rcx/r8` and `xmm0..xmm3` on
    SysV x86-64; `rax/rdx/rcx/r8` and `xmm0..xmm3` for all-float eightbytes on Win64;
    `Isa.ret_regs = 32`, `CallConv.c_ret_regs = 16` or `8`).
  - Under Microsoft x64, internal functions also pass and return 1 to 16 byte (including odd-sized)
    aggregates in 1 to 2 registers (GP or `xmm0..xmm3` for pure-float eightbytes) and pass
    17 to 32 byte all-float aggregates in `xmm0..xmm3` (`w64::classify`'s `sc`).
  - Under Wasm32 (`wasmabi.spc`, `wasmobj.spc`, `wasmgen/`), non-C-ABI internal functions
    promote `<= 32 B` `sret` aggregates of up to 4 scalar fields to Wasm multi-value returns and
    flatten fixed `1–16 B` aggregate parameters (up to 4 scalar fields) into `P_MULTI`
    multi-value parameters, keeping non-escaping reads in parameter locals (`can_par_local`).
  - Address-taken `sc` functions receive object-local C-ABI thunks (`w64::thunks`: `.msabi` on
    Win64, `.cabi` on SysV, AAPCS64, and Wasm32 `THUNK_WASM`) during `native::prepare`; C-ABI
    functions tail-calling an internal callee whose aggregate return ABI differs align that
    callee to C-ABI via `w64::align_cabi_tail_callees` (`ret_abi_differs`).
- On arm64 and x86-64 (SysV and Win64), non-C-reachable `place::cold_abi` functions without
  `Sym.no_pm` (set by `outline_cold` on noreturn/immediate-return regions) use `preserve_most`
  (`place::preserve_most`): the callee saves extra scratch registers (`x2..x15`/`q8..q29` on arm64;
  `rcx`/`rsi`/`rdi`/`r8..r11` + `xmm2..xmm15` on SysV x64; `rcx`/`r8..r11` + `xmm2..xmm5` on
  Win64), avoiding caller spill stubs around cold calls, and is excluded from 17 to 32 byte
  register returns so `pm_clob` stays narrow.
- Non-C-ABI functions (`preserve_most` and functions whose `sc` layout differs from the platform
  C ABI) emit `DW_AT_calling_convention (DW_CC_nocall)` in DWARF (`src/codegen/dwarf.spc`).
- `i128`/`u128` pass as C `__int128` (`abi::int128`, 16-byte aligned).
- Never read a late call operand (indirect target, post-setup address) from an argument
  register written by argument moves (x86-64 excludes them via `late`; arm64 moves them via
  `late_away`/`late_back`).
- Verify every ABI class against a C driver in `tests/codegen/native_test/`.

## Instruction Set Parts

| Part | Models | Role |
|---|---|---|
| Encoder | `src/target/a64.spc`, `x64.spc`, `wasm.spc` | Instruction encoders, `R_*` relocation kinds, field-rule proof lemmas |
| Instruction table | `src/target/a64tab.spc`, `x64tab.spc`, `wasmtab.spc` | Canonical encoder/decoder rows |
| Assembler / disassembler | `src/target/a64asm.spc`, `x64asm.spc`, `wasmasm.spc` | Platform-syntax assembly/disassembly from the table |
| Intrinsics | `src/target/intrin.spc`, `a64intrin.spc`, `x64intrin.spc`, `wasmintrin.spc` | C intrinsic templates generated by `scripts/intrin/gen.py` |
| Context switch | `src/target/ctxswitch.spc` | Per-target coroutine switch and trampoline assembly |
| Runtime routines | `std/rt/builtins.spc` | 128-bit compiler-rt routines where libc lacks them |

`tests/codegen/asm_test.spc` checks every table row's encode/decode/disassemble round-trip.

## Order of Work for a New Instruction Set

1. Encoder and instruction table, with `asm_test.spc` coverage.
2. Calling convention module.
3. Code generator in stages: integer arithmetic/branches/loops, C ABI calls, loads/stores/slots,
   floats, `i128`, overflow ops, atomics, vectors, system ops, inline asm (add `native_test`
   cases with a C driver for each group).
4. Relocation kinds in the object writer ([object-and-linker.md](object-and-linker.md)).
5. End-to-end test corpus and target CI lane.
