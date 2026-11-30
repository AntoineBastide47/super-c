# The target table

`src/target/table.spc` is the only source of target facts. A target is a row of `TARGETS` built by
`targets()` from five parts, each a row of its own table:

| Part | Table | Holds |
|---|---|---|
| `Isa` | `ISAS` | `@arch` name, pointer size, feature model (`fn_features`, `levels`, `ext_flags`), `vector_bytes` (0: the LIR vectorizer stays off), `vector_ops` (how vectors convert and shift by vector amounts: 0 lane by lane, 1 in registers but some, 2 each; `lir::ir::Package.vops`), `mul_high`, `wide_counters` (a 32-bit operation clears the bits above and an address takes no zero-extended 32-bit index, x86-64: `lir::ir::Package.wide_ivs`), the vector register facts the loop vectorizer reads (`vector_sat`, `vector_absd`, `vector_bits`: the lane sizes of `clz`, `popcnt` and `bswap` in registers; `mask_bits`: a byte lane mask to bits in one instruction; `cmp_bits`: the bits of a lane comparison in an operation no longer than the lane masks' AND and sum (x86-64 MOVMSK, wasm32 `bitmask`; false on arm64, and separate from `mask_bits` because a scan's bits by `bitmask` cost an arm64 host of wasm32 more than the nibbles); `vector_perm3`: the instructions of a permutation of up to three vectors, 0 for none; `lane_mem`: one instruction reads or writes one lane of a vector at an address (wasm32 `v128.load32_lane`), else a masked access of lane 0 alone becomes the lane's scalar load or store (`lir::opt` `lane0_access`); `vminnum`: how a minimumNumber or maximumNumber of float vectors computes in registers (a reduction's lanes, and the `min_num` and `max_num` the native lowering makes, `lir::lower` `min_num`), 0 none, `VMIN_EXACT` the IEEE 754-2019 operation (wasm32), `VMIN_QUIET` C's `fmin` of a lane its own maximum quieted first (arm64 `fminnm` drops the accumulated lane at a signaling NaN), `VMIN_NUM` C's `fmin` as it is (x86-64: its packed form gives the other lane for any NaN); `vector_homes`, `vector_homes_calls`, `vector_temps`: the vector registers the generator's plan gives the values that live past their block, those of a body with a call that returns and writes them, and the registers it keeps beside for a block's own values, which bound partial unrolling (`lir::loops` `split_plan`; x86-64 8, 6 and 6, from `x64gen`'s `VALLOC_SYSV`, `VSCR_SYSV` and `vneed`; arm64 20, 20 and 10, from `a64gen` `plan_homes`' caps; a row whose generator changes its register sets changes these with them); each copied to a `lir::ir::Package` field), `vector_ld3` (the instructions a group-of-3 load's field takes: arm64 LD3), `vector_dot` (the dot products in registers), `const_time` (the mnemonics the vendor documents as data-independent in time, Arm's DIT list and Intel's DOIT list, which `lir::ct` lets take secrets in an intrinsic), `simd_backend`, the C intrinsic headers |
| `CallConv` | `CALLCONVS` | the convention's name and C `va_list` size, and where it differs from the instruction set: the vector copies a vectorized loop interleaves, the homogeneous float aggregates in registers (`hfa_regs`), the largest aggregate argument the backend copies (`arg_copy`) and result C's convention returns in registers (`c_ret_regs`: Microsoft x64's 8, its 128-bit integer in xmm0 apart) |
| `ObjFormat` | `OBJFORMATS` | section-name rule (`SEC_*`), symbol visibility, `-fPIC`, the soname flag |
| `Os` | `OSES` | `@platform` name, default instruction set, SDK kind (`SDK_*`), sysroot layout (`SYSROOT_*`), whether std provides its C library (`own_libc`), file name affixes, link flags |
| `Debug` | `DEBUGS` | the debug format |

The `Target` row adds the C data model (`long_bytes`, `long_double_bits`, `big_endian`), the red zone,
the page size, the baseline and impossible CPU features, the C compiler's `-target` triple and `cenv`,
the index of its C environment row, and the run-time facts: `run_time`, the feature levels the native
code copies functions for, separated by `;` (Linux arm64: `+lse,+rcpc;+lse,+rcpc,+cssc`), with
`run_time_hwcap`, the HWCAP and HWCAP2 bits each level needs (the start-up's test); `dit`, how
constant-time code sets PSTATE.DIT (`DIT_NONE`, `DIT_ALWAYS` on macOS arm64, `DIT_HWCAP` on Linux arm64
with `DIT_HWCAP_BIT`); `sve_hwcap`, the kernel reports SVE in HWCAP (`SVE_HWCAP_BIT`; Linux arm64): a
native build without `sve` stores it at start-up in the byte `__sc_sve`, which its masked last
iterations test (`emit::cemit::sve_byte`); `outline_atomics`, the C tree's atomics through compiler-rt's helpers
(`-moutline-atomics`, which pick LSE by the CPU) where the build lacks LSE (Windows arm64, whose only
build is its C tree).

## Adding a row

1. A new part: append its row to its table and give it a constant beside `OS_*`, `ISA_*`, `CC_*`,
   `OBJ_*`. The `OSES` and `ISAS` order is the bit order of `@platform` and `@arch`: append, never
   reorder (a compiled `@platform` mask would change meaning).
2. The `Target` row: build it with `row(...)` and the helpers (`x86`, `a64`, `apple`) in `targets()`,
   and raise the `TARGETS` length.
3. The C environment: `src/bindgen/ctarget_data.spc` is generated by `scripts/gen_ctarget.py` from the
   reference clang and the target's SDK headers; regenerate it, do not edit it. Row `i` is the C
   environment of `TARGETS` row `i`.
4. CPU features of a new instruction set: rows in `src/ir/cpu_features.spc` (the source of
   `std::cpu::Feature`; a row's index is its bit). The target row names its baseline with `feats`.
5. std's axis enums: the compiler builds `std::target` from the table
   (`tests/codegen/target_table_test.spc` checks the names and discriminants). `std/target.spc` serves
   releases before the table: add the new names there too, in the table's order.

## What reads the table

- `find`, `target_of`, `isa`, `os`, `callconv_of`, `obj_of`: the row and its parts for `(os, isa)`.
- `axis_names`, `axis_index`: the `--target=` and `--arch=` names (`src/main.spc` parses them).
- `baseline`: the features a build has without `--target-feature=`.
- `host_os`, `host_isa`: the compiling machine's pair.

Shared code tests a fact (`tgt::isa(isa).vector_bytes != 0`), never a name. A new fact is a new field
with a value in every row.
