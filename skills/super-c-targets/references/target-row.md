# The Target Table

`src/target/table.spc` is the single source of target facts. A target is a row of `TARGETS`
composed from five part tables (read `src/target/table.spc` for individual field names):

| Part | Table | Holds |
|---|---|---|
| `Isa` | `ISAS` | `@arch` name, pointer size, feature model, vector register/op/shift/mask/mulh/perm/pred/vminnum facts, register home/temp budgets (`vector_homes*`, `vector_temps`), `const_time` DIT/DOIT mnemonic list, `simd_backend`, C intrinsic headers |
| `CallConv` | `CALLCONVS` | Convention name, C `va_list` size, vector interleave count, `hfa_regs`, `arg_copy`, `c_ret_regs` |
| `ObjFormat` | `OBJFORMATS` | Section-name rule (`SEC_*`), symbol visibility, `-fPIC`, soname flag |
| `Os` | `OSES` | `@platform` name, default ISA, SDK/sysroot layout, `own_libc`, filename affixes, link flags |
| `Debug` | `DEBUGS` | Debug info format |

Each `Target` row adds C data model (`long_bytes`, `long_double_bits`, `big_endian`), red zone,
page size, baseline/impossible CPU features, clang `-target` triple, `cenv` index, run-time
feature/vector tier levels (`run_time`, `run_time_hwcap: [u64; 8]`, supporting 4-tier `linux_a64`
and 2-tier `android_a64`/`win_a64` alongside x86-64 tiers), arm64 `dit` / `sve_hwcap` flags,
`outline_atomics`, and `release_asset`.

## Adding a Row

1. **New part:** append to its table and add `OS_*` / `ISA_*` / `CC_*` / `OBJ_*`. Never
   reorder `OSES` or `ISAS`: their indices are the bit positions of `@platform` and `@arch`.
2. **Target row:** construct in `targets()` and update `TARGETS` length.
3. **C environment:** regenerate `src/bindgen/ctarget_data.spc` with `scripts/gen_ctarget.py`
   (never hand-edit; row `i` matches `TARGETS[i]`).
4. **CPU features:** append rows for a new ISA in `src/ir/cpu_features.spc` (index = bit of
   `std::cpu::Feature`) and set `feats` on the target row.
5. **Axis enums:** update `std/target.spc` in table order (`tests/codegen/target_table_test.spc`
   checks names and discriminants).

## Lookup Contract

Read facts through `find`, `target_of`, `isa`, `os`, `callconv_of`, `obj_of`, `axis_names`,
`axis_index`, `baseline`, `host_os`, and `host_isa`. Shared code tests a fact field
(`tgt::isa(isa).vector_bytes != 0`), never a target name or index.
