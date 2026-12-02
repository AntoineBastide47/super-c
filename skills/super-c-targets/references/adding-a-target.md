# Adding and Validating a Target

A build runs: front end, LIR optimizer (`src/lir/`), native backend (`src/target/native.spc`), then
link (`src/link/link.spc`).

## Layer Map

| Layer | Files | Reference |
|---|---|---|
| Target table | `src/target/table.spc`, `src/ir/cpu_features.spc`, `src/bindgen/ctarget_data.spc` | [target-row.md](target-row.md) |
| Platform layer | `std/platform/`, `std/rt/`, `ffi/sc_runtime.spc`, `std/simd/backend/` | [platform-layer.md](platform-layer.md) |
| Code generator | `src/codegen/live.spc`, `src/codegen/abi.spc`, `src/target/a64gen.spc`, `src/target/x64gen.spc`, `src/target/wasmgen.spc` | [code-generator.md](code-generator.md) |
| Instruction set | `src/target/a64.spc`, `src/target/a64tab.spc`, `src/target/a64asm.spc`, `src/target/assembler.spc`, `src/target/intrin.spc`, `src/target/ctxswitch.spc` | [code-generator.md](code-generator.md) |
| Object format | `src/codegen/obj.spc`, `src/target/macho.spc`, `src/target/elf.spc`, `src/target/coff.spc`, `src/target/wasmobj.spc`, `src/codegen/dwarf.spc` | [object-and-linker.md](object-and-linker.md) |
| Linker | `src/link/` | [object-and-linker.md](object-and-linker.md) |
| Dispatch | `src/target/native.spc` (`supported`, `own_linker`, `obj_kind`, `object`), `src/link/link.spc` (`link_args`) | below |

## Porting Order

1. **Table:** add rows to new parts (`Os`, `Isa`, `CallConv`, `ObjFormat`), then `TARGETS` and
   its C environment row ([target-row.md](target-row.md)). `--target=`/`--arch=` take the new
   names; `@platform`/`@arch` gate on them.
2. **Platform layer:** make every `std/platform/` module compile for the new `@platform`, or
   return Unsupported ([platform-layer.md](platform-layer.md)).
3. **Backend:** a new ISA needs calling convention, encoder, instruction table, assembler, and
   code generator; an existing ISA needs its calling convention and object-format relocations
   ([code-generator.md](code-generator.md)).
4. **Object writer and linker:** [object-and-linker.md](object-and-linker.md).
5. **Dispatch:** update `supported`, `own_linker`, `obj_kind`, and `object` in
   `src/target/native.spc` by part (`tgt::callconv_of(os, isa).name`, `tgt::obj_of(os).name`).
6. **Tests and CI:** run the validation suites below, then add a CI lane.

A target that differs only in OS (a new ELF system on a known ISA) reuses steps 3 and 4 and
changes only the OS row, platform layer, dynamic loader / libc names in the linker, and dispatch.

## Validation Suites

- `tests/codegen/target_table_test.spc`: rows against C environments and std axis enums.
- `tests/codegen/native_test.spc`: LIR text compiled for host (`run_native`) and wasm32
  (`run_wasm`, with `WASI_SDK_PATH`), linked with a C driver and run. Add a runner for a new pair.
- `tests/codegen/asm_test.spc`: instruction-table rows encode, decode, and disassemble back.
- `tests/codegen/link_test.spc`, `tests/codegen/debug_info_test.spc`: linker, line tables, unwind.
- `tests/codegen/cross_target_helpers_test.spc`: SDK flags and artifact names per target.
- `tests/codegen/codegen_run_test.spc` and corpus on the target's CI lane.
