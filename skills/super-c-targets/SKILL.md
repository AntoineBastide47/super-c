---
name: super-c-targets
description: "Super-C compilation targets: target table, std platform layer, native codegen/ISA, object formats, and linkers."
allowed-tools: Bash Read
---

# Super-C Targets

## Agent checklist

- Name the layers the change touches and read only their references.
- Read targets as a row of `TARGETS` in `src/target/table.spc`; never branch on a target name or index in shared code.
- Refuse any body a backend cannot compile (`refuse`, naming the function) instead of emitting wrong code.
- Keep objects/images deterministic across `--jobs` with no timestamp, host path, or worker count.
- Unit-test each new layer before an end-to-end build; keep the two-generation fixpoint (`super-c-self-hosting`).

## Hard constraints

- Libc only: no third-party assembler, object library, or linker dependency.
- Add a field to a part row instead of a target-name branch in shared code.

## Reference files

Read only the file the task needs:

- [target-row.md](references/target-row.md): `TARGETS`, part tables (`Os`, `Isa`, `CallConv`, `ObjFormat`, `Debug`), C environments, CPU features, lookup contract.
- [platform-layer.md](references/platform-layer.md): `std/platform/`, `std/rt/`, `ffi/sc_runtime.spc`, `std/simd/backend/`, allocator cache.
- [code-generator.md](references/code-generator.md): LIR to machine code (`a64gen`/`x64gen`/`wasmgen`), encoders, assemblers, ABI, peepholes, intrinsics, context switch.
- [object-and-linker.md](references/object-and-linker.md): ELF/Mach-O/COFF/Wasm object writers, DWARF/unwind, linkers (`src/link/`), call-graph code ordering.
- [adding-a-target.md](references/adding-a-target.md): layer-to-file map, 6-step porting order, `src/target/native.spc` dispatch, and validation test suites.
