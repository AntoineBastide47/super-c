# Object Formats and Linkers

## The Object Model

Backends populate `codegen::obj::Obj` (`src/codegen/obj.spc`) using format-neutral section
kinds, named sections, symbols, ISA relocation kinds (`R_*`), call-frame unwind rows
(`OFrame`), and DWARF line rows (`OLine`). Symbol names are C names; writers apply format
prefixes (Mach-O `_`). Shared binary writers (`w16`, `w32`, `w64`, `w32be`, `uleb`, `sleb`,
`put_str`, `put_padded`, `pad`) live in `src/codegen/obj.spc`.

## Object Writers

Models: `src/target/macho.spc`, `src/target/elf.spc`, `src/target/coff.spc`,
`src/target/wasmobj.spc`. Every writer:
- Emits one section per non-empty kind and per named section (`-ffunction-sections` /
  `-fdata-sections` split per symbol; COFF uses associative `NODUPLICATES` COMDATs; per-symbol
  alignment and leading fill bytes stay local via `define_led`).
- Emits weak definitions (`ob::SF_WEAK`) for unowned shared data (string literals) so the
  linker deduplicates copies.
- Maps ISA relocations to format types, sorts the symbol table (locals first where required),
  writes unwind data (`.eh_frame`, Mach-O `__compact_unwind`, COFF `.pdata`/`.xdata`), places
  TLS (`__thread_vars`, `.tdata`/`.tbss`, `.tls$`, Wasm `SEG_TLS` with `__tls_base` and
  `R_MEMORY_ADDR_TLS_SLEB` under `+atomics`), and attaches DWARF 4 via
  `src/codegen/dwarf.spc` (`attach`, with `DW_AT_calling_convention = DW_CC_nocall` on non-C-ABI
  functions via `OFunc.nocall`).
- Pre-computes section offsets and table sizes before writing `out` once at final capacity
  (avoids doubling-copy overhead).
- Records calls between functions in a call-graph section that no final image keeps (read by
  the linkers for code ordering).

Validate objects with system tools (`objdump`, `otool`) and `tests/codegen/debug_info_test.spc`
(verifies debug info leaves code bytes unchanged).

## Linkers and Archiver

Models: `src/link/macho.spc`, `src/link/elf.spc`, `src/link/pe.spc`, `src/link/wasm.spc`, plus
`ar.spc` (deterministic BSD/System V archiver and LLD-style member extraction), `tbd.spc`
(Apple text stubs), and `util.spc` (`Input`/`Inputs` read-only `vm::Mapping` / `mmap` loader with
owned-vector fallback, `Missing`, in-memory `Mem` objects, ICF `fold`). `link::link::link_args` parses C-driver link syntax (`-o`, `-l`, `-L`, `-framework`,
`-shared`, `--sysroot=`, `-Wl,`) and returns `NOT_SERVED` on unknown flags/inputs.

Every linker:
1. Reads input objects (from memory when just compiled), needed archive members, and shared
   library export tables (including GNU ld scripts on ELF, `.tbd` on Mach-O, DLL exports and
   import libs on PE).
2. Resolves symbols, runs section GC (`-dead_strip` / `--gc-sections`, plus Wasm signature-based
   `call_indirect` table pruning and dead import/empty-ctor/table/data omission), and runs safe
   identical code folding (`--icf=safe` / `-ffold-functions`) over identical code parts whose
   address is never taken (`link::util::fold`).
3. Lays out segments and sections deterministically. ELF, Mach-O, and PE cluster hot
   caller/callee chains per `(text_class, file)` bucket via shared `link::util::CallBuckets`
   (`src/link/util.spc`, preserving module locality across object files while ordering functions
   within each file by Ext-TSP), remapping call-graph endpoints across ICF `fold` targets and
   falling back to static call relocations when objects lack `CALLS_*` sections; ELF places
   `.text.hot` first and `.text.unlikely` last. Wasm (`src/link/wasm.spc`) sorts defined function
   indices by call-site frequency when
   no DWARF debug sections are kept (`assign_functions`). On arm64 (`keep_code`), pads between
   functions to avoid 4096-byte page boundaries inside small functions/loops (and 64-byte line
   boundaries on ELF); x86-64 places functions in the code generator.
4. Applies relocations and relaxations (ELF GOT/TLS relaxations; Wasm minimal LEB128 unpadding
   of 5-byte padded code relocations plus post-link bytecode peepholes and dead-local compaction
   in non-debug builds via `emit_code_rel` in `src/link/wasm.spc`). Mach-O sets
   `LC_BUILD_VERSION` with min OS 12.0 and the real SDK version from `SDKSettings.json` (never
   12.0 as the SDK version, which triggers macOS's legacy allocator).
5. Binds imports (stubs, GOT/IAT, dynamic relocations) and writes unwind tables, symbols,
   debug sections (unless stripped), and format metadata (Mach-O exports trie, chained fixups,
   ad-hoc SHA-256 signature; PE base relocations, `.pdata`, exports; Wasm command `_start` or
   `-shared`/`--no-entry`/`--export=` reactor exports and `_initialize` when constructors exist;
   with `-Wl,--shared-memory`/`-Wl,--import-memory`/`-Wl,--max-memory=N`, Wasm imports shared
   `env.memory` (`flags = 3`), emits passive data segments + `DataCount` + Start
   `__wasm_init_memory`, synthesizes mutable `__tls_base` + `__tls_size`/`__tls_align`/`__wasm_init_tls`,
   and exports `wasi_thread_start`).

Output is strictly deterministic (no timestamps, fixed order). Extend
`tests/codegen/link_test.spc` for new formats.

## Dispatch

`src/target/native.spc` maps `(os, isa)` via `own_linker` (`LINK_*`) and `obj_kind`.
`src/link/link.spc` routes each `LINK_*` value to its linker.
