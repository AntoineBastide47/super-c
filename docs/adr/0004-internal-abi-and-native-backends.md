# 0004: Internal Calling Conventions and Native Backends

Status: Accepted

## Context

Super-C emits native machine code directly for x86-64 (SysV and Win64), AArch64 (macOS and Linux),
and WebAssembly without an external LLVM or C backend dependency. Internal Super-C functions need
low call overhead, multi-return registers, cooperative preemption checks, and coroutine context
switching, while `extern` functions must strictly obey platform C ABIs.

## Decision

1. **Internal ABI plus C-ABI thunks:** Internal functions use Super-C calling conventions
   (`sc_conv`, `preserve_most`, multi-value `P_MULTI` returns) while exported/extern boundaries
   use platform ABI lowering (`src/target/sysv.spc`, `src/target/win64.spc`, `src/target/aapcs64.spc`,
   `src/target/wasmabi.spc`) with explicit ABI thunks when function pointers cross the C boundary.
2. **Bottom-up IPRA:** Interprocedural register allocation records exact clobber masks bottom-up
   over the call graph so callers avoid spilling registers untouched by internal callees.
3. **Architecture-specific MIR and unwind rules:** x86-64 lowers through pre-RA `x64mir`
   (`src/target/x64mir.spc`, `src/target/x64mir_isel.spc`, `src/target/x64mir_emit.spc`), while
   AArch64 lowers through `a64mir` (`src/target/a64mir.spc`, `src/target/a64gen.spc`) with
   macOS compact-unwind-compatible shrink-wrapping.
4. **Safepoint tick thunks and coroutine context switches:** Preemption backedges call lightweight
   tick thunks that preserve caller registers, and coroutine stack switches use dedicated
   callee-saved assembly stubs in `src/target/ctxswitch.spc`.

We rejected forcing C ABI on every internal call because C ABI wastes caller-saved spills on hot
internal helpers and cannot pass multi-value returns or cold-path `preserve_most` traps cleanly.

## Consequences

- Every register-clobbering runtime helper or inline assembly sequence must declare its exact
  register mask so IPRA and tick-thunk callers remain sound.
- Unwind metadata (`coff.spc`, `elf.spc`, `macho.spc`) must stay synchronized with prologue/epilogue
  and shrink-wrap frame shapes.

## Invariants

- C-ABI boundaries never expose `sc_conv` or `preserve_most` directly without a thunk (`src/target/native.spc`, `src/target/sysv.spc`, `src/target/win64.spc`, `src/target/aapcs64.spc`).
- IPRA clobber summaries are conservative over indirect calls, extern calls, and safepoint thunks (`src/target/native.spc`, `src/target/x64gen.spc`, `src/target/a64gen.spc`).
- `src/target/ctxswitch.spc` callee-saved register save/restore layouts match platform ABI and runtime task stacks (`std/parallel/task.spc`, `std/parallel/runtime.spc`).
