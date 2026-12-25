# 0005: Concurrency Runtime and Constant-Time Secret Boundaries

Status: Accepted

## Context

Super-C ships an M:N work-stealing coroutine runtime, structured data parallelism (`parallel for`),
non-blocking I/O, and compile-time constant-time cryptography (`Secret<T>`). Both subsystems rely on
strict compiler-to-runtime contracts: miscompiled stack-local state or an optimizer folding a secret
branch breaks safety or leaks cryptographic keys.

## Decision

1. **Task-local stack region ABI and structured scheduling:** Coroutines carry task-local state and
   cooperative cancellation tokens (`std/parallel/task.spc`, `std/parallel/runtime.spc`). Multi-way
   waiting routes through the `Selectable` protocol (`std/parallel/selector.spc`,
   `std/parallel/channel.spc`), and `parallel for` dispatches bounded work-stealing jobs tagged
   `RK_JOB` across the same runtime scheduler.
2. **Hybrid reactor/proactor I/O:** Platform async I/O (`std/parallel/io.spc`,
   `std/parallel/proactor.spc`) parks coroutines on OS readiness/completion queues (`kqueue`,
   `epoll`, `io_uring`, IOCP) without blocking worker OS threads.
3. **Constant-time `Secret<T>` barrier:** Cryptographic secrets (`std/crypto/secret.spc`) lower to
   explicit LIR secret/public barrier operations (`O_SECRET`, `O_PUBLIC` in `src/lir/ir.spc`).
   `src/lir/ct.spc` verifies that no secret value flows into branches, memory addresses, or
   variable-time division/shift instructions, and prevents dead-store elimination from removing
   explicit secret zeroization.

We rejected library-only opaque asm barriers without compiler verification because LIR/codegen
passes could still introduce secret-dependent branches or hoist secret loads above checks.

## Consequences

- LIR optimization passes (`src/lir/opt.spc`, `src/lir/narrow.spc`, `src/lir/slp.spc`) must
  respect `O_SECRET`/`O_PUBLIC` barriers and never speculate or branch on secret-tainted SSA values.
- Runtime task-switch, cancellation, and `RK_JOB` queue invariants span both compiler lowering and
  `std/parallel/`.

## Invariants

- Every LIR pass preserves `O_SECRET`/`O_PUBLIC` taint barriers checked by `src/lir/ct.spc` (`src/lir/ir.spc`, `src/lir/opt.spc`, `std/crypto/secret.spc`).
- `parallel for` `RK_JOB` frames and coroutine stacks obey the task-local region ABI (`std/parallel/runtime.spc`, `std/parallel/task.spc`, `std/parallel/data.spc`).
- `Selectable` registrations clean up waiters on cancellation and early return (`std/parallel/selector.spc`, `std/parallel/channel.spc`, `std/parallel/sync.spc`).
