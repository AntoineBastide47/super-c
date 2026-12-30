---
name: super-c-concurrency
description: "Super-C concurrency: launch coroutines, M:N scheduler, Arc/Mutex/RwLock/Channel, Send/Sync, data parallelism, async I/O, select, diagnostics."
allowed-tools: Bash Read
---

# Super-C Concurrency

Structured concurrency via stackful coroutines (`launch || { .. };`) on a lazily-started M:N
work-stealing pool, with compile-time `Send`/`Sync` checks (`fn move() + Send + 'static`).

## Agent checklist

- Identify task, thread, and blocking-pool boundaries; use task-aware primitives inside coroutines.
- Verify `Send`/`Sync` at every cross-thread boundary.
- Call `runtime::shutdown()` or `runtime::try_shutdown(opts)` explicitly only when you need
  early teardown or custom shutdown options; otherwise the generated `main` wrapper runs
  automatic teardown after `main` returns when parallel modules are linked.

## Reference files

Read only the file the task needs:

- [coroutines.md](references/coroutines.md): `launch` desugar, stackful coroutines, preemption/safepoints, scheduler, `Send`/`Sync`.
- [sync-and-channels.md](references/sync-and-channels.md): `Mutex`, `RwLock`, atomics, channels, `select`.
- [data-parallelism.md](references/data-parallelism.md): parallel range, each, reduce, inline `for`.
- [io-and-blocking.md](references/io-and-blocking.md): async I/O and blocking calls.
- [diagnostics.md](references/diagnostics.md): task diagnostics, deterministic concurrency tests, race/hang hunting, runtime measurement.
- [cancellation.md](references/cancellation.md): cancellation sources and groups, shutdown.
- [primitives.md](references/primitives.md): API reference for atomics, threads, `Arc`, locks, channels, `WaitGroup`, `Condvar`.
