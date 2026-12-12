# Formal Concurrency Verification Suite

This directory verifies Super-C's concurrency primitives and runtime protocols using two complementary methods:

1. [`formal/genmc/`](genmc/README.md): C11 weak-memory stateless model checking over Super-C's `--emit-c` output (and hardened `-fno-weak-relaxed-atomics` / `-frelaxed-acquire` builds) for `Mutex`, `Semaphore`, bounded `Channel`, and `Arc` atomic protocols.
2. [`formal/runtime/`](runtime/README.md): TLA+ / TLC specification (`WaitWake.tla`) of Super-C's coroutine park/wake/timer/cancel protocol (`std/parallel/runtime.spc`), with mutation tests proving each safety and liveness invariant catches real bugs.

## Quick start

```sh
python3 formal/genmc/run_genmc.py --superc ./super-c
python3 formal/runtime/run_tlc.py
```
