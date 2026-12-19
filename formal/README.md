# Formal Verification Suite

This directory verifies Super-C's concurrency primitives, runtime protocols, and contract prover TCB using three complementary methods:

1. [`formal/genmc/`](genmc/README.md): C11 weak-memory stateless model checking over Super-C's `--emit-c` output (and hardened `-fno-weak-relaxed-atomics` / `-frelaxed-acquire` builds) for `Mutex`, `Semaphore`, bounded `Channel`, and `Arc` atomic protocols.
2. [`formal/runtime/`](runtime/README.md): TLA+ / TLC specification (`WaitWake.tla`) of Super-C's coroutine park/wake/timer/cancel protocol (`std/parallel/runtime.spc`), with mutation tests proving each safety and liveness invariant catches real bugs.
3. [`formal/prover/`](prover/README.md): Soundness ledger ([`SOUNDNESS_LEDGER.md`](prover/SOUNDNESS_LEDGER.md)), standalone pure-C11 independent certificate rechecker (`recheck.c` / `run_recheck.py`) for `SC_PROVE_DUMP` LRAT and theory proofs, and TCB fault-seeding mutant audit (`fault_seed.py`).

## Quick start

```sh
python3 formal/genmc/run_genmc.py --superc ./super-c
python3 formal/runtime/run_tlc.py
python3 formal/prover/run_recheck.py --superc ./super-c
python3 formal/prover/fault_seed.py --superc ./super-c
```
