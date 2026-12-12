# GenMC Weak-Memory Verification of Super-C `--emit-c`

Each `.spc` program in `litmus/` implements a minimal, bounded concurrency protocol using Super-C's
`std::parallel::atomics` and `std::parallel::thread` APIs:

- `mutex_three_tasks.spc`: 3 threads acquiring an Acquire/Release spin mutex protecting a non-atomic counter.
- `semaphore_three_tasks.spc`: 3 threads sharing a 2-permit CAS semaphore, asserting `active <= 2` and exact completion count.
- `channel_fifo.spc`: 2 threads communicating over a bounded Acquire/Release SPSC ring buffer, asserting FIFO order.
- `arc_two_holders.spc`: 2 threads cloning and dropping an atomic refcount (Relaxed inc, Release dec + Acquire fence), asserting single destroy after both readers complete.

## Running

```sh
# Emit C11 (default + hardened `-fno-weak-relaxed-atomics`), verify C11 compilation and runtime assertions,
# and run `genmc` automatically if installed on PATH:
python3 formal/genmc/run_genmc.py --superc ./super-c

# Fail if `genmc` is not installed (for CI model-checking jobs):
python3 formal/genmc/run_genmc.py --superc ./super-c --require-genmc
```
