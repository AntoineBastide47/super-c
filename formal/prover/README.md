# Prover Soundness Verification Suite

This directory provides independent verification and soundness auditing for Super-C's contract prover (`src/prove/`) and LIR pass translation validator (`src/lir/tv.spc`).

## Contents

1. [`SOUNDNESS_LEDGER.md`](SOUNDNESS_LEDGER.md): Inventory of TCB invariants across the certificate kernel (`K1`–`K9`), term semantics (`T1`–`T5`), bit-blaster (`B1`–`B5`), VC generator (`V1`–`V6`), proof cache (`C1`–`C4`), and LIR translation validation (`L1`–`L3`).
2. [`recheck.c`](recheck.c) + [`run_recheck.py`](run_recheck.py): Standalone pure-C11 (libc-only, zero shared code with `src/prove/`) independent certificate rechecker for `SC_PROVE_DUMP=<path>` dumps. Verifies `LRAT`, `LRAT_INC`, and `THEORY` certificates in exact 576-bit signed arithmetic, cross-checks independently computed term bounds, runs a 13-case negative certificate rejection suite, and optionally exports DIMACS `.cnf` + `.lrat` files for `cake_lpr` / `lrat-check`.
3. [`fault_seed.py`](fault_seed.py): Fault-seeding mutant audit harness. Copies the compiler tree into an isolated temporary workspace, injects one TCB soundness bug per ledger invariant at a time, rebuilds the mutated compiler, and verifies that the test suite kills 100% of mutants.

## Quick start

```sh
# 1. Compile and run the independent C11 certificate rechecker (negative suite + live corpus + kernel_test)
python3 formal/prover/run_recheck.py --superc ./super-c

# 2. Run the TCB fault-seeding mutant audit (isolated temp workspace; never modifies repo)
python3 formal/prover/fault_seed.py --superc ./super-c

# 3. Run Alive2-style LIR pass translation validation on tests or full self-compile
./super-c test --quiet --filter=tv_
SC_LIR_TV=1 SC_LIR_TV_STATS=1 ./super-c build --profile=test -o /tmp/sc-tv-check
```
