# Task Diagnostics and Concurrency Testing

## Diagnostic Tools

| Tool | Purpose |
|------|---------|
| `SC_TASK_TRACE=1` | Trace scheduler decisions for the life of the process |
| `SC_TASK_LIMIT=N` | Cap task-registry slots below `REG_SEG_SIZE * REG_MAX_SEGS` for bounded-capacity testing (`std/parallel/runtime.spc`) |
| Panic messages | Include task id: `panic: [task 7] message` |
| Stack overflow report | Names the stack that ran out, exits 134 (see below) |
| Illegal instruction report | POSIX: `super-c: illegal instruction at 0x<pc>`, then previous handler or default SIGILL |
| `runtime::live_tasks()` | Count of tasks still alive |
| Shutdown report | Lists unfinished tasks (`state`, `phase`, `done`, `handoff`) |
| `lockdep = true` + `SC_LOCK_ORDER=1` | Lock-order inversion reports (`ffi/sc_runtime.spc`); `f`/`F` aborts on first |
| `SC_DEADLOCK_DETECT=1` / `runtime::set_deadlock_detect(true)` / `runtime::deadlock_report()` | Runtime wait-graph cycle and quiescent channel/join deadlock detection (aborts with cycle/handle report; ignores armed timers and active external threads; mutex/rwlock holder tracking is gated on the flag so uncontended locks stay zero-overhead when off) |
| `SC_TASK_SEED=N` / `SC_SCHED_SEED=N` | Deterministic single-worker schedule replay (`SC_SCHED_SEED` preserves FIFO arm order; `SC_TASK_SEED` permutes the ready queue via xorshift64\* to explore interleavings) |

**Stack overflow report.** `std/rt/base.spc` arms the main thread and every std-spawned thread
(`sc_rt_stack_guard_install`). POSIX detects guard-page faults via an alternate signal stack
(128 KiB window on coroutine stacks); Windows handles `EXCEPTION_STACK_OVERFLOW` via a vectored
handler. Output is one async-signal-safe line on stderr (flushes nothing), then exit 134:

```
super-c: stack overflow in the main thread (8388608 byte stack)
super-c: [task 3] stack overflow (262144 byte task stack exhausted; raise it with runtime::set_stack_size)
```

In the shutdown report, `done true handoff 1` indicates a worker stuck in a task's park hand-off
tail; get that worker's backtrace. Every `Coroutine` field read cross-thread after the owner's
last write must be atomic (`check.sh` runs `ci/*_hunt.spc`). Under checking profiles, avoid
unsigned/signed subtraction across cross-thread timestamps (`now < last + interval`, never
`now - last`), and read lower-bound counters before upper-bound counters (`live_tasks` reads
completions before spawns).

## Writing Deterministic Concurrency Tests

Never depend on scheduler order or sleep durations (`time::sleep` is valid only as a
cancellation point, as a negative-test defect window, or as a bounded poll interval):

- **Report cancellation via `defer`:** code after a cancelled wait never runs, so put
  `WaitGroup::done` or completion counters in a `defer` at the top of the task body.
- **Wait on state through `tests/concurrency/parallel_harness.spc`** (`import
  tests::concurrency::parallel_harness as ph;`, all bounded at 5 s): `wait_parked(key)`,
  `wait_waiting(kind, n)` (e.g. `rt::WK_IO`, `rt::WK_MUTEX`), `wait_gone(key)`,
  `wait_quiescent()`, `wait_count(&counter, n)`, `wait_os_parked(n)` (no-op on Windows),
  `wait_pool_within(bytes)`, and `blocking::stats()`.
- **Hold with a gate, not a clock:** keep a holder busy on a shared counter (`hold_open` /
  `hold_until`) and release it once queueing is observed.
- **Signals fire before cleanup:** `defer w.done()` runs before locals drop, and a blocking
  caller wakes before the pool thread decrements its counter. Drop guards in an inner block
  before signaling, and poll for destruction counts (`wait_frees`, `wait_quiet`).
- **No upper-bound latency assertions:** assert that a wake followed its cause (wait with no
  deadline such as `io::wait_until(fd, w, 0)`), never that it arrived within N ms. Keep only
  lower-bound assertions (a sleep/deadline did not end early).
- **Prove `@blocking` parks with a gate:** have a C call wait on a gate that another task on
  the same single worker opens (`blocking_attribute` in `tests/cli/cli_test.spc`).
- **Equal deadlines:** compute one absolute `base` and pass it to every `wait_until(&g, base)`.
- **Grep check:** grep every new or reviewed concurrency test for `time::sleep(` and
  `now_ns() - `; replace non-exempt hits with state waits.

## Hunting Races and Hangs

- Capture the stuck thread's backtrace before fixing (`gdb -p` in a Linux container with
  `--cap-add=SYS_PTRACE`, or macOS `sample`; `lldb` cannot unwind coroutine stacks).
- Reproduce rare races with ~8 parallel processes in a Linux container limited to 2 to 4 CPUs
  (never run parallel thread-spawning stress loops directly on the developer's host).
- Verify a hunt reaches its target window by enabling `RT_HOOKS` and counting hits.
- In `ci/mutex_hunt.spc`, create `Sender` before the holder; print `rt::task_snapshot` in a
  hunt's `fail` (`rt::try_shutdown` cancels waiters and hides the hung state).
- After counter changes in runtime/sync code, run `race_hunt`, `cancel_hunt`, and `queue_hunt`
  twice each under `lockdep = true` and `SC_LOCK_ORDER=fatal`.
- `Condvar::unlink` is O(n) per waiter; spread timed waiters across multiple condvars in
  benchmarks.
- **Formal verification (`formal/`):**
  - `python3 formal/runtime/run_tlc.py` checks `formal/runtime/WaitWake.tla` (`SingleWakePerPark`, `NoStaleWake`, `NoLostWake`, liveness) and 3 mutation configs (uses TLC when installed, else its exhaustive BFS mirror).
  - `python3 formal/genmc/run_genmc.py --superc ./super-c` runs the 4 atomic litmus programs (`mutex_three_tasks`, `semaphore_three_tasks`, `channel_fifo`, `arc_two_holders`) under `--emit-c`, `-frelaxed-acquire`, native execution, and GenMC when installed.

## Measuring the Runtime

- Keep setup, spawn, and join outside timed rounds (`Crew` + `Barrier` in
  `bench/mutex_bench.spc`).
- Judge bimodal mutex lanes (`mutex_section_0/64`, `mutex_handoff`) on `mutex_starvation`
  distribution, not throughput median; give all callers one shared budget to measure fairness.
- Let socket `TIME_WAIT` drain between echo-lane runs so ephemeral ports do not exhaust.
- Enable `RT_STATS` on both base and candidate builds for scheduler A/B runs, and escape deep
  tail-recursive helpers with `bench::black_box`.
- `bench/scheduler_bench.spc` (`super-c bench --filter=sched_`) isolates M:N scheduler spawn/join,
  yield, ping-pong, fanout/fanin, work-stealing, channel, and semaphore throughput.
