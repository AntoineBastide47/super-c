# TLA+ Verification of Super-C's Coroutine Park/Wake/Timer Protocol

`WaitWake.tla` models the coroutine parking and single-winner wakeup claim protocol in
`std/parallel/runtime.spc`:

- `park_begin`: advances `park_gen`, clears `park_reason = WR_NONE`, sets `park_phase = PH_PREPARING`.
- `park_timed`: sets `park_phase = PH_SWITCHING`, switches out to the scheduler worker, which runs `commit` (releasing the wait-queue lock), transitions `park_phase` to `PH_PARKED` (or immediately re-enqueues if a waker already claimed `park_state`).
- `wake_as(token, reason)`: atomic CAS from `(token, WR_NONE)` to `(token, reason)` across racing `WR_NOTIFY`, `WR_TIMEOUT`, and `WR_CANCEL` wakers; only the single winning CAS enqueues the coroutine.
- Stale tokens from earlier park generations remain observable by late timers/notifiers and must be ignored.

## Invariants & Liveness

- `SingleWakePerPark`: at most one waker ever enqueues the coroutine per park generation (`enqueued_count <= 1`).
- `NoPrematureResume`: the coroutine never resumes while still switching out (`PH_PREPARING` / `PH_SWITCHING` before `commit`).
- `NoStaleWake`: a stale token from a prior generation never claims or resumes the current park.
- `NoLostWake`: once parked with a pending wake (notify, timeout, or cancel), the coroutine eventually resumes.

## Mutation Tests

Three mutation configs prove the specification actually catches broken protocols:
- `WaitWake_mut_double_wake.cfg`: drops the atomic `WR_NONE` claim guard -> fails `SingleWakePerPark`.
- `WaitWake_mut_stale_token.cfg`: drops the generation token check on stale wakes -> fails `NoStaleWake`.
- `WaitWake_mut_lost_wake.cfg`: worker fails to re-check `park_state` after context switch -> fails `NoLostWake`.

## Running

```sh
python3 formal/runtime/run_tlc.py
```

If `tlc` is on `PATH` or `TLA2TOOLS_JAR` points to `tla2tools.jar`, TLC checks `WaitWake.tla` and all three
mutation configs directly. Otherwise, `run_tlc.py` runs an exact exhaustive BFS checker of the same transition
system and mutation suite.
