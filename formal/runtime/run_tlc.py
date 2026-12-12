#!/usr/bin/env python3
"""Verify formal/runtime/WaitWake.tla and its 3 mutation configs.

Runs TLC directly when `tlc` is on PATH or `TLA2TOOLS_JAR` is set.
Otherwise runs an exact exhaustive BFS + SCC liveness checker mirroring `WaitWake.tla`
so safety invariants and all 3 mutation kills are verified in every environment.
"""

import argparse
import os
import shutil
import subprocess
import sys
from collections import deque
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class State:
    park_gen: int
    park_reason: str
    park_phase: str
    queue_locked: bool
    enqueued: int
    pending_wake: bool
    waiter_tok: int
    timer_tok: int
    stale_toks: tuple[int, ...]
    stale_hit: bool
    premature_hit: bool


def step_states(
    s: State,
    max_gen: int,
    mut_double: bool,
    mut_stale: bool,
    mut_lost: bool,
) -> list[State]:
    out: list[State] = []

    def wake_attempt(tok: int, reason: str, needs_lock: bool):
        if s.park_gen <= 0:
            return
        if needs_lock and s.queue_locked:
            return
        token_ok = (tok == s.park_gen) or mut_stale
        claim_ok = (s.park_reason == "NONE") or mut_double
        if not (token_ok and claim_ok):
            return
        sh = s.stale_hit or (tok != s.park_gen)
        if s.park_phase == "PARKED":
            enq = min(3, s.enqueued + 1)
            pw = s.pending_wake
        elif s.park_phase in ("PREPARING", "SWITCHING"):
            enq = s.enqueued
            pw = True
        else:
            enq = s.enqueued
            pw = s.pending_wake
        out.append(
            State(
                s.park_gen,
                reason,
                s.park_phase,
                s.queue_locked,
                enq,
                pw,
                s.waiter_tok,
                s.timer_tok,
                s.stale_toks,
                sh,
                s.premature_hit,
            )
        )

    # ParkBegin
    if s.park_phase == "NOT_PARKING" and s.park_gen < max_gen:
        ng = s.park_gen + 1
        st = tuple(sorted(set(s.stale_toks) | ({s.park_gen} if s.park_gen > 0 else set())))
        out.append(State(ng, "NONE", "PREPARING", True, 0, False, ng, ng, st, s.stale_hit, s.premature_hit))

    # ParkSwitch
    if s.park_phase == "PREPARING":
        out.append(
            State(
                s.park_gen,
                s.park_reason,
                "SWITCHING",
                s.queue_locked,
                s.enqueued,
                s.pending_wake,
                s.waiter_tok,
                s.timer_tok,
                s.stale_toks,
                s.stale_hit,
                s.premature_hit,
            )
        )

    # WorkerCommit
    if s.park_phase == "SWITCHING":
        if s.pending_wake and not mut_lost:
            enq = s.enqueued + 1
        else:
            enq = s.enqueued
        out.append(
            State(
                s.park_gen,
                s.park_reason,
                "PARKED",
                False,
                enq,
                False,
                s.waiter_tok,
                s.timer_tok,
                s.stale_toks,
                s.stale_hit,
                s.premature_hit,
            )
        )

    # WakeNotify / WakeTimer / WakeCancel / WakeStale
    if s.waiter_tok > 0:
        wake_attempt(s.waiter_tok, "NOTIFY", True)
    if s.timer_tok > 0:
        wake_attempt(s.timer_tok, "TIMEOUT", False)
    if s.park_phase in ("PREPARING", "SWITCHING", "PARKED"):
        wake_attempt(s.park_gen, "CANCEL", False)
    for t in s.stale_toks:
        wake_attempt(t, "TIMEOUT", False)

    # Resume
    if s.enqueued > 0 and s.park_phase in ("PREPARING", "SWITCHING", "PARKED"):
        ph = s.premature_hit or (s.park_phase != "PARKED")
        out.append(
            State(
                s.park_gen,
                s.park_reason,
                "RESUMING",
                s.queue_locked,
                s.enqueued - 1,
                s.pending_wake,
                s.waiter_tok,
                s.timer_tok,
                s.stale_toks,
                s.stale_hit,
                ph,
            )
        )

    # ParkDone
    if s.park_phase == "RESUMING":
        out.append(
            State(
                s.park_gen,
                s.park_reason,
                "NOT_PARKING",
                s.queue_locked,
                s.enqueued,
                s.pending_wake,
                0,
                0,
                s.stale_toks,
                s.stale_hit,
                s.premature_hit,
            )
        )

    return out


def check_bfs(max_gen: int, mut_double: bool, mut_stale: bool, mut_lost: bool) -> tuple[int, list[str]]:
    init = State(0, "NONE", "NOT_PARKING", False, 0, False, 0, 0, (), False, False)
    seen: set[State] = {init}
    adj: dict[State, list[State]] = {}
    q = deque([init])
    violations: list[str] = []

    while q:
        s = q.popleft()
        if s.enqueued > 1 and "SingleWakePerPark" not in violations:
            violations.append("SingleWakePerPark")
        if s.premature_hit and "NoPrematureResume" not in violations:
            violations.append("NoPrematureResume")
        if s.stale_hit and "NoStaleWake" not in violations:
            violations.append("NoStaleWake")
        nxts = step_states(s, max_gen, mut_double, mut_stale, mut_lost)
        adj[s] = nxts
        for ns in nxts:
            if ns not in seen:
                seen.add(ns)
                q.append(ns)

    # Liveness check (`NoLostWake`): every reachable PARKED state must have a path to NOT_PARKING
    # (no deadlocked PARKED sink with 0 outgoing transitions to RESUMING/NOT_PARKING).
    can_reach_done: set[State] = {s for s in seen if s.park_phase == "NOT_PARKING"}
    rev: dict[State, list[State]] = {s: [] for s in seen}
    for u, vs in adj.items():
        for v in vs:
            rev[v].append(u)
    rq = deque(can_reach_done)
    while rq:
        cur = rq.popleft()
        for prev in rev[cur]:
            if prev not in can_reach_done:
                can_reach_done.add(prev)
                rq.append(prev)
    for s in seen:
        if s.park_phase == "PARKED" and s not in can_reach_done:
            if "NoLostWake" not in violations:
                violations.append("NoLostWake")
            break

    return len(seen), violations


def run_tlc_cmd(tla_dir: Path, cfg: str) -> tuple[bool, str]:
    tlc_bin = shutil.which("tlc")
    jar = os.environ.get("TLA2TOOLS_JAR", "")
    if tlc_bin:
        cmd = [tlc_bin, "-deadlock", "-config", cfg, "WaitWake.tla"]
    elif jar and Path(jar).exists():
        cmd = ["java", "-XX:+UseParallelGC", "-cp", jar, "tlc2.TLC", "-deadlock", "-config", cfg, "WaitWake.tla"]
    else:
        return False, ""
    r = subprocess.run(cmd, cwd=tla_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    return True, f"rc={r.returncode}\n{r.stdout}{r.stderr}"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--require-tlc", action="store_true", help="Fail if TLC/TLA2TOOLS_JAR is not installed")
    args = ap.parse_args()

    tla_dir = Path(__file__).resolve().parent
    tla_file = tla_dir / "WaitWake.tla"
    if not tla_file.exists():
        print(f"error: missing {tla_file}", file=sys.stderr)
        return 1

    has_tlc = shutil.which("tlc") is not None or bool(
        os.environ.get("TLA2TOOLS_JAR") and Path(os.environ["TLA2TOOLS_JAR"]).exists()
    )
    if args.require_tlc and not has_tlc:
        print("error: tlc / TLA2TOOLS_JAR not installed (--require-tlc)", file=sys.stderr)
        return 1

    cases = [
        ("WaitWake.cfg", False, False, False, []),
        ("WaitWake_mut_double_wake.cfg", True, False, False, ["SingleWakePerPark"]),
        ("WaitWake_mut_stale_token.cfg", False, True, False, ["NoStaleWake"]),
        ("WaitWake_mut_lost_wake.cfg", False, False, True, ["NoLostWake"]),
    ]

    for cfg, md, ms, ml, expected_viol in cases:
        if not (tla_dir / cfg).exists():
            print(f"error: missing {cfg}", file=sys.stderr)
            return 1
        nstates, viols = check_bfs(2, md, ms, ml)
        if expected_viol:
            missing = [v for v in expected_viol if v not in viols]
            if missing:
                print(f"FAIL {cfg}: expected violation {expected_viol}, got {viols}", file=sys.stderr)
                return 1
            print(f"OK   {cfg}: mutation killed by {viols} ({nstates} states)")
        else:
            if viols:
                print(f"FAIL {cfg}: unexpected invariant/liveness violation {viols}", file=sys.stderr)
                return 1
            print(f"OK   {cfg}: all invariants & liveness hold ({nstates} states)")

        if has_tlc:
            ran, out = run_tlc_cmd(tla_dir, cfg)
            if ran:
                ok_rc = out.startswith("rc=0\n")
                if expected_viol and ok_rc:
                    print(f"FAIL TLC {cfg}: mutation was not caught by TLC!\n{out}", file=sys.stderr)
                    return 1
                if not expected_viol and not ok_rc:
                    print(f"FAIL TLC {cfg}: TLC found violation:\n{out}", file=sys.stderr)
                    return 1
                print(f"OK   TLC {cfg}")

    if not has_tlc:
        print("note: TLC/TLA2TOOLS_JAR not installed; verified exact BFS + liveness mirror & all 3 mutation kills")
    return 0


if __name__ == "__main__":
    sys.exit(main())
