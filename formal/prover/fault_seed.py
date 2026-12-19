#!/usr/bin/env python3
"""Fault-seeding mutant audit harness for Super-C's prover TCB.

Copies the compiler source tree into an isolated temporary workspace (never
modifying the working tree), runs a warm baseline build, then injects one TCB
soundness bug per SOUNDNESS_LEDGER.md invariant at a time, rebuilds, and checks
that the guarding test/oracle KILLS (fails on) the mutant.

Exits 0 iff 100% of mutants patch cleanly, build cleanly, and are KILLED.
"""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


@dataclass(frozen=True)
class Mutant:
    id: str
    ledger_id: str
    rel_path: str
    target: str
    replacement: str
    mode: str  # "unit_test" | "reject_spc" | "cache_oracle"
    check: str  # test filter, or .spc source that MUST be rejected, or unused for cache_oracle
    description: str


BAD_U32_SPC = """\
lemma bad_u32_lo(x: u32)
    ensures x >= 1u32
{}

fn main() i32 {
    return 0;
}
"""

BAD_FALSE_SPC = """\
lemma bad_false()
    ensures false
{}

fn main() i32 {
    return 0;
}
"""

MUTANTS: list[Mutant] = [
    Mutant(
        id="K1_FARKAS_ZERO_CONST",
        ledger_id="K1",
        rel_path="src/prove/kernel.spc",
        target="return self.acc.len() == 0 && Num::zero() < total;",
        replacement="return self.acc.len() == 0 && !(total < Num::zero());",
        mode="unit_test",
        check="farkas_leaves",
        description="Accept 0 <= 0 as a Farkas contradiction in Kernel::leaf",
    ),
    Mutant(
        id="K2_FARKAS_NONPOS_MULT",
        ledger_id="K2",
        rel_path="src/prove/kernel.spc",
        target="""\
            let m = pf.mults[j as usize];
            if !(Num::zero() < m.m) {
                return false;
            }""",
        replacement="""\
            let m = pf.mults[j as usize];
            if false {
                return false;
            }""",
        mode="unit_test",
        check="farkas_leaves",
        description="Allow zero/negative Farkas multipliers in Kernel::leaf",
    ),
    Mutant(
        id="K3_CG_OVERROUND",
        ledger_id="K3",
        rel_path="src/prove/kernel.spc",
        target="*k = Num::zero() - (Num::zero() - *k).div_euclid(&g);",
        replacement="*k = (*k).div_euclid(&g) + Num::one();",
        mode="unit_test",
        check="farkas_leaves",
        description="Over-round Chvatal-Gomory constant (floor + 1 instead of ceil) in tighten",
    ),
    Mutant(
        id="K4_SPLIT_SIDE_SKIP",
        ledger_id="K4",
        rel_path="src/prove/kernel.spc",
        target="""\
            for j in 0..depth {
                on = on || self.path[j] == want;
            }
            if !on {
                return false;
            }""",
        replacement="""\
            for j in 0..depth {
                on = on || self.path[j] == want;
            }
            let _ = on;""",
        mode="unit_test",
        check="split_trees",
        description="Skip active-path split side guard in Kernel::row_of",
    ),
    Mutant(
        id="K5_CUT_SELF_REF",
        ledger_id="K5",
        rel_path="src/prove/kernel.spc",
        target="if !(Num::zero() < m.m) || m.r.kind == RW_CUT && m.r.i >= x || !self.row_of(",
        replacement="if !(Num::zero() < m.m) || !self.row_of(",
        mode="unit_test",
        check="chvatal_gomory_cuts",
        description="Allow circular/forward cut reference in Kernel::cuts_to",
    ),
    Mutant(
        id="K9_LRAT_SKIP_RUP",
        ledger_id="K9",
        rel_path="src/prove/kernel.spc",
        target="""\
            self.undo();
            if !holds {
                return false;
            }
            if n == 0 {
                // Backward reachability""",
        replacement="""\
            self.undo();
            let _ = holds;
            if n == 0 {
                // Backward reachability""",
        mode="unit_test",
        check="lrat_proofs",
        description="Skip RUP verification result in Lrat::check_raw",
    ),
    Mutant(
        id="T2_BAD_UNSIGNED_LO",
        ledger_id="T2",
        rel_path="src/prove/terms.spc",
        target="""\
        if w <= 62 {
            return Num::zero(), Num::from_i64((1i64 << w as i64) - 1);
        }""",
        replacement="""\
        if w <= 62 {
            return Num::one(), Num::from_i64((1i64 << w as i64) - 1);
        }""",
        mode="reject_spc",
        check=BAD_U32_SPC,
        description="Tighten unsigned fixed-width lower bound from 0 to 1 in Terms::range",
    ),
    Mutant(
        id="B1_BLAST_EQ_FORCE_FALSE",
        ledger_id="B1",
        rel_path="src/prove/blast.spc",
        target="""\
                    if pi == (qi ^ 1) {
                        self.unit(L_FALSE);
                        clash = true;
                        break;
                    }""",
        replacement="""\
                    if pi == (qi ^ 1) || pi != qi {
                        self.unit(L_FALSE);
                        clash = true;
                        break;
                    }""",
        mode="unit_test",
        check="top_level_eq_and_ne_encoding",
        description="Force L_FALSE in Blaster::assert_eq_int so integer equality is UNSAT",
    ),
    Mutant(
        id="V1_OBLIGE_SKIP_CHECK",
        ledger_id="V1",
        rel_path="src/prove/prove.spc",
        target="""\
        if self.in_static && self.chain_depth == 0 || self.over || self.quiet || self.failed.contains_key(&key) || self.refining && !self.refine_all && key >> 56 != OB_REFINE {
            return None;
        }""",
        replacement="""\
        if self.ob_count != 0 || self.in_static && self.chain_depth == 0 || self.over || self.quiet || self.failed.contains_key(&key) || self.refining && !self.refine_all && key >> 56 != OB_REFINE {
            return None;
        }""",
        mode="reject_spc",
        check=BAD_FALSE_SPC,
        description="Skip obligation checking in Prover::oblige_core",
    ),
    Mutant(
        id="C1_DROP_NOTE_READ",
        ledger_id="C1",
        rel_path="src/prove/prove.spc",
        target="""\
    fn note_read(self: &Self, d: DefId) {
        if !self.rd_on {
            return;
        }""",
        replacement="""\
    fn note_read(self: &Self, d: DefId) {
        if self.rd_on || !self.rd_on {
            return;
        }""",
        mode="cache_oracle",
        check="",
        description="Disable transitive body read tracking in Prover::note_read",
    ),
]


def copy_workspace(dst: Path) -> None:
    for name in ("src", "std", "ffi"):
        shutil.copytree(ROOT / name, dst / name)
    shutil.copytree(ROOT / "tests" / "prove", dst / "tests" / "prove")
    shutil.copy2(ROOT / "build.toml", dst / "build.toml")


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)


def run_cache_soundness_oracle(mut_compiler: Path, scratch: Path) -> bool:
    """Return True if the compiler passes the cache soundness check (rejects broken dependent after edit).

    Uses a 2-hop cross-module call chain (`main -> mid -> leaf`) where `main::caller` has
    `panics if false`, `mid::mid` and `leaf::leaf` have no contracts, and `main` does not import
    `leaf`. Editing `leaf`'s body to panic leaves `main`, `mid`, and `leaf`'s contract hash
    unchanged, so only `Prover::note_read` transitive body tracking invalidates `main`'s cached proof.
    """
    proj = scratch / f"cache_proj_{time.time_ns()}"
    (proj / "src").mkdir(parents=True)
    cache_dir = proj / "cache"
    cache_dir.mkdir()
    (proj / "build.toml").write_text('bin = "cprobe"\nroot = "src/main.spc"\n')
    env = os.environ.copy()
    env["SC_CACHE_DIR"] = str(cache_dir)

    (proj / "src" / "main.spc").write_text(
        "import mid;\n\n"
        "fn caller(x: u32) u32\n"
        "    panics if false\n"
        "{\n"
        "    return mid::mid(x);\n"
        "}\n\n"
        "fn main() i32 { return caller(5) as i32; }\n"
    )
    (proj / "src" / "mid.spc").write_text(
        "import leaf;\n\n"
        "pub fn mid(x: u32) u32 {\n"
        "    return leaf::leaf(x);\n"
        "}\n"
    )

    # 1. Cold build: `leaf` never panics, so `panics if false` on `caller` proves and caches.
    (proj / "src" / "leaf.spc").write_text(
        "pub fn leaf(x: u32) u32 {\n"
        "    return x;\n"
        "}\n"
    )
    r1 = run_cmd([str(mut_compiler), "build"], cwd=proj, env=env)
    if r1.returncode != 0:
        return False

    # 2. Edit `leaf` body to divide by `x` (may panic on `x == 0`, no new imports/const-eval):
    # `main` and `mid` are untouched and `leaf`'s contract hash is unchanged, so only `note_read`
    # invalidates and REJECTS `main::caller`!
    (proj / "src" / "leaf.spc").write_text(
        "pub fn leaf(x: u32) u32 {\n"
        "    return 10 / x;\n"
        "}\n"
    )
    r2 = run_cmd([str(mut_compiler), "build"], cwd=proj, env=env)
    return r2.returncode != 0


def run_reject_spc_oracle(mut_compiler: Path, spc_src: str, scratch: Path) -> bool:
    """Return True if the compiler soundly REJECTS the false contract."""
    f = scratch / f"bad_{time.time_ns()}.spc"
    out = scratch / f"bad_{time.time_ns()}.bin"
    f.write_text(spc_src)
    env = os.environ.copy()
    env["SC_NO_CACHE"] = "1"
    env["SC_NO_EMIT_CACHE"] = "1"
    env["SC_NO_TU_CACHE"] = "1"
    env["SC_NO_PROVE_CACHE"] = "1"
    r = run_cmd([str(mut_compiler), "build", str(f), "-o", str(out)], cwd=scratch, env=env)
    return r.returncode != 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--superc", default=str(ROOT / "super-c"), help="Path to super-c binary")
    ap.add_argument("--filter", default="", help="Only run mutants whose ID contains this substring")
    args = ap.parse_args()

    superc = Path(args.superc).resolve()
    if not superc.is_file():
        sys.stderr.write(f"error: super-c binary not found: {superc}\n")
        return 2

    selected = [m for m in MUTANTS if not args.filter or args.filter in m.id]
    if not selected:
        sys.stderr.write(f"error: no mutants match filter {args.filter!r}\n")
        return 2

    with tempfile.TemporaryDirectory(prefix="sc_fault_seed_") as td:
        tmp = Path(td)
        ws = tmp / "ws"
        scratch = tmp / "scratch"
        scratch.mkdir()

        t0 = time.monotonic()
        copy_workspace(ws)
        ws_superc = ws / "host-super-c"
        shutil.copy2(superc, ws_superc)
        os.chmod(ws_superc, 0o755)

        # Verify all targets match uniquely before building.
        for m in selected:
            fp = ws / m.rel_path
            txt = fp.read_text()
            cnt = txt.count(m.target)
            if cnt != 1:
                sys.stderr.write(f"error: mutant {m.id} target matched {cnt} times in {m.rel_path} (expected 1)\n")
                return 2

        # Warm baseline compiler build if any mutant needs `build/debug/super-c`.
        needs_compiler_build = any(m.mode in ("reject_spc", "cache_oracle") for m in selected)
        if needs_compiler_build:
            r = run_cmd([str(ws_superc), "build"], cwd=ws)
            if r.returncode != 0:
                sys.stderr.write(f"error: baseline compiler build failed:\n{r.stdout}\n{r.stderr}\n")
                return 1
            base_bin = ws / "build" / "debug" / "super-c"
            # Verify baseline passes all compiler-oracle checks cleanly.
            if not run_reject_spc_oracle(base_bin, BAD_U32_SPC, scratch):
                sys.stderr.write("error: baseline compiler failed to reject BAD_U32_SPC!\n")
                return 1
            if not run_reject_spc_oracle(base_bin, BAD_FALSE_SPC, scratch):
                sys.stderr.write("error: baseline compiler failed to reject BAD_FALSE_SPC!\n")
                return 1
            if not run_cache_soundness_oracle(base_bin, scratch):
                sys.stderr.write("error: baseline compiler failed cache soundness oracle!\n")
                return 1

        print(f"[ok] baseline prepared in {time.monotonic() - t0:.1f}s; running {len(selected)} mutants")
        print(f"{'MUTANT':<28} {'LEDGER':<6} {'RESULT':<10} {'TIME':>6}  DETAIL")
        print("-" * 88)

        killed = 0
        survived = 0
        errors = 0

        for m in selected:
            mt0 = time.monotonic()
            fp = ws / m.rel_path
            orig = fp.read_text()
            mutated = orig.replace(m.target, m.replacement, 1)
            assert mutated != orig
            fp.write_text(mutated)
            try:
                if m.mode == "unit_test":
                    # Build first (`--no-run`) to ensure the mutant compiles cleanly!
                    rb = run_cmd([str(ws_superc), "test", "--no-run", "--quiet", f"--filter={m.check}"], cwd=ws)
                    if rb.returncode != 0:
                        errors += 1
                        dt = time.monotonic() - mt0
                        msg = (rb.stderr or rb.stdout).strip().splitlines()
                        first = msg[0] if msg else ""
                        print(f"{m.id:<28} {m.ledger_id:<6} {'BUILD_ERR':<10} {dt:5.1f}s  {first[:72]}")
                        continue
                    rt = run_cmd([str(ws_superc), "test", "--no-build", "--quiet", f"--filter={m.check}"], cwd=ws)
                    dt = time.monotonic() - mt0
                    if rt.returncode != 0:
                        killed += 1
                        print(f"{m.id:<28} {m.ledger_id:<6} {'KILLED':<10} {dt:5.1f}s  caught by test '{m.check}'")
                    else:
                        survived += 1
                        print(f"{m.id:<28} {m.ledger_id:<6} {'SURVIVED':<10} {dt:5.1f}s  test '{m.check}' still passed!")
                elif m.mode in ("reject_spc", "cache_oracle"):
                    rb = run_cmd([str(ws_superc), "build"], cwd=ws)
                    if rb.returncode != 0:
                        errors += 1
                        dt = time.monotonic() - mt0
                        msg = (rb.stderr or rb.stdout).strip().splitlines()
                        first = msg[0] if msg else ""
                        print(f"{m.id:<28} {m.ledger_id:<6} {'BUILD_ERR':<10} {dt:5.1f}s  {first[:72]}")
                        continue
                    mut_bin = ws / "build" / "debug" / "super-c"
                    if m.mode == "reject_spc":
                        sound_ok = run_reject_spc_oracle(mut_bin, m.check, scratch)
                        detail = "soundness oracle caught false acceptance"
                    else:
                        sound_ok = run_cache_soundness_oracle(mut_bin, scratch)
                        detail = "cache oracle caught stale proof hit"
                    dt = time.monotonic() - mt0
                    if not sound_ok:
                        killed += 1
                        print(f"{m.id:<28} {m.ledger_id:<6} {'KILLED':<10} {dt:5.1f}s  {detail}")
                    else:
                        survived += 1
                        print(f"{m.id:<28} {m.ledger_id:<6} {'SURVIVED':<10} {dt:5.1f}s  oracle did not catch bug!")
            finally:
                fp.write_text(orig)

        print("-" * 88)
        print(f"summary: killed={killed}/{len(selected)} survived={survived} build_errors={errors} ({time.monotonic() - t0:.1f}s)")
        return 0 if (killed == len(selected) and survived == 0 and errors == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
