#!/usr/bin/env python3
"""Emit C11 from Super-C concurrency litmus tests, check hardened atomics, and run GenMC when available."""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def run(cmd, cwd=None):
    return subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def check_litmus(superc: Path, spc: Path, genmc: str | None, run_native: bool) -> list[str]:
    errors: list[str] = []
    with tempfile.TemporaryDirectory(prefix=f"sc_genmc_{spc.stem}_") as td:
        tdir = Path(td)
        # 1. Default --emit-c build
        out_def = tdir / "default"
        r = run([str(superc), "build", "--emit-c", f"--out-dir={out_def}", str(spc)])
        if r.returncode != 0:
            errors.append(f"{spc.name}: --emit-c failed:\n{r.stderr}{r.stdout}")
            return errors
        rt_h_def = out_def / "debug" / "raw" / "super_rt.h"
        if not rt_h_def.exists():
            errors.append(f"{spc.name}: missing emitted {rt_h_def}")
            return errors
        def_txt = rt_h_def.read_text()
        if "SC_RELAXED_ACQUIRE 1" in def_txt:
            errors.append(f"{spc.name}: default emit unexpectedly enabled SC_RELAXED_ACQUIRE")

        # 2. Hardened -fno-weak-relaxed-atomics --emit-c build
        out_hard = tdir / "hardened"
        rh = run([str(superc), "build", "--emit-c", "-fno-weak-relaxed-atomics", f"--out-dir={out_hard}", str(spc)])
        if rh.returncode != 0:
            errors.append(f"{spc.name}: --emit-c -fno-weak-relaxed-atomics failed:\n{rh.stderr}{rh.stdout}")
            return errors
        rt_h_hard = out_hard / "debug" / "raw" / "super_rt.h"
        hard_txt = rt_h_hard.read_text()
        if "#define SC_RELAXED_ACQUIRE 1" not in hard_txt:
            errors.append(f"{spc.name}: hardened super_rt.h missing #define SC_RELAXED_ACQUIRE 1")
        if "#define SC_MO_LD(mo) ((mo)==0?__ATOMIC_ACQUIRE:" not in hard_txt:
            errors.append(f"{spc.name}: hardened super_rt.h missing Acquire promotion for SC_MO_LD(0)")

        # 3. Compile and execute native hardened binary to confirm assertions pass
        if run_native:
            bin_path = tdir / spc.stem
            rb = run([str(superc), "build", "-fno-weak-relaxed-atomics", "-o", str(bin_path), str(spc)])
            if rb.returncode != 0:
                errors.append(f"{spc.name}: native hardened build failed:\n{rb.stderr}{rb.stdout}")
                return errors
            rx = run([str(bin_path)])
            if rx.returncode != 0:
                errors.append(f"{spc.name}: native hardened execution failed (rc={rx.returncode}):\n{rx.stderr}{rx.stdout}")
                return errors

        # 4. Run GenMC when installed on PATH
        if genmc is not None:
            raw_dir = out_def / "debug" / "raw"
            c_files = sorted(raw_dir.glob("*.c"))
            if not c_files:
                errors.append(f"{spc.name}: no .c files emitted in {raw_dir}")
                return errors
            # Combine emitted units for GenMC stateless model checking.
            rg = run([genmc, "--", f"-I{raw_dir}"] + [str(c) for c in c_files])
            if rg.returncode != 0:
                errors.append(f"{spc.name}: genmc reported an error:\n{rg.stdout}\n{rg.stderr}")
    return errors


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--superc", default="./super-c", help="Path to super-c compiler binary")
    ap.add_argument("--require-genmc", action="store_true", help="Fail if genmc is not installed")
    ap.add_argument("--no-run", action="store_true", help="Skip compiling/running native litmus binaries")
    args = ap.parse_args()

    superc = Path(args.superc).resolve()
    if not superc.exists():
        print(f"error: super-c binary not found at {superc}", file=sys.stderr)
        return 1

    genmc = shutil.which("genmc")
    if args.require_genmc and genmc is None:
        print("error: genmc not found on PATH (--require-genmc)", file=sys.stderr)
        return 1

    litmus_dir = Path(__file__).resolve().parent / "litmus"
    litmus_files = sorted(litmus_dir.glob("*.spc"))
    if not litmus_files:
        print(f"error: no litmus files in {litmus_dir}", file=sys.stderr)
        return 1

    all_errors: list[str] = []
    for spc in litmus_files:
        errs = check_litmus(superc, spc, genmc, not args.no_run)
        if errs:
            all_errors.extend(errs)
            print(f"FAIL {spc.name}")
        else:
            mode = "emit-c + hardened + run + genmc" if genmc else "emit-c + hardened + run"
            if args.no_run:
                mode = "emit-c + hardened" + (" + genmc" if genmc else "")
            print(f"OK   {spc.name} ({mode})")

    if all_errors:
        for e in all_errors:
            print(e, file=sys.stderr)
        return 1
    if genmc is None:
        print("note: genmc not installed; verified --emit-c, hardened atomics, and native litmus assertions")
    return 0


if __name__ == "__main__":
    sys.exit(main())
