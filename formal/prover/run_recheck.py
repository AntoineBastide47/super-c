#!/usr/bin/env python3
"""Compile and run the independent C11 certificate rechecker (`recheck.c`).

Checks:
  1. Negative certificate suite: asserts `recheck` rejects every corrupted LRAT,
     LRAT_INC, and THEORY certificate (bad hints, missing empty clause, non-positive
     Farkas multipliers, 0 <= 0 leaves, uncancelled atoms, swapped split sides,
     cyclic split trees, forged term bounds, forward cut refs, bad X_CONST).
  2. Live Super-C proof corpus: compiles a self-contained multi-theory `.spc` file
     with `SC_PROVE_DUMP` and rechecks 100% of dumped LRAT, LRAT_INC, and THEORY
     certificates.
  3. Live `kernel_test` suite: runs `tests/prove/kernel_test.spc` with
     `SC_PROVE_DUMP` (single-process `--test-no-fork`) and rechecks 100% of dumped
     certificates (all fact kinds, cuts, products, fixed operands, splits, LRAT).
  4. Optional external `cake_lpr` / `lrat-check` cross-check when found on `PATH`.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RECHECK_C = Path(__file__).resolve().parent / "recheck.c"

# Self-contained `.spc` corpus exercising linear arithmetic, nonlinear products,
# splits, bit-blasting, unsigned div/rem, wide integers, structs, arrays, and `nat`.
RICH_CORPUS_SPC = """\
struct Pair {
    a: i32,
    b: i32,
}

fn struct_sel(x: i32, y: i32) i32
    requires x >= 0 && y >= 0 && x <= 100 && y <= 100
{
    let p = Pair { a: x, b: y };
    assert p.a + p.b >= 0 && p.a + p.b <= 200 by {};
    return p.a + p.b;
}

lemma array_bounds(a: [i32; 4], i: usize)
    requires i < 4
    requires a[0] == 10 && a[1] == 20 && a[2] == 30 && a[3] == 40
    ensures a[i] >= 10 && a[i] <= 40
{
    if i == 0 || i == 1 || i == 2 {}
}

lemma nonlin_square(x: i32)
    requires x >= -10 && x <= 10
    ensures x * x >= 0
{}

lemma nonlin_prod_pos(x: i32, y: i32)
    requires x >= 1 && x <= 20
    requires y >= 2 && y <= 20
    ensures x * y >= 2
{}

lemma bit_mask(x: u64)
    ensures (x & 0xFFu64) <= 255u64
{}

lemma bit_xor_comm(x: u32, y: u32)
    ensures (x ^ y) == (y ^ x)
{}

lemma bit_u128(x: u128, y: u128)
    requires x <= 1000u128 && y <= 1000u128
    ensures x + y <= 2000u128
{}

lemma int_split(x: i32)
    requires x >= 0 && x <= 5
    requires 2 * x != 3
    ensures x * 2 <= 10
{}

lemma div_rem_bound(x: u32)
    ensures (x % 7u32) < 7u32
{}

lemma nat_arith(n: nat, m: nat)
    ensures n + m >= n && n * m >= 0
{}

fn main() i32 {
    return struct_sel(3, 4) - 7;
}
"""

# Baseline valid certificates used to verify both positive acceptance and targeted corruptions.
VALID_LRAT = """\
LRAT 2 3
C 1 0
C 2 1 2
C 1 3
S 4 1 2 | 2 1 2
S 5 0 | 2 3 4
END
"""

VALID_THEORY_FARKAS = """\
THEORY 2 1
T 0 2 32 1 0 0 0 1 -2147483648 1 2147483647 0
ROWS 2
R 1 1 1:0
R 0 1 -1:0
EQS 0
NEQS 0
LITS 0
FACTS 0
CARGS 0
NODES 1
ND 0 4294967295 0 4294967295 4294967295 0 2
MULTS 2
M 1 0 0
M 1 0 1
TREES 1
TR 0 4294967295 4294967295 0
CUTS 0
PRODS 0
MONOS 0
END 0 0 4294967295
"""

NEGATIVE_CERTS = {
    "lrat_bad_hint": """\
LRAT 2 3
C 1 0
C 2 1 2
C 1 3
S 4 1 2 | 1 2
S 5 0 | 2 3 4
END
""",
    "lrat_no_empty": """\
LRAT 2 3
C 1 0
C 2 1 2
C 1 3
S 4 1 2 | 2 1 2
END
""",
    "lrat_nonseq_id": """\
LRAT 2 3
C 1 0
C 2 1 2
C 1 3
S 5 1 2 | 2 1 2
S 6 0 | 2 3 5
END
""",
    "lrat_inc_wrong_unit": """\
LRAT_INC 2 2 2
C 1 0
C 2 1 3
O 1 0
O 2 1
S 3 1 3 | 2 1 2
END
""",
    "theory_zero_const_leaf": """\
THEORY 2 1
T 0 2 32 1 0 0 0 1 -2147483648 1 2147483647 0
ROWS 2
R 0 1 1:0
R 0 1 -1:0
EQS 0
NEQS 0
LITS 0
FACTS 0
CARGS 0
NODES 1
ND 0 4294967295 0 4294967295 4294967295 0 2
MULTS 2
M 1 0 0
M 1 0 1
TREES 1
TR 0 4294967295 4294967295 0
CUTS 0
PRODS 0
MONOS 0
END 0 0 4294967295
""",
    "theory_nonpos_mult": """\
THEORY 2 1
T 0 2 32 1 0 0 0 1 -2147483648 1 2147483647 0
ROWS 2
R -1 1 1:0
R 0 1 -1:0
EQS 0
NEQS 0
LITS 0
FACTS 0
CARGS 0
NODES 1
ND 0 4294967295 0 4294967295 4294967295 0 2
MULTS 2
M -1 0 0
M -1 0 1
TREES 1
TR 0 4294967295 4294967295 0
CUTS 0
PRODS 0
MONOS 0
END 0 0 4294967295
""",
    "theory_uncanceled_atom": """\
THEORY 2 1
T 0 2 32 1 0 0 0 1 -2147483648 1 2147483647 0
ROWS 2
R 1 1 1:0
R 0 1 -1:0
EQS 0
NEQS 0
LITS 0
FACTS 0
CARGS 0
NODES 1
ND 0 4294967295 0 4294967295 4294967295 0 2
MULTS 2
M 2 0 0
M 1 0 1
TREES 1
TR 0 4294967295 4294967295 0
CUTS 0
PRODS 0
MONOS 0
END 0 0 4294967295
""",
    "theory_wrong_split_side": """\
THEORY 2 1
T 0 2 32 1 0 0 0 1 -2147483648 1 2147483647 0
ROWS 2
R 0 1 1:0
R 0 1 -1:0
EQS 0
NEQS 0
LITS 0
FACTS 0
CARGS 0
NODES 3
ND 1 0 0 1 2 0 0
ND 0 4294967295 0 4294967295 4294967295 0 2
ND 0 4294967295 0 4294967295 4294967295 2 2
MULTS 4
M 1 0 0
M 1 4 0
M 1 0 0
M 1 4 0
TREES 1
TR 0 4294967295 4294967295 0
CUTS 0
PRODS 0
MONOS 0
END 0 0 4294967295
""",
    "theory_cyclic_split": """\
THEORY 2 1
T 0 2 32 1 0 0 0 1 -2147483648 1 2147483647 0
ROWS 0
EQS 0
NEQS 0
LITS 0
FACTS 0
CARGS 0
NODES 2
ND 1 0 0 0 1 0 0
ND 0 4294967295 0 4294967295 4294967295 0 0
MULTS 0
TREES 1
TR 0 4294967295 4294967295 0
CUTS 0
PRODS 0
MONOS 0
END 0 0 4294967295
""",
    "theory_forged_term_bound": """\
THEORY 2 1
T 0 2 32 1 0 0 0 1 0 1 2147483647 0
ROWS 1
R 1 1 1:0
EQS 0
NEQS 0
LITS 0
FACTS 0
CARGS 0
NODES 1
ND 0 4294967295 0 4294967295 4294967295 0 2
MULTS 2
M 1 0 0
M 1 1 0
TREES 1
TR 0 4294967295 4294967295 0
CUTS 0
PRODS 0
MONOS 0
END 0 0 4294967295
""",
    "theory_forged_eq": """\
THEORY 2 2
T 0 0 32 1 0 0 1 1 -2147483648 1 2147483647 0
T 1 0 32 1 0 0 2 1 -2147483648 1 2147483647 0
ROWS 0
EQS 0
NEQS 0
LITS 0
FACTS 1
F 0 0 1 0 0
CARGS 0
NODES 0
MULTS 0
TREES 0
CUTS 0
PRODS 0
MONOS 0
END 3 0 4294967295
""",
    "theory_same_const_end": """\
THEORY 2 2
T 0 0 32 1 0 0 7 1 -2147483648 1 2147483647 0
T 1 0 32 1 0 0 7 1 -2147483648 1 2147483647 0
ROWS 0
EQS 1
E 0 1
NEQS 0
LITS 0
FACTS 1
F 0 0 1 0 0
CARGS 0
NODES 0
MULTS 0
TREES 0
CUTS 0
PRODS 0
MONOS 0
END 3 0 4294967295
""",
    "theory_cut_self_ref": """\
THEORY 2 1
T 0 2 32 1 0 0 0 1 -2147483648 1 2147483647 0
ROWS 1
R 1 1 1:0
EQS 0
NEQS 0
LITS 0
FACTS 0
CARGS 0
NODES 1
ND 0 4294967295 0 4294967295 4294967295 1 1
MULTS 2
M 1 8 0
M 1 8 0
TREES 1
TR 0 4294967295 4294967295 0
CUTS 1
CU 0 1 0
PRODS 0
MONOS 0
END 0 0 4294967295
""",
}


def compile_recheck(out_bin: Path) -> None:
    cc = os.environ.get("CC", "cc")
    cmd = [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(RECHECK_C), "-o", str(out_bin)]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        sys.stderr.write(f"error: failed to compile {RECHECK_C}:\n{res.stderr}\n")
        sys.exit(1)


def run_recheck_file(recheck_bin: Path, path: Path, export_dir: Path | None = None) -> tuple[int, str, str]:
    cmd = [str(recheck_bin)]
    if export_dir is not None:
        cmd.extend(["--export-lrat-dir", str(export_dir)])
    cmd.append(str(path))
    res = subprocess.run(cmd, capture_output=True, text=True)
    return res.returncode, res.stdout.strip(), res.stderr.strip()


def parse_counts(stdout: str) -> dict[str, int]:
    m = re.search(
        r"recheck: lrat=(\d+) lrat_inc=(\d+) theory=(\d+) total=(\d+) failed=(\d+)",
        stdout,
    )
    if not m:
        raise RuntimeError(f"unexpected recheck output: {stdout!r}")
    return {
        "lrat": int(m.group(1)),
        "lrat_inc": int(m.group(2)),
        "theory": int(m.group(3)),
        "total": int(m.group(4)),
        "failed": int(m.group(5)),
    }


def check_synthetic(recheck_bin: Path, tmp: Path) -> None:
    for name, content in [("valid_lrat", VALID_LRAT), ("valid_theory_farkas", VALID_THEORY_FARKAS)]:
        p = tmp / f"{name}.txt"
        p.write_text(content)
        rc, out, err = run_recheck_file(recheck_bin, p)
        if rc != 0:
            raise RuntimeError(f"baseline {name} unexpectedly rejected: {out} {err}")

    rejected = 0
    for name, content in NEGATIVE_CERTS.items():
        p = tmp / f"neg_{name}.txt"
        p.write_text(content)
        rc, out, err = run_recheck_file(recheck_bin, p)
        if rc == 0:
            raise RuntimeError(f"negative cert {name} was WRONGLY ACCEPTED: {out}")
        rejected += 1
    print(f"[ok] negative certificate suite: {rejected}/{len(NEGATIVE_CERTS)} corrupted proofs rejected")


def check_external_lrat(export_dir: Path) -> None:
    tool = shutil.which("cake_lpr") or shutil.which("lrat-check")
    if not tool:
        print("[info] external LRAT checker (cake_lpr / lrat-check) not on PATH; skipped optional cross-check")
        return
    cnfs = sorted(export_dir.glob("cert_*.cnf"))
    for cnf in cnfs:
        lrat = cnf.with_suffix(".lrat")
        res = subprocess.run([tool, str(cnf), str(lrat)], capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"{tool} rejected {cnf.name}: {res.stdout} {res.stderr}")
    print(f"[ok] external {Path(tool).name} cross-checked {len(cnfs)} DIMACS LRAT certificates")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--superc", default=str(ROOT / "super-c"), help="Path to super-c binary")
    ap.add_argument("--skip-kernel-test", action="store_true", help="Skip running tests/prove/kernel_test.spc")
    args = ap.parse_args()

    superc = Path(args.superc).resolve()
    if not superc.is_file():
        sys.stderr.write(f"error: super-c binary not found: {superc}\n")
        return 2

    with tempfile.TemporaryDirectory(prefix="sc_recheck_") as td:
        tmp = Path(td)
        recheck_bin = tmp / "recheck"
        compile_recheck(recheck_bin)
        print(f"[ok] compiled {RECHECK_C.name} (-std=c11 -O2 -Wall -Wextra -Werror)")

        check_synthetic(recheck_bin, tmp)

        # 1. Rich standalone multi-theory corpus
        corpus_spc = tmp / "rich_corpus.spc"
        corpus_bin = tmp / "rich_corpus_bin"
        corpus_dump = tmp / "rich_corpus_certs.txt"
        corpus_spc.write_text(RICH_CORPUS_SPC)
        env = os.environ.copy()
        env["SC_NO_CACHE"] = "1"
        env["SC_NO_EMIT_CACHE"] = "1"
        env["SC_NO_TU_CACHE"] = "1"
        env["SC_NO_PROVE_CACHE"] = "1"
        env["SC_PROVE_DUMP"] = str(corpus_dump)
        res = subprocess.run(
            [str(superc), "build", str(corpus_spc), "-o", str(corpus_bin)],
            cwd=str(ROOT),
            env=env,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            sys.stderr.write(f"error: rich corpus build failed:\n{res.stdout}\n{res.stderr}\n")
            return 1
        export_dir = tmp / "lrat_dimacs"
        export_dir.mkdir()
        rc, out, err = run_recheck_file(recheck_bin, corpus_dump, export_dir=export_dir)
        if rc != 0:
            sys.stderr.write(f"error: recheck failed on rich corpus:\n{out}\n{err}\n")
            return 1
        c1 = parse_counts(out)
        if c1["lrat"] == 0 or c1["lrat_inc"] == 0 or c1["theory"] == 0 or c1["failed"] != 0:
            sys.stderr.write(f"error: incomplete rich corpus coverage: {c1}\n")
            return 1
        print(f"[ok] rich corpus rechecked: {out}")

        # 2. Live kernel_test suite (pre-build without dump, then run single-process with dump)
        if not args.skip_kernel_test:
            ktest_dump = tmp / "kernel_test_certs.txt"
            res_build = subprocess.run(
                [str(superc), "test", "--no-run", "--quiet", "--filter=kernel_test"],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
            )
            if res_build.returncode != 0:
                sys.stderr.write(f"error: kernel_test build failed:\n{res_build.stdout}\n{res_build.stderr}\n")
                return 1
            kenv = os.environ.copy()
            kenv["SC_PROVE_DUMP"] = str(ktest_dump)
            res_run = subprocess.run(
                [str(superc), "test", "--no-build", "--test-no-fork", "--quiet", "--filter=kernel_test"],
                cwd=str(ROOT),
                env=kenv,
                capture_output=True,
                text=True,
            )
            if res_run.returncode != 0:
                sys.stderr.write(f"error: kernel_test run failed:\n{res_run.stdout}\n{res_run.stderr}\n")
                return 1
            rc, out, err = run_recheck_file(recheck_bin, ktest_dump)
            if rc != 0:
                sys.stderr.write(f"error: recheck failed on kernel_test:\n{out}\n{err}\n")
                return 1
            c2 = parse_counts(out)
            if c2["theory"] == 0 or c2["failed"] != 0:
                sys.stderr.write(f"error: incomplete kernel_test coverage: {c2}\n")
                return 1
            print(f"[ok] kernel_test rechecked: {out}")

        check_external_lrat(export_dir)
    return 0


if __name__ == "__main__":
    sys.exit(main())
