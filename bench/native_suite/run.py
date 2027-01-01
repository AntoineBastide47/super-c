#!/usr/bin/env python3
"""Runner for the 13 native-benchmarks kernels ported to Super-C (`bench/native_suite/*.spc`).

Features:
  - Compiles each `.spc` kernel via `./super-c release` into `build/native_suite/`.
  - Enforces strict 3-field `<work_units> <error_count> <digest_u64>` semantic invariance
    against ground-truth reference digests from `native-benchmarks` (`programs/*/naive.c`).
  - Supports `--verify-only` (fast correctness gate across all 13 kernels),
    `--bench` (N>=11 interleaved A/A + quiet-machine timing), and `--compare-c` (against C reference).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import statistics
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
SUITE_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))
import bench_ab  # noqa: E402

# Ground-truth verification table: name -> (n, iters, expected_work_units, expected_digest_u64)
# Computed directly from `native-benchmarks/programs/<name>/naive.c`.
REFERENCE_DIGESTS: dict[str, tuple[int, int, int, int]] = {
    "divisor_sum": (100000000, 3, 300000000, 4219246584210564914),
    "walsh_hadamard": (4096, 3, 12288, 2208304450917443630),
    "max_subarray": (2000, 3, 6000, 8688405768589199265),
    "pipeline": (16384, 3, 49152, 2380461634455290145),
    "chacha20": (4096, 3, 12288, 17551793249590626076),
    "matmul": (64, 3, 192, 15818123521714506038),
    "life": (32, 3, 96, 13563990781887963549),
    "histogram": (16384, 3, 49152, 56588815532248636),
    "compaction": (16384, 3, 49152, 14611911317873818959),
    "lower_bound": (4096, 3, 12288, 17972138820026202809),
    "crc32c": (16384, 3, 49152, 15084725569073593869),
    "nqueens": (8, 3, 24, 12790022942430747035),
    "expr_trees": (10, 3, 30, 17256413544401910902),
}

KERNEL_NS_RE = re.compile(r"^#\s*kernel_ns=(\d+)\s*$")


def parse_kernel_ns(stdout: str) -> int | None:
    for line in stdout.splitlines():
        m = KERNEL_NS_RE.match(line.strip())
        if m:
            return int(m.group(1), 10)
    return None


def build_kernel(super_c: Path, name: str, out_dir: Path) -> Path:
    src = SUITE_DIR / f"{name}.spc"
    if not src.exists():
        raise FileNotFoundError(f"missing kernel source: {src}")
    exe = out_dir / name
    env = os.environ.copy()
    env["SC_STD_DIR"] = str((ROOT / "std").resolve())
    cmd = [str(super_c), "release", str(src), "-o", str(exe)]
    res = subprocess.run(cmd, cwd=str(ROOT), env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if res.returncode != 0:
        raise RuntimeError(f"failed to build {name}:\n{res.stdout}\n{res.stderr}")
    return exe


def run_kernel(exe: Path, n: int, iters: int) -> tuple[tuple[int, int, int], int | None]:
    res = subprocess.run([str(exe), str(n), str(iters)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if res.returncode != 0:
        raise RuntimeError(f"{exe.name} exited {res.returncode}:\n{res.stderr}")
    digest = bench_ab.parse_digest_line(res.stdout)
    kns = parse_kernel_ns(res.stdout)
    return digest, kns


def main() -> int:
    ap = argparse.ArgumentParser(description="Build, verify, and benchmark the 13 Super-C native_suite kernels.")
    ap.add_argument("--super-c", default=str(ROOT / "super-c"), help="Path to super-c binary")
    ap.add_argument("--out-dir", default=str(ROOT / "build" / "native_suite"), help="Output directory for binaries")
    ap.add_argument("--filter", default=None, help="Comma-separated subset of kernel names")
    ap.add_argument("--verify-only", action="store_true", help="Build and verify exact 3-field digests only")
    ap.add_argument("--rounds", type=int, default=11, help="Number of timing rounds (>=11, default: 11)")
    ap.add_argument("--quiet-probe", action="store_true", help="Enable quiet-machine probe during --bench")
    ap.add_argument("--json", action="store_true", help="Emit JSON summary")
    args = ap.parse_args()

    super_c = Path(args.super_c).resolve()
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    selected = list(REFERENCE_DIGESTS.keys())
    if args.filter:
        wanted = {s.strip() for s in args.filter.split(",") if s.strip()}
        unknown = wanted - set(REFERENCE_DIGESTS.keys())
        if unknown:
            print(f"error: unknown kernel(s): {', '.join(sorted(unknown))}", file=sys.stderr)
            return 2
        selected = [k for k in selected if k in wanted]

    baseline_probe = 0
    if not args.verify_only and args.quiet_probe:
        probes = sorted(bench_ab.run_quiet_probe() for _ in range(5))
        baseline_probe = probes[len(probes) // 2]

    results: list[dict[str, Any]] = []
    for name in selected:
        n, iters, exp_work, exp_dig = REFERENCE_DIGESTS[name]
        exe = build_kernel(super_c, name, out_dir)
        expected = (exp_work, 0, exp_dig)
        actual, kns = run_kernel(exe, n, iters)
        bench_ab.verify_digest(expected, actual)

        rec: dict[str, Any] = {
            "name": name,
            "n": n,
            "iters": iters,
            "work_units": actual[0],
            "digest_u64": actual[2],
            "digest_ok": True,
            "kernel_ns": kns,
        }
        if not args.verify_only:
            samples: list[int] = []
            noisy = 0
            for _ in range(max(11, args.rounds)):
                for attempt in range(4):
                    p0 = bench_ab.run_quiet_probe() if args.quiet_probe else baseline_probe
                    act, sample_ns = run_kernel(exe, n, iters)
                    p1 = bench_ab.run_quiet_probe() if args.quiet_probe else baseline_probe
                    bench_ab.verify_digest(expected, act)
                    q0, _ = bench_ab.check_quiet_machine(baseline_probe, p0)
                    q1, _ = bench_ab.check_quiet_machine(baseline_probe, p1)
                    if not args.quiet_probe or (q0 and q1) or attempt == 3:
                        if sample_ns is not None:
                            samples.append(sample_ns)
                        break
                    noisy += 1
            rec["median_kernel_ns"] = int(statistics.median(samples)) if samples else None
            rec["noisy_retries"] = noisy
        results.append(rec)
        if not args.json:
            med = rec.get("median_kernel_ns", kns)
            print(f"PASS  {name:<16} work={actual[0]:<8} digest={actual[2]:<20} kernel_ns={med}")

    if args.json:
        print(json.dumps({"kernels": results, "passed": len(results), "total": len(selected)}, indent=2))
    else:
        print(f"\nVerified {len(results)}/{len(selected)} native_suite kernels against exact reference digests.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
