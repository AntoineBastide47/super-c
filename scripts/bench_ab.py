#!/usr/bin/env python3
"""Before/after self-compile benchmark runner and comparison table generator.

Workflow:
  1. Stash uncommitted changes in --repo (`git stash push`).
  2. Run `./super-c bench --filter=<filter>` with `SC_BENCH_OUT` -> `before.json` (+ `before.txt`).
  3. Restore the stash (`git stash pop`), guaranteed via try/finally.
  4. Re-run `./super-c bench --filter=<filter>` with `SC_BENCH_OUT` -> `after.json` (+ `after.txt`).
  5. Parse both outputs (JSON from `SC_BENCH_OUT` or raw stdout `.txt`) and print + save a full
     before/after comparison table.
"""

from __future__ import annotations

import argparse
import difflib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    capture: bool = False,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        text=True,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.PIPE if capture else None,
        check=False,
    )


def git_output(repo: Path, *args: str) -> str:
    res = run_cmd(["git", *args], cwd=repo, capture=True)
    if res.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed:\n{res.stderr.strip()}")
    return res.stdout.strip()


def has_uncommitted_changes(repo: Path, include_untracked: bool) -> bool:
    status = git_output(repo, "status", "--porcelain")
    for line in status.splitlines():
        if not line:
            continue
        if include_untracked or not line.startswith("??"):
            return True
    return False


def clean_bench_artifacts(repo: Path) -> None:
    build_dir = repo / "build"
    for rel in ("bench", "bench-bin", "bench_root.spc", "bench_scan.spc"):
        target = build_dir / rel
        if target.is_dir():
            shutil.rmtree(target, ignore_errors=True)
        elif target.exists():
            target.unlink()


def run_bench_once(
    *,
    repo: Path,
    label: str,
    bench_filter: str,
    json_path: Path,
    log_path: Path,
    clean_bench: bool,
    rounds: int | None,
    jobs: str | None,
    no_fresh: bool,
    no_warmup: bool,
    extra_args: list[str],
) -> None:
    if clean_bench:
        clean_bench_artifacts(repo)
    if json_path.exists():
        json_path.unlink()

    env = os.environ.copy()
    # transpile_bench.spc writes its full v3 JSON record to SC_BENCH_OUT.
    env["SC_BENCH_OUT"] = str(json_path.resolve())
    env["SC_STD_DIR"] = str((repo / "std").resolve())
    env["SC_NO_CACHE"] = "1"
    env["SC_NO_EMIT_CACHE"] = "1"
    env["SC_NO_TU_CACHE"] = "1"
    if rounds is not None:
        env["SC_BENCH_ROUNDS"] = str(rounds)
    if jobs is not None:
        env["SC_BENCH_JOBS"] = jobs
    if no_fresh:
        env["SC_BENCH_NO_FRESH"] = "1"
    if no_warmup:
        env["SC_BENCH_NO_WARMUP"] = "1"

    cmd = [str((repo / "super-c").resolve()), "bench", f"--filter={bench_filter}", *extra_args]
    print(f"\n==> [{label}] running: {' '.join(cmd)}", flush=True)

    with log_path.open("w", encoding="utf-8") as log_file:
        proc = subprocess.Popen(
            cmd,
            cwd=str(repo),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
        )
        assert proc.stdout is not None
        for line in proc.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            log_file.write(line)
        rc = proc.wait()

    if rc != 0:
        raise RuntimeError(f"[{label}] benchmark failed with exit code {rc} (log: {log_path})")


def parse_stdout_report(text: str) -> dict[str, Any]:
    """Parse raw `super-c bench --filter=self_compile` (or `self_transpile`) stdout text."""
    rec: dict[str, Any] = {
        "v": 3,
        "lane": "self_compile",
        "build_id": "unknown",
        "cpu": "unknown",
        "profile": "release",
        "corpus": {},
        "modes": [],
    }

    m = re.search(
        r"(\d+)\s+modules,\s+(\d+)\s+decls,\s+(\d+)\s+lines,\s+(\d+)\s+tokens,\s+"
        r"([\d.]+)\s+KiB\s+source\s+->\s+([\d.]+)\s+KiB\s+(objects|C)(?:,\s+([\d.]+)\s+KiB\s+binary)?",
        text,
    )
    if m:
        rec["corpus"]["modules"] = int(m.group(1))
        rec["corpus"]["decls"] = int(m.group(2))
        rec["corpus"]["lines"] = int(m.group(3))
        rec["corpus"]["tokens"] = int(m.group(4))
        rec["corpus"]["src_bytes"] = int(round(float(m.group(5)) * 1024.0))
        if m.group(7) == "objects":
            rec["corpus"]["obj_bytes"] = int(round(float(m.group(6)) * 1024.0))
            rec["lane"] = "self_compile"
        else:
            rec["corpus"]["c_bytes"] = int(round(float(m.group(6)) * 1024.0))
            rec["lane"] = "self_transpile"
        if m.group(8):
            rec["corpus"]["bin_bytes"] = int(round(float(m.group(8)) * 1024.0))

    m = re.search(
        r"(\d+)\s+AST\s+nodes;\s+([^;]+?);\s+build\s+(\S+);.*?\(([^)]+)\s+profile\)",
        text,
    )
    if m:
        rec["corpus"]["nodes"] = int(m.group(1))
        rec["cpu"] = m.group(2).strip()
        rec["build_id"] = m.group(3).strip()
        rec["profile"] = m.group(4).strip()

    m = re.search(r"peak RSS\s+([\d.]+)\s+MiB\s+\(this process", text)
    if m:
        rec["peak_rss_mib"] = float(m.group(1))

    mode_re = re.compile(r"^\s*jobs=(\d+),\s+(\d+)\s+rounds\s*$")
    phase_re = re.compile(
        r"^\s*([a-z_]+)\s+([\d.]+)\s+([\d.]+)\s+(?:[\d.]+|-)\s+(?:[\d.]+|-)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\b"
    )
    dist_re = re.compile(
        r"^\s*(wall ms|cpu ms|Mcyc)\s+min\s+([\d.]+)\s*\|\s*median\s+([\d.]+)\s*\|\s*p95\s+([\d.]+)\s*\|\s*sd\s+([\d.]+)"
    )
    heap_re = re.compile(r"^\s*heap:\s+([\d.]+)\s+MiB\s+requested per round")
    fresh_re = re.compile(r"^\s*peak memory of one build in a process of its own:\s+([\d.]+)\s+MiB")

    cur: dict[str, Any] | None = None
    for line in text.splitlines():
        mm = mode_re.match(line)
        if mm:
            cur = {"jobs": int(mm.group(1)), "rounds": int(mm.group(2)), "phases": {}}
            rec["modes"].append(cur)
            continue
        if cur is None:
            continue
        pm = phase_re.match(line)
        if pm and pm.group(1) not in ("phase", "wall", "cpu"):
            cur["phases"][pm.group(1)] = {
                "wall_ms": float(pm.group(2)),
                "cpu_ms": float(pm.group(3)),
                "mcyc": float(pm.group(4)),
                "kalloc": float(pm.group(5)),
                "mib": float(pm.group(6)),
            }
            continue
        dm = dist_re.match(line)
        if dm:
            key = {"wall ms": "wall_ms", "cpu ms": "cpu_ms", "Mcyc": "mcyc"}[dm.group(1)]
            cur[key] = {
                "min": float(dm.group(2)),
                "median": float(dm.group(3)),
                "p95": float(dm.group(4)),
                "sd": float(dm.group(5)),
            }
            continue
        hm = heap_re.match(line)
        if hm:
            cur["heap_mib"] = float(hm.group(1))
            continue
        fm = fresh_re.match(line)
        if fm:
            cur["fresh_peak_mib"] = float(fm.group(1))
            continue

    if not rec["modes"]:
        raise ValueError("Could not parse any benchmark modes from stdout report")
    return rec


def load_record(path: Path) -> dict[str, Any]:
    text = path.read_text(encoding="utf-8").strip()
    if not text:
        raise ValueError(f"Empty benchmark file: {path}")
    # Try JSON / JSONL first (from SC_BENCH_OUT).
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    if lines[-1].startswith("{"):
        return json.loads(lines[-1])
    return parse_stdout_report(text)


def fmt_delta(before: float, after: float, prec: int = 2) -> tuple[str, str]:
    diff = after - before
    sign = "+" if diff > 0 else ""
    d_str = f"{sign}{diff:.{prec}f}"
    if abs(before) < 1e-12:
        p_str = "n/a" if abs(diff) > 1e-12 else "0.00%"
    else:
        pct = (diff / before) * 100.0
        p_str = f"{sign}{pct:.2f}%"
    return d_str, p_str


def fmt_int_delta(before: int, after: int) -> tuple[str, str]:
    diff = after - before
    sign = "+" if diff > 0 else ""
    d_str = f"{sign}{diff:,}"
    if before == 0:
        p_str = "n/a" if diff != 0 else "0.00%"
    else:
        pct = (diff / before) * 100.0
        p_str = f"{sign}{pct:.2f}%"
    return d_str, p_str


def render_md_table(headers: list[str], rows: list[list[str]], right_align: set[int]) -> str:
    widths = [len(h) for h in headers]
    for row in rows:
        for i, cell in enumerate(row):
            widths[i] = max(widths[i], len(cell))

    def fmt_row(cols: list[str]) -> str:
        parts = []
        for i, c in enumerate(cols):
            if i in right_align:
                parts.append(c.rjust(widths[i]))
            else:
                parts.append(c.ljust(widths[i]))
        return "| " + " | ".join(parts) + " |"

    sep = []
    for i, w in enumerate(widths):
        if i in right_align:
            sep.append("-" * max(1, w - 1) + ":")
        else:
            sep.append("-" * max(1, w))

    out = [fmt_row(headers), "| " + " | ".join(sep) + " |"]
    for row in rows:
        out.append(fmt_row(row))
    return "\n".join(out)


def build_comparison_report(before: dict[str, Any], after: dict[str, Any]) -> str:
    sections: list[str] = []
    lane = after.get("lane", before.get("lane", "unknown"))
    cpu = after.get("cpu", before.get("cpu", "unknown"))
    profile = after.get("profile", before.get("profile", "unknown"))
    sections.append(f"# Super-C A/B Benchmark Comparison (`{lane}`)")
    sections.append("")
    sections.append(f"- **CPU:** {cpu}")
    sections.append(f"- **Profile:** `{profile}`")
    sections.append(f"- **Before build_id:** `{before.get('build_id', 'n/a')}`")
    sections.append(f"- **After build_id:** `{after.get('build_id', 'n/a')}`")

    bc = before.get("corpus", {})
    ac = after.get("corpus", {})
    corpus_keys = [
        ("modules", "Modules"),
        ("decls", "Decls"),
        ("lines", "Lines"),
        ("tokens", "Tokens"),
        ("nodes", "AST Nodes"),
        ("src_bytes", "Source bytes"),
        ("obj_bytes", "Object bytes"),
        ("c_bytes", "C bytes"),
        ("bin_bytes", "Binary bytes"),
    ]
    corpus_rows: list[list[str]] = []
    for key, label in corpus_keys:
        if key in bc or key in ac:
            bv = int(bc.get(key, 0))
            av = int(ac.get(key, 0))
            d_str, p_str = fmt_int_delta(bv, av)
            corpus_rows.append([label, f"{bv:,}", f"{av:,}", d_str, p_str])

    if corpus_rows:
        sections.append("")
        sections.append("## Corpus & Output Sizes")
        sections.append("")
        sections.append(
            render_md_table(
                ["Metric", "Before", "After", "Delta", "Delta %"],
                corpus_rows,
                {1, 2, 3, 4},
            )
        )

    b_modes = {m["jobs"]: m for m in before.get("modes", [])}
    a_modes = {m["jobs"]: m for m in after.get("modes", [])}
    all_jobs = sorted(set(b_modes.keys()) & set(a_modes.keys()))

    for jobs in all_jobs:
        bm = b_modes[jobs]
        am = a_modes[jobs]
        mode_title = "Serial (jobs=1)" if jobs == 1 else f"Parallel (jobs={jobs})"
        sections.append("")
        sections.append(f"## {mode_title}")
        sections.append("")

        summary_rows: list[list[str]] = []

        def add_dist(label: str, key: str, field: str, prec: int = 2) -> None:
            if key in bm and key in am and field in bm[key] and field in am[key]:
                bv = float(bm[key][field])
                av = float(am[key][field])
                d_str, p_str = fmt_delta(bv, av, prec)
                summary_rows.append([label, f"{bv:.{prec}f}", f"{av:.{prec}f}", d_str, p_str])

        add_dist("Wall ms (median)", "wall_ms", "median", 1)
        add_dist("Wall ms (min)", "wall_ms", "min", 1)
        add_dist("Wall ms (p95)", "wall_ms", "p95", 1)
        add_dist("CPU ms (median)", "cpu_ms", "median", 1)
        add_dist("CPU ms (p95)", "cpu_ms", "p95", 1)
        add_dist("Mcyc (median)", "mcyc", "median", 1)
        add_dist("Mcyc (min)", "mcyc", "min", 1)
        add_dist("Mcyc (p95)", "mcyc", "p95", 1)

        bt = bm.get("phases", {}).get("total", {})
        at = am.get("phases", {}).get("total", {})
        for label, field, prec in [
            ("Total Kalloc", "kalloc", 1),
            ("Total alloc MiB", "mib", 2),
        ]:
            if field in bt and field in at:
                bv = float(bt[field])
                av = float(at[field])
                d_str, p_str = fmt_delta(bv, av, prec)
                summary_rows.append([label, f"{bv:.{prec}f}", f"{av:.{prec}f}", d_str, p_str])

        for label, field, prec in [
            ("Heap requested / round (MiB)", "heap_mib", 2),
            ("Fresh build peak RSS (MiB)", "fresh_peak_mib", 2),
        ]:
            if field in bm and field in am:
                bv = float(bm[field])
                av = float(am[field])
                d_str, p_str = fmt_delta(bv, av, prec)
                summary_rows.append([label, f"{bv:.{prec}f}", f"{av:.{prec}f}", d_str, p_str])

        sections.append("### Summary")
        sections.append("")
        sections.append(
            render_md_table(
                ["Metric", "Before", "After", "Delta", "Delta %"],
                summary_rows,
                {1, 2, 3, 4},
            )
        )

        b_phases = bm.get("phases", {})
        a_phases = am.get("phases", {})
        phase_names = list(b_phases.keys())
        for name in a_phases.keys():
            if name not in phase_names:
                phase_names.append(name)

        phase_rows: list[list[str]] = []
        movers: list[tuple[float, str, float, float, float, float]] = []
        for pname in phase_names:
            bp = b_phases.get(pname, {})
            ap = a_phases.get(pname, {})
            bw, aw = float(bp.get("wall_ms", 0.0)), float(ap.get("wall_ms", 0.0))
            bmcyc, amcyc = float(bp.get("mcyc", 0.0)), float(ap.get("mcyc", 0.0))
            bka, aka = float(bp.get("kalloc", 0.0)), float(ap.get("kalloc", 0.0))
            bmib, amib = float(bp.get("mib", 0.0)), float(ap.get("mib", 0.0))

            _, wp = fmt_delta(bw, aw, 1)
            _, mp = fmt_delta(bmcyc, amcyc, 1)
            _, kp = fmt_delta(bka, aka, 1)
            _, bpct = fmt_delta(bmib, amib, 2)

            if pname not in ("total", "lex"):
                movers.append((abs(amcyc - bmcyc), pname, amcyc - bmcyc, aka - bka, amib - bmib, bmcyc))

            phase_rows.append(
                [
                    pname,
                    f"{bw:.1f}",
                    f"{aw:.1f}",
                    wp,
                    f"{bmcyc:.1f}",
                    f"{amcyc:.1f}",
                    mp,
                    f"{bka:.1f}",
                    f"{aka:.1f}",
                    kp,
                    f"{bmib:.1f}",
                    f"{amib:.1f}",
                    bpct,
                ]
            )

        movers.sort(reverse=True)
        top_movers = [m for m in movers[:3] if m[0] >= 1.0]
        if top_movers:
            parts = []
            for _, pname, dm, dk, db, bm0 in top_movers:
                _, mp0 = fmt_delta(bm0, bm0 + dm, 1)
                parts.append(f"`{pname}` ({dm:+.1f} Mcyc / {mp0}, {dk:+.1f} Kalloc, {db:+.1f} MiB)")
            sections.append("")
            sections.append("**Top phase movers (by |Δ Mcyc|):** " + "; ".join(parts))

        sections.append("")
        sections.append("### Per-Phase Breakdown (Wall ms, Mcyc, Kalloc, Alloc MiB)")
        sections.append("")
        sections.append(
            render_md_table(
                [
                    "Phase",
                    "Wall B",
                    "Wall A",
                    "Wall %",
                    "Mcyc B",
                    "Mcyc A",
                    "Mcyc %",
                    "Kalloc B",
                    "Kalloc A",
                    "Kalloc %",
                    "MiB B",
                    "MiB A",
                    "MiB %",
                ],
                phase_rows,
                set(range(1, 13)),
            )
        )

    if "peak_rss_mib" in before and "peak_rss_mib" in after:
        br = float(before["peak_rss_mib"])
        ar = float(after["peak_rss_mib"])
        d_str, p_str = fmt_delta(br, ar, 2)
        sections.append("")
        sections.append(
            f"**Bench process peak RSS (all rounds):** {br:.2f} MiB -> {ar:.2f} MiB ({d_str} MiB, {p_str})"
        )

    sections.append("")
    return "\n".join(sections)


_HEX_ADDR_RE = re.compile(r"\b0x[0-9a-fA-F]{6,}\b")
_OBJDUMP_HDR_RE = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$")
_OBJDUMP_INSN_RE = re.compile(r"^\s*[0-9a-fA-F]+:\s+(.*)$")
_OTOOL_INSN_RE = re.compile(r"^[0-9a-fA-F]+\t(.*)$")


def normalize_insn(line: str) -> str:
    s = line.strip()
    # Collapse tabs/spaces and mask absolute virtual addresses (>= 6 hex digits) so shifted
    # code layouts do not swamp real instruction differences.
    s = re.sub(r"\s+", " ", s)
    s = _HEX_ADDR_RE.sub("<addr>", s)
    return s


def disassemble_binary(bin_path: Path) -> dict[str, list[str]]:
    if not bin_path.exists():
        raise RuntimeError(f"cannot disassemble missing binary: {bin_path}")
    use_otool = sys.platform == "darwin" and shutil.which("otool") is not None
    if use_otool:
        cmd = ["otool", "-tvV", str(bin_path)]
    elif shutil.which("objdump") is not None:
        cmd = ["objdump", "-d", "--no-show-raw-insn", str(bin_path)]
    else:
        raise RuntimeError("neither 'otool' nor 'objdump' is available in PATH for --diff-asm")

    res = subprocess.run(cmd, text=True, capture_output=True)
    if res.returncode != 0:
        raise RuntimeError(f"{cmd[0]} failed on {bin_path}: {res.stderr.strip()}")

    funcs: dict[str, list[str]] = {}
    cur: str | None = None
    for raw in res.stdout.splitlines():
        if use_otool:
            m = _OTOOL_INSN_RE.match(raw)
            if m:
                if cur is not None:
                    funcs[cur].append(normalize_insn(m.group(1)))
            elif raw.endswith(":") and not raw.startswith((" ", "\t")) and not raw.endswith("):"):
                name = raw[:-1].strip()
                if name and not name.startswith("/"):
                    cur = name
                    funcs.setdefault(cur, [])
        else:
            mh = _OBJDUMP_HDR_RE.match(raw)
            if mh:
                cur = mh.group(1)
                funcs.setdefault(cur, [])
            else:
                mi = _OBJDUMP_INSN_RE.match(raw)
                if mi and cur is not None:
                    ins = mi.group(1).strip()
                    if ins:
                        funcs[cur].append(normalize_insn(ins))
    return funcs


def build_asm_diff_report(
    before_bin: Path,
    after_bin: Path,
    symbol_filters: list[str] | None = None,
    max_symbols: int = 10,
    max_diff_lines: int = 160,
) -> str:
    b_funcs = disassemble_binary(before_bin)
    a_funcs = disassemble_binary(after_bin)
    common = sorted(set(b_funcs.keys()) & set(a_funcs.keys()))

    if symbol_filters:
        selected = [s for s in common if any(f in s for f in symbol_filters)]
    else:
        changed: list[tuple[int, int, str]] = []
        for sym in common:
            bl = b_funcs[sym]
            al = a_funcs[sym]
            if bl != al:
                changed.append((abs(len(al) - len(bl)), max(len(bl), len(al)), sym))
        changed.sort(reverse=True)
        selected = [sym for _, _, sym in changed[:max_symbols]]

    lines: list[str] = [
        "## Hot Function Assembly Diff",
        "",
        f"- **Before binary:** `{before_bin}`",
        f"- **After binary:** `{after_bin}`",
    ]
    if not selected:
        lines.append("")
        lines.append("_No assembly differences found in matching symbols._")
        lines.append("")
        return "\n".join(lines)

    summary_rows: list[list[str]] = []
    diffs: list[str] = []
    for sym in selected:
        bl = b_funcs[sym]
        al = a_funcs[sym]
        d_str, p_str = fmt_int_delta(len(bl), len(al))
        summary_rows.append([f"`{sym}`", f"{len(bl):,}", f"{len(al):,}", d_str, p_str])
        ud = list(
            difflib.unified_diff(
                bl,
                al,
                fromfile=f"before:{sym}",
                tofile=f"after:{sym}",
                n=2,
                lineterm="",
            )
        )
        if ud:
            diffs.append(f"### `{sym}` ({len(bl)} -> {len(al)} insns, {d_str} / {p_str})")
            diffs.append("")
            diffs.append("```diff")
            if len(ud) > max_diff_lines:
                diffs.extend(ud[:max_diff_lines])
                diffs.append(f"... ({len(ud) - max_diff_lines} more diff lines truncated)")
            else:
                diffs.extend(ud)
            diffs.append("```")
            diffs.append("")

    lines.append("")
    lines.append(
        render_md_table(
            ["Symbol", "Insns B", "Insns A", "Delta", "Delta %"],
            summary_rows,
            {1, 2, 3, 4},
        )
    )
    lines.append("")
    lines.extend(diffs)
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run before (git stash) vs after (unstashed) Super-C self-compile bench and compare stats."
    )
    parser.add_argument("--repo", default=".", help="Path to git repo or worktree (default: .)")
    parser.add_argument("--filter", default="self_compile", help="super-c bench --filter value (default: self_compile)")
    parser.add_argument("--out-dir", default=None, help="Directory for bench outputs (default: <repo>/build/bench-ab)")
    parser.add_argument("--rounds", type=int, default=None, help="Override SC_BENCH_ROUNDS")
    parser.add_argument("--jobs", default=None, help="Override SC_BENCH_JOBS (e.g. max or 1)")
    parser.add_argument("--no-fresh", action="store_true", help="Set SC_BENCH_NO_FRESH=1 (skip separate-process peak RSS build)")
    parser.add_argument("--no-warmup", action="store_true", help="Set SC_BENCH_NO_WARMUP=1 (skip untimed warmup round)")
    parser.add_argument(
        "--fast",
        action="store_true",
        help="Quick iteration preset: --jobs=max --rounds=2 --no-fresh (~1.5 min instead of ~10 min)",
    )
    parser.add_argument("--include-untracked", action="store_true", help="Pass -u to git stash push")
    parser.add_argument("--no-clean-bench", action="store_true", help="Do not clean build/bench before each run")
    parser.add_argument(
        "--reuse-before",
        default=None,
        help="Reuse an existing BEFORE output (.json or .txt), skipping git stash and the BEFORE bench run",
    )
    parser.add_argument(
        "--compare-only",
        nargs=2,
        metavar=("BEFORE_FILE", "AFTER_FILE"),
        help="Skip running benchmarks; only generate the comparison table from two .json or .txt files",
    )
    parser.add_argument(
        "--diff-asm",
        action="store_true",
        help="Disassemble and diff matching hot functions between BEFORE and AFTER bench binaries (otool/objdump)",
    )
    parser.add_argument(
        "--diff-asm-symbols",
        default=None,
        help="Comma-separated symbol substrings to focus on with --diff-asm (default: top changed symbols)",
    )
    parser.add_argument(
        "--diff-asm-bin",
        default="build/bench-bin",
        help="Binary path relative to repo to snapshot for --diff-asm (default: build/bench-bin)",
    )
    parser.add_argument(
        "--diff-asm-only",
        nargs=2,
        metavar=("BEFORE_BIN", "AFTER_BIN"),
        help="Skip running benchmarks; disassemble and diff two binaries directly",
    )
    parser.add_argument("extra_bench_args", nargs="*", help="Extra arguments forwarded to `super-c bench`")
    args = parser.parse_args()

    sym_filters = (
        [s.strip() for s in args.diff_asm_symbols.split(",") if s.strip()]
        if args.diff_asm_symbols
        else None
    )

    if args.diff_asm_only:
        print(
            build_asm_diff_report(
                Path(args.diff_asm_only[0]).resolve(),
                Path(args.diff_asm_only[1]).resolve(),
                symbol_filters=sym_filters,
            )
        )
        return 0

    if args.compare_only:
        before = load_record(Path(args.compare_only[0]))
        after = load_record(Path(args.compare_only[1]))
        print(build_comparison_report(before, after))
        return 0

    repo = Path(args.repo).resolve()
    super_c = repo / "super-c"
    if not super_c.exists():
        print(f"error: {super_c} does not exist (build the compiler first)", file=sys.stderr)
        return 1

    if args.fast:
        if args.jobs is None:
            args.jobs = "max"
        if args.rounds is None:
            args.rounds = 2
        args.no_fresh = True

    out_dir = Path(args.out_dir).resolve() if args.out_dir else (repo / "build" / "bench-ab")
    out_dir.mkdir(parents=True, exist_ok=True)

    before_json = out_dir / "before.json"
    before_txt = out_dir / "before.txt"
    after_json = out_dir / "after.json"
    after_txt = out_dir / "after.txt"
    before_bin = out_dir / "before.bin"
    after_bin = out_dir / "after.bin"
    report_md = out_dir / "comparison.md"
    asm_src_bin = repo / args.diff_asm_bin

    head_sha = git_output(repo, "rev-parse", "--short", "HEAD")
    print(f"Repo:     {repo} (HEAD {head_sha})")
    print(f"Filter:   {args.filter}")
    print(f"Out dir:  {out_dir}", flush=True)

    if args.reuse_before:
        before_source = Path(args.reuse_before).resolve()
        print(f"\n==> Reusing BEFORE result from: {before_source}", flush=True)
    else:
        if not has_uncommitted_changes(repo, args.include_untracked):
            print(f"error: no uncommitted changes in {repo} to stash for before/after comparison", file=sys.stderr)
            return 1

        stash_cmd = ["git", "stash", "push", "-m", "bench_ab: temporary before/after stash"]
        if args.include_untracked:
            stash_cmd.append("-u")

        print("\n==> Stashing working tree changes for BEFORE run...", flush=True)
        res = run_cmd(stash_cmd, cwd=repo, capture=True)
        if res.returncode != 0:
            print(f"error: git stash push failed:\n{res.stderr}", file=sys.stderr)
            return 1
        stash_sha = git_output(repo, "rev-parse", "refs/stash")
        stash_active = True

        try:
            run_bench_once(
                repo=repo,
                label="BEFORE (stashed HEAD)",
                bench_filter=args.filter,
                json_path=before_json,
                log_path=before_txt,
                clean_bench=not args.no_clean_bench,
                rounds=args.rounds,
                jobs=args.jobs,
                no_fresh=args.no_fresh,
                no_warmup=args.no_warmup,
                extra_args=args.extra_bench_args,
            )
            if args.diff_asm and asm_src_bin.exists():
                shutil.copy2(asm_src_bin, before_bin)
        finally:
            if stash_active:
                print("\n==> Restoring stashed working tree changes for AFTER run...", flush=True)
                top_sha = git_output(repo, "rev-parse", "refs/stash")
                if top_sha != stash_sha:
                    raise RuntimeError(
                        f"refs/stash changed ({top_sha} != {stash_sha}); NOT popping automatically."
                    )
                pop = run_cmd(["git", "stash", "pop", "--index"], cwd=repo, capture=True)
                if pop.returncode != 0:
                    pop = run_cmd(["git", "stash", "pop"], cwd=repo, capture=True)
                if pop.returncode != 0:
                    raise RuntimeError(
                        f"git stash pop failed (stash {stash_sha} is still preserved):\n{pop.stderr}"
                    )
                stash_active = False

        before_source = before_json if before_json.exists() else before_txt

    run_bench_once(
        repo=repo,
        label="AFTER (unstashed changes)",
        bench_filter=args.filter,
        json_path=after_json,
        log_path=after_txt,
        clean_bench=not args.no_clean_bench,
        rounds=args.rounds,
        jobs=args.jobs,
        no_fresh=args.no_fresh,
        no_warmup=args.no_warmup,
        extra_args=args.extra_bench_args,
    )
    if args.diff_asm and asm_src_bin.exists():
        shutil.copy2(asm_src_bin, after_bin)

    after_source = after_json if after_json.exists() else after_txt
    before = load_record(before_source)
    after = load_record(after_source)
    report = build_comparison_report(before, after)
    if args.diff_asm and before_bin.exists() and after_bin.exists():
        report = report + "\n" + build_asm_diff_report(before_bin, after_bin, symbol_filters=sym_filters)
    report_md.write_text(report, encoding="utf-8")

    print("\n" + report)
    print(f"Saved: {before_source}, {after_source}, {report_md}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
