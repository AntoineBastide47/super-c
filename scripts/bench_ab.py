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
import statistics
import subprocess
import sys
import time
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


# ---- Interleaved A/A + A/B statistical gate, quiet-machine probe, and 3-field digest checks ----


def parse_digest_line(stdout: str) -> tuple[int, int, int]:
    """Parse strict 3-field `<work_units> <error_count> <digest_u64>` from last non-empty stdout line.

    Fails closed (`ValueError`) on malformed lines, negative work units, non-zero `error_count`,
    or out-of-range u64 digests.
    """
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    if not lines:
        raise ValueError("empty benchmark stdout; expected `<work_units> <error_count> <digest_u64>`")
    parts = lines[-1].split()
    if len(parts) != 3:
        raise ValueError(f"malformed 3-field digest line (got {len(parts)} fields): {lines[-1]!r}")
    work_units = int(parts[0], 10)
    error_count = int(parts[1], 10)
    digest_u64 = int(parts[2], 16) if parts[2].lower().startswith("0x") else int(parts[2], 10)
    if work_units <= 0:
        raise ValueError(f"work_units must be positive, got {work_units}")
    if error_count != 0:
        raise ValueError(f"benchmark reported non-zero error_count={error_count}")
    if digest_u64 < 0 or digest_u64 > (1 << 64) - 1:
        raise ValueError(f"digest_u64 out of uint64 range: {digest_u64}")
    return work_units, error_count, digest_u64


def verify_digest(expected: tuple[int, int, int], actual: tuple[int, int, int]) -> None:
    """Fail-closed semantic invariance check between reference and candidate 3-field digests."""
    if actual[1] != 0:
        raise ValueError(f"candidate reported error_count={actual[1]}")
    if expected[0] != actual[0] or expected[2] != actual[2]:
        raise ValueError(
            f"digest invariance failed: expected work={expected[0]} digest=0x{expected[2]:016x}, "
            f"got work={actual[0]} digest=0x{actual[2]:016x}"
        )


def run_quiet_probe(iters: int = 80_000) -> int:
    """Deterministic CPU micro-calibration probe returning elapsed nanoseconds."""
    t0 = time.perf_counter_ns()
    x = 0x9E3779B97F4A7C15
    mask = 0xFFFFFFFFFFFFFFFF
    for _ in range(iters):
        x = (x + 0x9E3779B97F4A7C15) & mask
        x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & mask
    t1 = time.perf_counter_ns()
    if x == 0:
        # Prevent any hypothetical dead-loop elimination while staying deterministic.
        return max(1, t1 - t0)
    return max(1, t1 - t0)


def check_quiet_machine(baseline_ns: int, sample_ns: int, max_jitter_permille: float = 80.0) -> tuple[bool, float]:
    """Return `(is_quiet, drift_permille)` relative to calibrated baseline."""
    if baseline_ns <= 0:
        return True, 0.0
    drift_permille = ((sample_ns - baseline_ns) / float(baseline_ns)) * 1000.0
    return abs(drift_permille) <= max_jitter_permille, drift_permille


def _quantile(sorted_vals: list[float], q: float) -> float:
    if not sorted_vals:
        return 0.0
    if len(sorted_vals) == 1:
        return sorted_vals[0]
    pos = q * (len(sorted_vals) - 1)
    lo = int(pos)
    hi = min(lo + 1, len(sorted_vals) - 1)
    frac = pos - lo
    return sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac


def evaluate_ab_gate(
    aa_pairs: list[tuple[float, float]],
    ab_pairs: list[tuple[float, float]],
    *,
    min_pairs: int = 11,
    margin_mult: float = 2.0,
) -> dict[str, Any]:
    """Evaluate interleaved A/A control spread vs alternating A/B gain.

    Requires `len(aa_pairs) >= min_pairs`, `len(ab_pairs) >= min_pairs`, and
    `ab_gain_permille >= margin_mult * aa_spread_permille` (strictly positive gain above 2x A/A noise floor).
    """
    if len(aa_pairs) < min_pairs or len(ab_pairs) < min_pairs:
        return {
            "passed": False,
            "reason": f"insufficient samples: aa={len(aa_pairs)}, ab={len(ab_pairs)}, required>={min_pairs}",
            "n_aa": len(aa_pairs),
            "n_ab": len(ab_pairs),
            "aa_spread_permille": 0.0,
            "ab_gain_permille": 0.0,
            "required_gain_permille": 0.0,
        }
    aa_diffs = sorted(((a1 - a2) / max(1e-12, 0.5 * (a1 + a2))) * 1000.0 for a1, a2 in aa_pairs)
    aa_abs = sorted(abs(d) for d in aa_diffs)
    aa_iqr = _quantile(aa_diffs, 0.75) - _quantile(aa_diffs, 0.25)
    aa_med_abs = abs(statistics.median(aa_diffs))
    aa_p75_abs = _quantile(aa_abs, 0.75)
    aa_spread_permille = max(aa_iqr, aa_med_abs, aa_p75_abs)

    ab_gains = sorted(((a - b) / max(1e-12, a)) * 1000.0 for a, b in ab_pairs)
    ab_gain_permille = statistics.median(ab_gains)
    ab_iqr_permille = _quantile(ab_gains, 0.75) - _quantile(ab_gains, 0.25)
    required_gain = margin_mult * aa_spread_permille
    passed = ab_gain_permille > 0.0 and ab_gain_permille >= required_gain
    return {
        "passed": passed,
        "reason": "ok" if passed else f"ab_gain ({ab_gain_permille:.2f}‰) < {margin_mult:.1f}x aa_spread ({required_gain:.2f}‰)",
        "n_aa": len(aa_pairs),
        "n_ab": len(ab_pairs),
        "aa_spread_permille": round(aa_spread_permille, 3),
        "ab_gain_permille": round(ab_gain_permille, 3),
        "ab_iqr_permille": round(ab_iqr_permille, 3),
        "required_gain_permille": round(required_gain, 3),
        "median_a_ns": round(statistics.median(a for a, _ in ab_pairs), 1),
        "median_b_ns": round(statistics.median(b for _, b in ab_pairs), 1),
    }


def _time_shell_cmd(cmd: str) -> tuple[int, str]:
    t0 = time.perf_counter_ns()
    res = subprocess.run(cmd, shell=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    t1 = time.perf_counter_ns()
    if res.returncode != 0:
        raise RuntimeError(f"command failed ({res.returncode}): {cmd}\n{res.stderr}")
    return max(1, t1 - t0), res.stdout


def run_exec_ab(
    *,
    cmd_a: str,
    cmd_b: str,
    n_pairs: int = 11,
    use_quiet_probe: bool = True,
    check_digest: bool = False,
    max_retries_per_pair: int = 3,
) -> dict[str, Any]:
    """Run N>=11 interleaved A/A control pairs and alternating A/B pairs with optional quiet-probe & digest check."""
    if n_pairs < 11:
        raise ValueError(f"--aa-runs must be >= 11, got {n_pairs}")
    baseline_probe = 0
    if use_quiet_probe:
        probes = sorted(run_quiet_probe() for _ in range(5))
        baseline_probe = probes[len(probes) // 2]

    # Untimed warmup + reference digest capture.
    _, out_a0 = _time_shell_cmd(cmd_a)
    _, out_b0 = _time_shell_cmd(cmd_b)
    ref_digest: tuple[int, int, int] | None = None
    if check_digest:
        ref_digest = parse_digest_line(out_a0)
        verify_digest(ref_digest, parse_digest_line(out_b0))

    aa_pairs: list[tuple[float, float]] = []
    ab_pairs: list[tuple[float, float]] = []
    discarded_noisy = 0

    for i in range(n_pairs):
        for attempt in range(max_retries_per_pair + 1):
            p_pre = run_quiet_probe() if use_quiet_probe else baseline_probe
            ta1, oa1 = _time_shell_cmd(cmd_a)
            ta2, oa2 = _time_shell_cmd(cmd_a)
            p_post = run_quiet_probe() if use_quiet_probe else baseline_probe
            if check_digest and ref_digest is not None:
                verify_digest(ref_digest, parse_digest_line(oa1))
                verify_digest(ref_digest, parse_digest_line(oa2))
            q1, _ = check_quiet_machine(baseline_probe, p_pre)
            q2, _ = check_quiet_machine(baseline_probe, p_post)
            if not use_quiet_probe or (q1 and q2) or attempt == max_retries_per_pair:
                aa_pairs.append((float(ta1), float(ta2)))
                break
            discarded_noisy += 1

        for attempt in range(max_retries_per_pair + 1):
            p_pre = run_quiet_probe() if use_quiet_probe else baseline_probe
            if i % 2 == 0:
                ta, oa = _time_shell_cmd(cmd_a)
                tb, ob = _time_shell_cmd(cmd_b)
            else:
                tb, ob = _time_shell_cmd(cmd_b)
                ta, oa = _time_shell_cmd(cmd_a)
            p_post = run_quiet_probe() if use_quiet_probe else baseline_probe
            if check_digest and ref_digest is not None:
                verify_digest(ref_digest, parse_digest_line(oa))
                verify_digest(ref_digest, parse_digest_line(ob))
            q1, _ = check_quiet_machine(baseline_probe, p_pre)
            q2, _ = check_quiet_machine(baseline_probe, p_post)
            if not use_quiet_probe or (q1 and q2) or attempt == max_retries_per_pair:
                ab_pairs.append((float(ta), float(tb)))
                break
            discarded_noisy += 1

    gate = evaluate_ab_gate(aa_pairs, ab_pairs, min_pairs=n_pairs)
    gate["discarded_noisy_rounds"] = discarded_noisy
    if ref_digest is not None:
        gate["work_units"] = ref_digest[0]
        gate["digest_u64"] = f"0x{ref_digest[2]:016x}"
    return gate


def run_self_test() -> None:
    """Self-test all benchmark rigor primitives: 3-field digest, quiet-machine probe, and A/A+A/B gate."""
    # 1. Strict 3-field digest parsing & fail-closed checks.
    assert parse_digest_line("1048576 0 0x123456789abcdef0\n") == (1048576, 0, 0x123456789ABCDEF0)
    assert parse_digest_line("header\n512 0 42\n") == (512, 0, 42)
    for bad in ("", "100 0", "100 1 0xdeadbeef", "0 0 0x1", "100 0 0x10000000000000000"):
        try:
            parse_digest_line(bad)
            raise AssertionError(f"expected ValueError for {bad!r}")
        except ValueError:
            pass
    verify_digest((1000, 0, 0xCAFE), (1000, 0, 0xCAFE))
    for mismatch in ((999, 0, 0xCAFE), (1000, 0, 0xCAFF), (1000, 1, 0xCAFE)):
        try:
            verify_digest((1000, 0, 0xCAFE), mismatch)
            raise AssertionError(f"expected ValueError for mismatch {mismatch!r}")
        except ValueError:
            pass

    # 2. Quiet-machine probe accept/reject.
    q_ok, _ = check_quiet_machine(1_000_000, 1_030_000, max_jitter_permille=80.0)
    q_bad, _ = check_quiet_machine(1_000_000, 1_250_000, max_jitter_permille=80.0)
    assert q_ok and not q_bad, "quiet-machine threshold check failed"
    assert run_quiet_probe(1000) > 0, "quiet probe returned non-positive time"

    # 3. A/A + A/B gate: clean signal passes, noisy/weak signal fails, under-sampled fails.
    aa_clean = [(1000.0, 1003.0), (1002.0, 999.0)] * 6  # 12 pairs, ~3‰ spread
    ab_strong = [(1000.0, 950.0)] * 12  # +50‰ gain >> 2 * 3‰
    g_pass = evaluate_ab_gate(aa_clean, ab_strong, min_pairs=11)
    assert g_pass["passed"], f"expected clean signal to pass: {g_pass}"

    aa_noisy = [(1000.0, 1020.0), (1020.0, 1000.0)] * 6  # ~20‰ spread
    ab_weak = [(1000.0, 985.0)] * 12  # +15‰ gain < 2 * 20‰
    g_weak = evaluate_ab_gate(aa_noisy, ab_weak, min_pairs=11)
    assert not g_weak["passed"], f"expected weak signal below 2x A/A noise to fail: {g_weak}"

    g_short = evaluate_ab_gate(aa_clean[:5], ab_strong[:5], min_pairs=11)
    assert not g_short["passed"], f"expected N<11 to fail: {g_short}"

    print("bench_ab self-test: PASS (digest, quiet-probe, A/A+A/B gate)")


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
    parser.add_argument(
        "--exec-ab",
        nargs=2,
        metavar=("CMD_A", "CMD_B"),
        help="Run N>=11 interleaved A/A control + alternating A/B timing gate on two commands",
    )
    parser.add_argument(
        "--aa-runs",
        type=int,
        default=11,
        help="Number of interleaved A/A and A/B pairs for --exec-ab (minimum 11, default: 11)",
    )
    parser.add_argument(
        "--quiet-probe",
        action="store_true",
        help="Run a micro-calibration probe around each pair to discard disturbed noisy-neighbor rounds",
    )
    parser.add_argument(
        "--check-digest",
        action="store_true",
        help="Require strict 3-field `<work_units> <error_count> <digest_u64>` stdout invariance (fail-closed)",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in unit tests for A/A+A/B gating, quiet-machine probe, and 3-field digest checks",
    )
    parser.add_argument("extra_bench_args", nargs="*", help="Extra arguments forwarded to `super-c bench`")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return 0

    if args.exec_ab:
        report_obj = run_exec_ab(
            cmd_a=args.exec_ab[0],
            cmd_b=args.exec_ab[1],
            n_pairs=args.aa_runs,
            use_quiet_probe=args.quiet_probe,
            check_digest=args.check_digest,
        )
        print(json.dumps(report_obj, indent=2))
        return 0 if report_obj["passed"] else 2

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
