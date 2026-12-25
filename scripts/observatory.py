#!/usr/bin/env python3
"""Super-C Verification & TCB Observatory (`scripts/observatory.py`).

Collects machine-checked denominators across independent verification stages:
  1. TCB audit breakdown from `./super-c audit --json --std` (by package and kind, with LOC denominators).
  2. Prover & specification inventory across `src/`, `src/prove/`, and `std/`.
  3. LIR Translation Validation (`lir_tv_test` + live `SC_LIR_TV=1` probe).
  4. Target ISA capability matrix parsed directly from `src/target/table.spc`.

Policy: independent stage denominators are NEVER summed or combined into a single headline percentage.
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]

LEMMA_RE = re.compile(r"^\s*(?:pub(?:\(package\))?\s+)?lemma\s+[A-Za-z_][A-Za-z0-9_]*")
SPEC_FN_RE = re.compile(r"^\s*(?:pub(?:\(package\))?\s+)?spec\s+fn\s+[A-Za-z_][A-Za-z0-9_]*")
REQUIRES_RE = re.compile(r"^\s*requires\b")
ENSURES_RE = re.compile(r"^\s*ensures\b")
ASSERT_BY_RE = re.compile(r"\bassert\b.*\bby\s*\{")

ISA_FIELDS_OF_INTEREST = (
    "name",
    "ptr_bytes",
    "vector_bytes",
    "vector_ops",
    "vector_sumw",
    "vector_mulw",
    "vector_dot",
    "vector_mulh",
    "vector_bits",
    "vector_homes",
    "mul_high",
    "bitrev",
    "popcount",
    "mask_bits",
    "lane_insert",
    "access_pairs",
)


def count_spc_stats(base_dir: Path) -> dict[str, Any]:
    """Scan `.spc` files under `base_dir` for LOC and syntactic proof/spec counts."""
    files = 0
    lines_total = 0
    lemmas = 0
    spec_fns = 0
    requires = 0
    ensures = 0
    assert_by = 0
    if not base_dir.exists():
        return {
            "files": 0,
            "loc": 0,
            "lemmas": 0,
            "spec_fns": 0,
            "requires_clauses": 0,
            "ensures_clauses": 0,
            "assert_by_blocks": 0,
        }
    for path in sorted(base_dir.rglob("*.spc")):
        files += 1
        text = path.read_text(encoding="utf-8", errors="replace")
        for ln in text.splitlines():
            lines_total += 1
            if LEMMA_RE.match(ln):
                lemmas += 1
            elif SPEC_FN_RE.match(ln):
                spec_fns += 1
            if REQUIRES_RE.match(ln):
                requires += 1
            if ENSURES_RE.match(ln):
                ensures += 1
            if ASSERT_BY_RE.search(ln):
                assert_by += 1
    return {
        "files": files,
        "loc": lines_total,
        "lemmas": lemmas,
        "spec_fns": spec_fns,
        "requires_clauses": requires,
        "ensures_clauses": ensures,
        "assert_by_blocks": assert_by,
    }


def collect_prover_breakdown(repo: Path) -> dict[str, Any]:
    prove_dir = repo / "src" / "prove"
    per_file: dict[str, int] = {}
    if prove_dir.exists():
        for p in sorted(prove_dir.glob("*.spc")):
            per_file[p.name] = len(p.read_text(encoding="utf-8", errors="replace").splitlines())
    return {
        "kernel_loc": per_file.get("kernel.spc", 0),
        "total_prove_loc": sum(per_file.values()),
        "files": per_file,
    }


def summarize_audit_json(raw: dict[str, Any], src_loc: int, std_loc: int) -> dict[str, Any]:
    """Aggregate `./super-c audit --json --std` entries by package, kind, and top files."""
    if raw.get("schema_version") != 1 or "summary" not in raw or "entries" not in raw:
        raise ValueError("unexpected `./super-c audit --json --std` schema")
    by_pkg: dict[str, int] = dict(raw["summary"])
    by_kind: dict[str, int] = collections.Counter()
    by_pkg_kind: dict[str, dict[str, int]] = collections.defaultdict(collections.Counter)
    by_file: dict[str, int] = collections.Counter()
    for ent in raw["entries"]:
        pkg = str(ent.get("package", "unknown"))
        kind = str(ent.get("kind", "unknown"))
        fname = str(ent.get("file", "unknown"))
        by_kind[kind] += 1
        by_pkg_kind[pkg][kind] += 1
        by_file[fname] += 1
    top_files = [{"file": f, "entries": c} for f, c in by_file.most_common(10)]
    return {
        "schema_version": raw["schema_version"],
        "total_entries": len(raw["entries"]),
        "by_package": by_pkg,
        "by_kind": dict(sorted(by_kind.items(), key=lambda kv: (-kv[1], kv[0]))),
        "by_package_and_kind": {
            pkg: dict(sorted(cnts.items(), key=lambda kv: (-kv[1], kv[0])))
            for pkg, cnts in sorted(by_pkg_kind.items())
        },
        "denominators": {
            "src_loc": src_loc,
            "std_loc": std_loc,
            "project_entries_per_kloc": round((by_pkg.get("project", 0) * 1000.0) / max(1, src_loc), 2),
            "std_entries_per_kloc": round((by_pkg.get("std", 0) * 1000.0) / max(1, std_loc), 2),
        },
        "top_files": top_files,
    }


def collect_audit(repo: Path, super_c: Path, src_loc: int, std_loc: int) -> dict[str, Any]:
    env = os.environ.copy()
    env["SC_STD_DIR"] = str((repo / "std").resolve())
    res = subprocess.run(
        [str(super_c), "audit", "--json", "--std"],
        cwd=str(repo),
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"`super-c audit --json --std` failed ({res.returncode}):\n{res.stderr}")
    raw = json.loads(res.stdout)
    return summarize_audit_json(raw, src_loc, std_loc)


def parse_isa_table(table_text: str) -> list[dict[str, Any]]:
    """Parse `pub(package) const ISAS: [Isa; N] = [ ... ];` from `src/target/table.spc`."""
    m = re.search(r"const\s+ISAS\s*:\s*\[Isa;\s*\d+\]\s*=\s*\[(.*?)\n\];", table_text, re.S)
    if not m:
        raise ValueError("could not locate `const ISAS` in src/target/table.spc")
    body = m.group(1)
    blocks = re.findall(r"Isa\s*\{(.*?)\n\s*\},", body, re.S)
    rows: list[dict[str, Any]] = []
    for blk in blocks:
        row: dict[str, Any] = {}
        ct_m = re.search(r'const_time\s*:\s*"([^"]*)"', blk)
        ct_words = ct_m.group(1).split() if ct_m and ct_m.group(1).strip() else []
        for field in ISA_FIELDS_OF_INTEREST:
            fm = re.search(rf"\b{field}\s*:\s*([^,\n]+)", blk)
            if not fm:
                row[field] = None
                continue
            val = fm.group(1).strip()
            if val.startswith('"') and val.endswith('"'):
                row[field] = val[1:-1]
            elif val in ("true", "false"):
                row[field] = val == "true"
            elif val.startswith("0x") or val.startswith("0X"):
                row[field] = val.lower()
            else:
                try:
                    row[field] = int(val, 10)
                except ValueError:
                    row[field] = val
        row["const_time_mnemonics"] = len(ct_words)
        rows.append(row)
    return rows


def collect_tv_status(repo: Path, super_c: Path) -> dict[str, Any]:
    """Run `lir_tv_test` and a live `SC_LIR_TV=1` sample compile to verify translation validation health."""
    env = os.environ.copy()
    env["SC_STD_DIR"] = str((repo / "std").resolve())
    res = subprocess.run(
        [str(super_c), "test", "--filter=lir_tv_test", "--quiet"],
        cwd=str(repo),
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    out = res.stdout + "\n" + res.stderr
    m = re.search(r"(\d+)\s+passed,\s+(\d+)\s+failed", out)
    passed = int(m.group(1)) if m else 0
    failed = int(m.group(2)) if m else (0 if res.returncode == 0 else 1)

    sample_ok = None
    sample_file = repo / "bench" / "native_suite" / "divisor_sum.spc"
    if sample_file.exists():
        tv_env = env.copy()
        tv_env["SC_LIR_TV"] = "1"
        out_bin = repo / "build" / "observatory_tv_sample"
        out_bin.parent.mkdir(parents=True, exist_ok=True)
        sr = subprocess.run(
            [str(super_c), "release", str(sample_file), "-o", str(out_bin)],
            cwd=str(repo),
            env=tv_env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        sample_ok = sr.returncode == 0
        if out_bin.exists():
            out_bin.unlink()

    return {
        "lir_tv_test_ok": res.returncode == 0 and failed == 0 and passed > 0,
        "lir_tv_tests_passed": passed,
        "lir_tv_tests_failed": failed,
        "live_sc_lir_tv_sample_ok": sample_ok,
    }


def render_markdown(data: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("# Super-C Verification & TCB Observatory")
    lines.append("")
    lines.append(
        "> Independent stage denominators are reported separately and never summed into a composite percentage."
    )
    lines.append("")

    # 1. TCB Audit
    aud = data["tcb_audit"]
    lines.append("## 1. TCB Audit (`./super-c audit --json --std`)")
    lines.append("")
    lines.append("| Package | Entries | Denominator |")
    lines.append("| :--- | ---: | :--- |")
    den = aud["denominators"]
    lines.append(
        f"| `project` (`src/`) | {aud['by_package'].get('project', 0)} | {den['src_loc']} LOC ({den['project_entries_per_kloc']}/kLOC) |"
    )
    lines.append(
        f"| `std` (`std/`) | {aud['by_package'].get('std', 0)} | {den['std_loc']} LOC ({den['std_entries_per_kloc']}/kLOC) |"
    )
    lines.append(f"| `ffi` | {aud['by_package'].get('ffi', 0)} | C FFI boundary |")
    lines.append(f"| `vendor` | {aud['by_package'].get('vendor', 0)} | third-party |")
    lines.append(f"| **Total** | **{aud['total_entries']}** | schema v{aud['schema_version']} |")
    lines.append("")
    lines.append("### Audit Breakdown by Kind")
    lines.append("")
    lines.append("| Kind | Total | `project` | `std` | `ffi` |")
    lines.append("| :--- | ---: | ---: | ---: | ---: |")
    pk = aud["by_package_and_kind"]
    for kind, cnt in aud["by_kind"].items():
        lines.append(
            f"| `{kind}` | {cnt} | {pk.get('project', {}).get(kind, 0)} | "
            f"{pk.get('std', {}).get(kind, 0)} | {pk.get('ffi', {}).get(kind, 0)} |"
        )
    lines.append("")

    # 2. Proofs & Prover Kernel
    pr = data["proofs"]
    lines.append("## 2. Proof & Specification Denominators (Separate Stages)")
    lines.append("")
    lines.append("| Tree | Files | LOC | `lemma` | `spec fn` | `requires` | `ensures` | `assert .. by` |")
    lines.append("| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for label, key in (("Compiler (`src/`)", "src"), ("Standard Library (`std/`)", "std")):
        s = pr[key]
        lines.append(
            f"| {label} | {s['files']} | {s['loc']} | {s['lemmas']} | {s['spec_fns']} | "
            f"{s['requires_clauses']} | {s['ensures_clauses']} | {s['assert_by_blocks']} |"
        )
    lines.append("")
    pk_info = pr["prover_kernel"]
    lines.append(
        f"- Prover kernel (`src/prove/kernel.spc`): **{pk_info['kernel_loc']} LOC** "
        f"(total `src/prove/`: **{pk_info['total_prove_loc']} LOC** across {len(pk_info['files'])} files)."
    )
    lines.append("")

    # 3. LIR TV
    tv = data["lir_tv"]
    lines.append("## 3. LIR Translation Validation (`SC_LIR_TV=1`)")
    lines.append("")
    if tv.get("skipped"):
        lines.append("- Skipped (`--skip-tv`).")
    else:
        lines.append(
            f"- `lir_tv_test`: **{tv['lir_tv_tests_passed']} passed, {tv['lir_tv_tests_failed']} failed** "
            f"(includes FastCheck, bit-blast SAT, F2-linear/bilinear, and lane-uniform wide-SIMD)."
        )
        lines.append(f"- Live `SC_LIR_TV=1` sample compile: **{tv['live_sc_lir_tv_sample_ok']}**.")
    lines.append("")

    # 4. Target Capability Matrix
    lines.append("## 4. Target ISA Capability Matrix (`src/target/table.spc`)")
    lines.append("")
    lines.append(
        "| ISA | Ptr | VecB | `vops` | `sumw` | `mulw` | `vdot` | `mulh` | `vhomes` | `mul_hi` | `bitrev` | `popcnt` | `msk` | `ins` | `pairs` | DIT ops |"
    )
    lines.append(
        "| :--- | ---: | ---: | ---: | :--- | :--- | :--- | ---: | ---: | :---: | :---: | :---: | :---: | :---: | :---: | ---: |"
    )
    yn = lambda b: "Y" if b else "N"
    for r in data["targets"]:
        lines.append(
            f"| `{r['name']}` | {r['ptr_bytes']} | {r['vector_bytes']} | {r['vector_ops']} | "
            f"`{r['vector_sumw']}` | `{r['vector_mulw']}` | `{r['vector_dot']}` | {r['vector_mulh']} | "
            f"{r['vector_homes']} | {yn(r['mul_high'])} | {yn(r['bitrev'])} | {yn(r['popcount'])} | "
            f"{yn(r['mask_bits'])} | {yn(r['lane_insert'])} | {yn(r['access_pairs'])} | {r['const_time_mnemonics']} |"
        )
    lines.append("")
    return "\n".join(lines)


def run_self_test() -> None:
    # 1. Synthetic audit summary check.
    fake_audit = {
        "schema_version": 1,
        "include_std": True,
        "summary": {"project": 2, "vendor": 0, "std": 1, "ffi": 1},
        "entries": [
            {"file": "src/a.spc", "line": 1, "col": 1, "kind": "unsafe-expr", "package": "project", "detail": "x"},
            {"file": "src/a.spc", "line": 2, "col": 1, "kind": "unsafe-fn", "package": "project", "detail": "y"},
            {"file": "std/b.spc", "line": 3, "col": 1, "kind": "unsafe-block", "package": "std", "detail": "z"},
            {"file": "std/c.spc", "line": 4, "col": 1, "kind": "extern-fn", "package": "ffi", "detail": "w"},
        ],
    }
    agg = summarize_audit_json(fake_audit, src_loc=1000, std_loc=500)
    assert agg["total_entries"] == 4
    assert agg["denominators"]["project_entries_per_kloc"] == 2.0
    assert agg["denominators"]["std_entries_per_kloc"] == 2.0
    assert agg["by_kind"]["unsafe-expr"] == 1

    # 2. Live `src/target/table.spc` ISA matrix parsing check.
    table_path = ROOT / "src" / "target" / "table.spc"
    isas = parse_isa_table(table_path.read_text(encoding="utf-8"))
    names = [r["name"] for r in isas]
    assert names == ["x86_64", "aarch64", "wasm32"], f"unexpected ISAS: {names}"
    assert isas[0]["vector_sumw"] == "0x8"
    assert isas[1]["vector_sumw"] == "0x8ce"
    assert isas[1]["const_time_mnemonics"] > 50

    # 3. Markdown rendering sanity check (separate denominators, no composite proof %).
    sample = {
        "tcb_audit": agg,
        "proofs": {
            "src": count_spc_stats(ROOT / "src" / "prove"),
            "std": {"files": 1, "loc": 100, "lemmas": 2, "spec_fns": 1, "requires_clauses": 3, "ensures_clauses": 4, "assert_by_blocks": 1},
            "prover_kernel": collect_prover_breakdown(ROOT),
        },
        "lir_tv": {"skipped": True},
        "targets": isas,
    }
    md = render_markdown(sample)
    assert "never summed into a composite percentage" in md
    assert "`x86_64`" in md and "`aarch64`" in md and "`wasm32`" in md
    print("observatory self-test: PASS (audit, target matrix, prover stats, markdown)")


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate Super-C Verification & TCB Observatory report.")
    ap.add_argument("--repo", default=str(ROOT), help="Path to Super-C repo or worktree")
    ap.add_argument("--super-c", default=None, help="Path to super-c binary (default: <repo>/super-c)")
    ap.add_argument("--format", choices=("md", "json"), default="md", help="Output format (default: md)")
    ap.add_argument("--out", default=None, help="Optional output file path")
    ap.add_argument("--skip-tv", action="store_true", help="Skip running lir_tv_test / SC_LIR_TV=1 probe")
    ap.add_argument("--check", action="store_true", help="Exit non-zero if TV or target matrix invariants fail")
    ap.add_argument("--self-test", action="store_true", help="Run built-in unit tests and exit")
    args = ap.parse_args()

    if args.self_test:
        run_self_test()
        return 0

    repo = Path(args.repo).resolve()
    super_c = Path(args.super_c).resolve() if args.super_c else (repo / "super-c")
    src_stats = count_spc_stats(repo / "src")
    std_stats = count_spc_stats(repo / "std")
    audit = collect_audit(repo, super_c, src_stats["loc"], std_stats["loc"])
    prover = collect_prover_breakdown(repo)
    targets = parse_isa_table((repo / "src" / "target" / "table.spc").read_text(encoding="utf-8"))
    tv = {"skipped": True} if args.skip_tv else collect_tv_status(repo, super_c)

    data: dict[str, Any] = {
        "schema_version": 1,
        "tcb_audit": audit,
        "proofs": {
            "src": src_stats,
            "std": std_stats,
            "prover_kernel": prover,
        },
        "lir_tv": tv,
        "targets": targets,
    }

    text = json.dumps(data, indent=2) if args.format == "json" else render_markdown(data)
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)

    if args.check:
        if len(targets) < 3:
            return 1
        if not args.skip_tv and (not tv.get("lir_tv_test_ok") or tv.get("live_sc_lir_tv_sample_ok") is False):
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
