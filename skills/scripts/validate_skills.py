#!/usr/bin/env python3
"""Validate Super-C skill references, authoring rules, and changed-file impact."""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
SKILLS = ROOT / "skills"

SOURCE_PATH_RE = re.compile(r"(?<![A-Za-z0-9_./-])((?:src|std|ffi|tests)/[A-Za-z0-9_./*-]+)(?::\d+)?")
LINK_RE = re.compile(r"\[[^]]+\]\(([^)]+)\)")
FLAG_RE = re.compile(r"(?<![A-Za-z0-9_,])--[a-z][a-z0-9-]*")
ENV_RE = re.compile(r"\bSC_[A-Z0-9_]+\b")
ATTRIBUTE_RE = re.compile(r"(?<![A-Za-z0-9_])@[a-z][a-z0-9_.]*(?:\([^\n)]*\))?")
DATE_RE = re.compile(r"\b202[0-9]-[0-9]{2}\b")
DOUBLED_HEADING_RE = re.compile(r"^# (.+)\n\n## \1$", re.M)
FRONTMATTER_RE = re.compile(r"^---\n(.*?)\n---\n", re.S)
MAX_LINE_LEN = 2000
MAX_FRONTMATTER_BYTES = 260
MAX_SKILL_BYTES = 4000
MAX_REF_BYTES = 18000

# Flags of other tools the binary skill shows in their own command lines.
EXTERNAL_FLAGS = {"--rate", "--argv0", "--strip-all", "--in-process", "--show-sdk-path", "--icf"}

SKILL_BY_PREFIX = {
    "src/build_system/": "super-c-binary",
    "src/main.spc": "super-c-binary",
    "src/cli/": "super-c-binary",
    "src/lsp/": "super-c-binary",
    "src/api/": "super-c-binary",
    "src/driver/": "super-c-compiler-internals",
    "src/ast/": "super-c-compiler-internals",
    "src/hir/": "super-c-compiler-internals",
    "src/ir/": "super-c-compiler-internals",
    "src/lir/": "super-c-compiler-internals",
    "src/emit/": "super-c-compiler-internals",
    "src/borrowck/": "super-c-compiler-internals",
    "src/prove/": "super-c-compiler-internals",
    "src/typechecker/": "super-c-language",
    "src/target/": "super-c-targets",
    "src/link/": "super-c-targets",
    "src/codegen/": "super-c-targets",
    "std/parallel/": "super-c-concurrency",
    "std/platform/": "super-c-targets",
    "std/": "super-c-language",
    "ffi/": "super-c-ffi",
    "bench/": "super-c-compiler-optimization",
    "ci/": "super-c-self-hosting",
    "tests/": "super-c-testing",
    "skills/": "super-c-skill-maintenance",
}


def git(*args: str) -> str:
    result = subprocess.run(
        ["git", *args], cwd=ROOT, text=True, capture_output=True, check=False
    )
    if result.returncode != 0:
        raise RuntimeError(result.stderr.strip() or "git command failed")
    return result.stdout.strip()


def markdown_files() -> list[Path]:
    return sorted(SKILLS.rglob("*.md"))


def source_text() -> str:
    paths = [ROOT / "src", ROOT / "std", ROOT / "ffi", ROOT / "tests", ROOT / "bench", ROOT / "ci"]
    return "\n".join(
        path.read_text(encoding="utf-8")
        for root in paths
        if root.exists()
        for pattern in ("*.spc", "*.sh")
        for path in sorted(root.rglob(pattern))
    )


def check_links(errors: list[str]) -> None:
    for doc in markdown_files():
        text = doc.read_text(encoding="utf-8")
        for target in LINK_RE.findall(text):
            if target.startswith(("http://", "https://", "#")):
                continue
            target_path = target.split("#", 1)[0]
            resolved = (doc.parent / target_path).resolve()
            if not resolved.exists():
                errors.append(f"{doc.relative_to(ROOT)}: missing link target {target}")


def check_source_references(errors: list[str]) -> None:
    for doc in markdown_files():
        text = doc.read_text(encoding="utf-8")
        for match in SOURCE_PATH_RE.finditer(text):
            line_start = text.rfind("\n", 0, match.start()) + 1
            line_end = text.find("\n", match.end())
            line = text[line_start:line_end if line_end >= 0 else len(text)]
            context = text[max(0, match.start() - 48):match.start()].lower()
            if (line.lstrip().startswith("//") or "no `" in context or "no " in context
                    or "example" in line.lower() or "default" in line.lower()):
                continue
            if match.group(1).endswith("/X.spc"):
                continue
            if match.group(1).endswith((".c", ".h")) and (ROOT / match.group(1)).with_suffix(".spc").exists():
                continue
            path = ROOT / match.group(1)
            if "*" in match.group(1):
                if not any(ROOT.glob(match.group(1))):
                    errors.append(f"{doc.relative_to(ROOT)}: missing source path {match.group(1)}")
                continue
            if not path.exists():
                errors.append(f"{doc.relative_to(ROOT)}: missing source path {match.group(1)}")


def skill_text(name: str) -> str:
    skill = SKILLS / name
    docs = [skill / "SKILL.md", *sorted((skill / "references").glob("*.md"))]
    return "\n".join(doc.read_text(encoding="utf-8") for doc in docs)


def check_claims(errors: list[str]) -> None:
    binary = skill_text("super-c-binary")
    source = source_text()
    main_source = "\n".join(
        p.read_text(encoding="utf-8")
        for p in [ROOT / "src/main.spc", *sorted((ROOT / "src/cli").glob("*.spc"))]
    )

    for flag in sorted(set(FLAG_RE.findall(binary))):
        if flag not in main_source and flag not in EXTERNAL_FLAGS:
            errors.append(f"super-c-binary: documented flag is absent from src/main.spc or src/cli/: {flag}")

    documented_env = set(ENV_RE.findall(binary))
    source_env = set(ENV_RE.findall(source))
    for name in sorted(documented_env - source_env):
        errors.append(f"super-c-binary: documented environment variable is absent from source: {name}")

    language = skill_text("super-c-language")
    documented_attributes = {
        match.split("(", 1)[0]
        for match in ATTRIBUTE_RE.findall(language)
        if match.startswith("@")
    }
    source_attributes = {
        match.split("(", 1)[0]
        for match in ATTRIBUTE_RE.findall(source)
        if match.startswith("@")
    }
    for attribute in sorted(documented_attributes):
        if attribute in source_attributes or attribute[1:] in source:
            continue
        errors.append(f"super-c-language: documented attribute is absent from source: {attribute}")

    internals = skill_text("super-c-compiler-internals")
    required_symbols = ("run_package", "platform_filter", "lower_module", "cemit_package")
    for symbol in required_symbols:
        if symbol not in source or symbol not in internals:
            errors.append(f"super-c-compiler-internals: missing pipeline symbol in source or docs: {symbol}")


def check_authoring_rules(errors: list[str]) -> None:
    for doc in markdown_files():
        rel = doc.relative_to(ROOT)
        text = doc.read_text(encoding="utf-8")

        if DOUBLED_HEADING_RE.search(text):
            errors.append(f"{rel}: doubled title heading (# Title followed by ## Title)")

        for lineno, line in enumerate(text.splitlines(), 1):
            if len(line) > MAX_LINE_LEN:
                errors.append(
                    f"{rel}:{lineno}: line length {len(line)} exceeds {MAX_LINE_LEN} chars (split wall of text)"
                )
            if DATE_RE.search(line):
                errors.append(f"{rel}:{lineno}: hardcoded calendar date found (use git tag or remove)")
            if "see Header Types" in line and not any(
                part in ("super-c-ffi", "super-c-skill-maintenance") for part in doc.parts
            ) and doc.name != "README.md":
                errors.append(f"{rel}:{lineno}: stray 'see Header Types' boilerplate")

    for skill_dir in sorted(p for p in SKILLS.iterdir() if p.is_dir() and p.name.startswith("super-c-")):
        skill_md = skill_dir / "SKILL.md"
        refs_dir = skill_dir / "references"
        if not skill_md.exists():
            continue
        skill_body = skill_md.read_text(encoding="utf-8")
        skill_bytes = len(skill_body.encode("utf-8"))
        if skill_bytes > MAX_SKILL_BYTES:
            errors.append(
                f"{skill_md.relative_to(ROOT)}: size {skill_bytes} B exceeds {MAX_SKILL_BYTES} B budget (move detail to references/)"
            )
        fm_match = FRONTMATTER_RE.match(skill_body)
        if fm_match is not None:
            fm_bytes = len(fm_match.group(1).encode("utf-8"))
            if fm_bytes > MAX_FRONTMATTER_BYTES:
                errors.append(
                    f"{skill_md.relative_to(ROOT)}: frontmatter {fm_bytes} B exceeds {MAX_FRONTMATTER_BYTES} B budget"
                )
        if not refs_dir.exists():
            continue
        for ref in sorted(refs_dir.glob("*.md")):
            ref_bytes = ref.stat().st_size
            if ref_bytes > MAX_REF_BYTES:
                errors.append(
                    f"{ref.relative_to(ROOT)}: size {ref_bytes} B exceeds {MAX_REF_BYTES} B budget (trim or split by topic)"
                )
            needle = f"references/{ref.name}"
            if needle not in skill_body:
                errors.append(f"{skill_md.relative_to(ROOT)}: unindexed reference file {needle}")

    tracked = git("ls-files", "skills").splitlines()
    for path in tracked:
        if (ROOT / path).exists() and (
            path.endswith((".pyc", ".DS_Store")) or "__pycache__" in path.split("/")
        ):
            errors.append(f"skills: tracked build/OS artifact must be removed: {path}")


def check_tag(errors: list[str], expected_tag: str | None) -> None:
    policy = (SKILLS / "README.md").read_text(encoding="utf-8")
    match = re.search(r"Verified against git tag: `([^`]+)`", policy)
    if match is None:
        errors.append("skills/README.md: missing verified git tag")
        return
    declared = match.group(1)
    tag = expected_tag or declared
    tags = set(git("tag", "--list", tag).splitlines())
    if tag not in tags:
        errors.append(f"skills/README.md: git tag does not exist: {tag}")
    if expected_tag is not None and declared != expected_tag:
        errors.append(f"skills/README.md: declared tag is {declared}, expected {expected_tag}")


def changed_files() -> list[str]:
    output = git("diff", "--name-only", "HEAD")
    staged = git("diff", "--cached", "--name-only")
    untracked = git("ls-files", "--others", "--exclude-standard")
    return sorted(set(filter(None, output.splitlines() + staged.splitlines() + untracked.splitlines())))


def report() -> None:
    files = changed_files()
    affected: dict[str, list[str]] = {}
    for path in files:
        skill = next(
            (name for prefix, name in SKILL_BY_PREFIX.items() if path.startswith(prefix)),
            "super-c-skill-maintenance",
        )
        affected.setdefault(skill, []).append(path)
    if not affected:
        print("No changed files require a stale-skill review.")
        return
    print("Skills that need review after the current diff:\n")
    reasons = {
        "super-c-binary": "Review CLI flags, environment variables, manifest behavior, and LSP capabilities.",
        "super-c-compiler-internals": "Review pipeline order, IR records, freeze rules, and reusable analyses.",
        "super-c-compiler-optimization": "Review profiling protocol, measurement commands, and optimization patterns.",
        "super-c-concurrency": "Review scheduler, synchronization, Send/Sync, cancellation, and concurrency tests.",
        "super-c-ffi": "Review extern syntax, C symbols, headers, ownership, and link behavior.",
        "super-c-language": "Review syntax, type rules, ownership, standard-library contracts, and attributes.",
        "super-c-self-hosting": "Review fixpoint contract, bootstrap sequence, and platform quirks.",
        "super-c-skill-maintenance": "Review documentation links, source references, authoring rules, and verification tag.",
        "super-c-targets": "Review target table, platform layer, code generator, object writers, and linkers.",
        "super-c-testing": "Review test discovery, fixture lifecycle, isolation, leak checks, and test-design rules.",
    }
    for skill in sorted(affected):
        print(f"- {skill}")
        for path in affected[skill]:
            print(f"  - {path}")
        print(f"  {reasons.get(skill, 'Review claims covered by this skill.')}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", help="require this documentation verification tag")
    parser.add_argument("--report", action="store_true", help="report skills affected by the git diff")
    args = parser.parse_args()

    errors: list[str] = []
    check_links(errors)
    check_source_references(errors)
    check_claims(errors)
    check_authoring_rules(errors)
    check_tag(errors, args.tag)
    if args.report:
        report()
    if errors:
        print("Skill validation failed:", file=sys.stderr)
        for error in errors:
            print(f"- {error}", file=sys.stderr)
        return 1
    print("Skill validation passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
