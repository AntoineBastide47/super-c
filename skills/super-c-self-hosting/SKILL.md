---
name: super-c-self-hosting
description: "Documents the Super-C self-hosting contract: the byte-identical two-generation fixpoint, the bootstrap workflow, @platform tags, platform quirks, self-host porting gotchas, and the natural-code principle. Use when modifying the compiler, porting a pass to Super-C, or debugging fixpoint failures."
allowed-tools: Bash Read
---

# Super-C Self-Hosting

## Agent checklist

- Treat any gen-1 versus gen-2 diff as a correctness failure.
- Follow the clean-room fixpoint reference: identical source and library paths, caches disabled.
- Fix compiler defects instead of adding source workarounds.
- Follow the new-syntax cadence when parser, attribute, or manifest syntax changes.

The Super-C compiler compiles itself. Self-hosting is a hard correctness contract.

## The Fixpoint Contract

Gen-1 (the compiler built by itself) compiles its own source to produce gen-2. The native
binaries produced at the same path with the same options must be **byte-identical**. The gate
also compares C emission and native objects across worker counts. Any difference is a
correctness failure.

The documentation baseline is recorded in `skills/README.md` as a git tag.

## The Bootstrap Workflow

```sh
super-c command bootstrap
```

This runs three steps:
1. Current compiler builds stage-1 with bootstrap tags (`--bootstrap-tags`)
2. Stage-1 builds stage-2
3. Stage-1 is removed

The verified binary is stage-2.

## The Natural-Code Principle

A workaround for natural Super-C code **is** a compiler bug:

1. Fix the compiler.
2. Write the natural code.

If the root-cause fix is unclear, unsafe, or too large, **stop and ask** before adding a
workaround.

## Recovery from a Broken Compiler

A compiler that over-rejects valid source cannot rebuild itself, and reverting the source does
not help. Download the release binary as `check.sh` does
(`gh release download --pattern super-c-macos-arm64.tar.gz`), build the source with it as
`check.sh` does (`build --bootstrap-tags -fno-prove`), then continue with the rebuilt compiler.
The same build with the current binary recovers from a pull whose std proofs the current binary
cannot prove.

## Single Compilation Path

Only the multi-file `build/` tree emitter exists (the single-TU emitter and REPL were deleted).

## Reference files

Read only the file the task needs:

- [fixpoint-verification.md](references/fixpoint-verification.md): clean-room diff protocol, path rules, cache invalidation, and common breakages.
- [bootstrap.md](references/bootstrap.md): bootstrap sequence, rollback boundary, `@platform` bootstrap tags, new-syntax cadence, runtime helpers, Windows mingw and wasm quirks.
- [porting-bugs.md](references/porting-bugs.md): self-hosting porting gotchas.
