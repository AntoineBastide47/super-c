---
name: super-c-self-hosting
description: "Super-C self-hosting contract: two-generation byte-identical fixpoint, bootstrap, @platform tags, recovery, and porting gotchas."
allowed-tools: Bash Read
---

# Super-C Self-Hosting

The Super-C compiler compiles itself. Self-hosting is a hard correctness contract (only the
multi-file `build/` tree emitter exists).

## Agent checklist

- Treat any gen-1 vs gen-2 native diff (or `--jobs=1` vs `--jobs=N` diff) as a correctness failure.
- Use clean-room fixpoint verification: identical paths/options, caches off ([fixpoint-verification.md](references/fixpoint-verification.md)).
- Fix compiler bugs instead of adding source workarounds (Natural-Code Principle; stop and ask if the root fix is unclear/unsafe/too large).
- Follow two-generation bootstrap (`super-c command bootstrap`) when parser, attribute, or manifest syntax changes.

## Reference files

Read only the file the task needs:

- [fixpoint-verification.md](references/fixpoint-verification.md): clean-room diff protocol, path rules, cache invalidation, common breakages.
- [bootstrap.md](references/bootstrap.md): bootstrap sequence, rollback/recovery from a broken compiler, `@platform` tags, new-syntax cadence, runtime helpers, mingw/wasm quirks.
- [porting-bugs.md](references/porting-bugs.md): self-hosting porting gotchas.
