---
name: super-c-binary
description: "Super-C CLI binary: subcommands, flags, build.toml manifest, profiles, environment variables, LSP, and output layout."
allowed-tools: Bash Read
---

# Super-C Binary

Single-binary self-hosting compiler (macOS arm64, Linux x86-64/arm64, Windows x86-64, wasm32).
Compiles natively via `lir::opt` and links with `src/link/` (no C compiler); `--emit-c` emits
C11 instead. For bootstrap/fixpoint, see `super-c-self-hosting`.

## Agent checklist

- Check `src/main.spc` before trusting a CLI flag claim and `src/build_system/` for manifest/profile behavior.
- When running a copied or older compiler, pass `SC_STD_DIR=$PWD/std` and `--bootstrap-tags` ([commands.md](references/commands.md)).
- Verify `./super-c` with `cmp` (`AGENTS.md`) before making test or fixpoint claims.

## Reference files

Read only the file the task needs:

- [commands.md](references/commands.md): compile, build/run/clean, running copied/older binaries, `--transpiler`, test, bench, gates, fmt, lint, LSP, tool-server, lir, audit, api, hotspot, doc, inspect, init, custom commands, bindgen, vendor, update.
- [build-toml.md](references/build-toml.md): manifest keys, built-in profiles, opt levels, build cache, wasm libc, CPU features, common flags.
- [environment.md](references/environment.md): build/cache, validation, LSP, and runtime env vars.
- [generated-output.md](references/generated-output.md): output tree layout, tree locking, `--emit-c` C build flags.
