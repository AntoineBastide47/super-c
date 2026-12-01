---
name: super-c-binary
description: "Documents the super-c compiler binary: subcommands, flags, build.toml manifest, environment variables, profiles, and generated output layout. Use when invoking the compiler, configuring a build, running tests or benchmarks, or setting up a project."
allowed-tools: Bash Read
---

# Super-C Binary

## Agent checklist

- Read `skills/README.md` for precedence and the verification tag.
- Check `src/main.spc` before trusting a CLI flag claim.
- Check `src/build_system/` before trusting manifest or profile behavior.
- Report undocumented flags or environment variables as stale documentation.

`super-c` is a single-binary self-hosting compiler for macOS arm64, Linux x86-64/arm64,
Windows x86-64, and wasm32. Linking builds compile natively via the LIR optimizer (`opt-level
> 0`) and link with the compiler's own linker (`src/link/`, no C compiler); `--emit-c` writes
readable C11 instead. Extern blocks read target C headers under the discovered sysroot or
`--sysroot=DIR`. For two-stage bootstrap and fixpoint verification, see `super-c-self-hosting`.

## Running an Old or Copied Compiler

A compiler copied out of its tree or older than the sources it builds needs:

```sh
cd <tree> && SC_STD_DIR=$PWD/std <compiler> build --bootstrap-tags -o <out>
```

- `SC_STD_DIR`: the binary searches `std/` only beside itself and in its two parent
  directories. Name the target tree's `std/` when running a copy elsewhere.
- `--bootstrap-tags`: lets an older compiler accept newer attributes, intrinsics, and
  `build.toml` keys.
- Run the copy by its own path, not `./super-c` (verify `./super-c` with `cmp` per `AGENTS.md`).

## Reference files

Read only the file the task needs:

- [commands.md](references/commands.md): compile, build system, external transpiler, test, bench, gates, fmt, lint, LSP, scaffolding, custom commands, bindgen, and vendor.
- [build-toml.md](references/build-toml.md): manifest keys, built-in profiles, optimization levels, build cache, wasm C library, CPU features, and common flags.
- [environment.md](references/environment.md): build/cache, validation, LSP, and runtime environment variables.
- [generated-output.md](references/generated-output.md): output directory layout, tree locking, and `--emit-c` C build flags.
