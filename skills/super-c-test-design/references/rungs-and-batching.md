# Costly Rungs and Batching

Rules for rungs 2, 4, 5, and 6 of the oracle ladder:

- **Rung 2 limits:** sees the first diagnostic of resolve, typecheck, and borrowck. It does not
  see programs importing `std::parallel` or an ffi module such as `stdlib` (not in the in-process
  prelude), later errors of the same program, or post-borrowck build errors (instance lowering,
  const flush). Check those with `h::expect_build_err` or `cli::Batch`.
- **Rung 4 (`ExitBatch`):** group a file's exit-code cases into provider functions
  `fn name(b: &mut h::ExitBatch)` and run them from `exit_cases_NN` tests of ~20 cases. One build
  serves all cases; `add_trap` adds a case that must fail with a message. Keep alone only cases
  whose `main` is neither `fn main()` nor `fn main(NAME: Vector<str>)`, cases needing a build
  flag, or cases about bare C names in a root module. A CLI scenario checking only one file's
  exit code belongs in a rung 4 provider, not its own project. Every run already sets
  `SC_LEAK_CHECK=fatal` (`cli::run_with`). A std panic raised before build-dependent code is a
  rung 2 `should_panic` test, not a build.
- **`h::expect_runs`:** `h::expect_run` builds twice on aarch64 and wasm (vector + scalar
  entries). Put a file's run cases into one program selecting its case by argument and run with
  one `h::expect_runs`.
- **Rung 5 (CLI scenarios):** one project per test, reused across steps. Build runnable programs
  natively (`p.native_build(flags, "main.spc")`: outputs under `native/`, leaving an earlier
  `p.compile` C tree for `gen_has`) so it runs on every lane. Use `p.cc_build` (`--emit-c` +
  `SC_TEST_CC`) only when emitted C is the behavior under test. To link C code, use
  `p.c_lib(name, "x.c")` + `@link("-L. -l<name>")` (`native_build`), or
  `p.cc_build_with(flags, "x.c")` (for C emission tests); a header with `static inline` needs
  neither.
- **Rung 6 (differential/generators):** put many cases in one program selecting by argument
  (`prog <k>`), as `const_runtime_parity` does. Size generated programs to the cases needed.
