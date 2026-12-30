# 18.3 Super-C Compiler API and SDK

The SDK is the compiler source at a release tag. Vendor the repository and import modules under
`src/api/`:

```sh
super-c vendor <compiler repository> superc --ref=<release tag>
```

```superc,ignore
import vendor::superc::src::api::session as ses;
```

Only `src/api/` is visible to clients. All other compiler items are `pub(package)`: naming one
directly or through a glob import causes a visibility error. Facade items expose only client-visible
types.

For compiler pipeline internals and standalone LIR details, see [Chapter 16](../16-for-the-compiler-nerds/01-pipeline-and-ir.md).

## Integration Modes

| Mode | Description | Entry point |
| --- | --- | --- |
| Native | Import facade modules and build the tool with `super-c build`. | [examples](../../compiler-api/examples) |
| Compiled-in tools | List analyzer and hook modules in `build.toml` (`[tools] analyzers`, `[tools] hooks`). `super-c lint`, `build`, and `run` compile them with the vendored source and run them. | `api::analysis`, `api::build` |
| C ABI | Build a shared library from `src/api/c_abi.spc` with `[lib] type = ["shared"]` and `exports = "c"`, and include [`sdk/libsuperc.h`](../../../sdk/libsuperc.h). | `api::c_abi` |
| Process protocol | Run `super-c tool-server --stdio` (or `--socket=PATH`) and exchange JSON frames. [`sdk/protocol/v1.transcript`](../../../sdk/protocol/v1.transcript) records requests and exact replies. | `api::protocol` |

## Modules and Stability

| Module | Capability | Stability |
| --- | --- | --- |
| `api::session`, `api::source`, `api::errors` | Sessions over projects or files, file providers, edits, cancellation, budgets, error codes | provisional |
| `api::syntax` | Lossless syntax trees, tokens, trivia, formatting, text edits | provisional |
| `api::semantic` | Symbols, types, layouts, hover, references, outline, rename | provisional |
| `api::refactor` | Validated refactorings, structural matching | provisional |
| `api::analysis` | Analyzers with facts, prerequisites, fixes, and cached results | provisional |
| `api::build` | Build plans, reports, steps, and hooks | provisional; hooks experimental |
| `api::cli` | Command-line interface for tool compilers | provisional |
| `api::ir` | HIR nodes and Core IR functions | experimental |
| `api::lir` | LIR programs: text form, verification, evaluation, objects, loading | experimental |
| `api::backend` | Custom backends over LIR | experimental |
| C ABI (`API_VERSION` 0.1) | `libsuperc.h` | provisional |
| Protocol 1 | `tool-server` | provisional |

Stability levels:

- **stable**: Compatible for the stated major version.
- **provisional**: Source may change across releases with release notes and a migration period.
- **experimental**: Matches only the exact compiler version it targets. Compiler-internal schemas
  (HIR, Core IR, LIR) remain experimental.
- **internal**: Not part of the SDK; covers every compiler item outside `src/api/`.

No surface is stable yet. Read-only surfaces (source, syntax, diagnostics, navigation, types,
layouts, build plans) will stabilize before mutation, transform, or backend surfaces after client
compatibility review. The C ABI uses `API_VERSION` (`major << 16 | minor`) and `superc_api_table`;
the process protocol negotiates its major version in `hello`.

## Guarantees

The API guarantees:

- Revision-consistent views: a view cannot outlive a session update (compile error in native code,
  `stale_handle` in the C ABI and process protocol).
- Explicit ownership and thread-safety rules on every type.
- Stable status codes (`api::errors::Code`) and negotiated capabilities in the C ABI and protocol.
- Deterministic, documented ordering for every enumeration.
- No dependency on mutable compiler internals.
- Explicit errors or capability rejections, never silently incomplete data.

The API does not guarantee:

- Stable numeric IDs across revisions.
- Stable HIR, Core IR, or LIR schemas or binary layouts.
- Process isolation for in-process code: analyzers, hooks, and backends share the compiler address
  space. Use the process protocol for isolation.
- Semantic results for invalid source code.
- Source-compatible access to compiler internals.

## Compatibility Suites

- Native examples build against a vendored compiler copy and run (`tests/api/api_sdk_test.spc`).
- A C client compiles against `libsuperc.h`, links the shared library, and runs
  (`tests/api/api_c_abi_test.spc`).
- `tool-server` matches `sdk/protocol/v1.transcript` reply for reply
  (`tests/api/api_protocol_test.spc`).

## Examples

| Example | Demonstrates |
| --- | --- |
| [diagnostics](../../compiler-api/examples/diagnostics/main.spc) | Check a project and print diagnostics with error codes. |
| [rename](../../compiler-api/examples/rename/main.spc) | Rename a declaration and print the resulting edits. |
| [lir](../../compiler-api/examples/lir/main.spc) | Build a function as LIR text, verify it, evaluate it, and compile an object file. |
| [build-hook](../../compiler-api/examples/build-hook/main.spc) | Plan and run a build with a hook that writes an artifact. |

Each example is a standalone project. Copy its directory, vendor the compiler into `vendor/superc`,
and run `super-c build`.
