# Super-C for VS Code

Language support for Super-C (`.spc`), standalone LIR (`.lir`), and `build.toml` manifests, backed by `super-c lsp`.

## Features

- Live diagnostics for `.spc` files, `.lir` modules (parse + verify), and `build.toml` manifests
- Hover for types, signatures, and documentation
- Go-to-definition, go-to-type-definition, and go-to-implementation
- Find references and document highlights
- Rename with prepare-rename validation
- Completion and signature help
- Document symbols and workspace symbols
- Folding ranges and selection ranges
- Inlay hints
- Semantic tokens (full, range, and incremental delta)
- Document formatting (`super-c fmt` canonical style)
- Quick fixes and fix-all code actions
- Call hierarchy and type hierarchy

## Setup

1. Build or install `super-c` and add it to `PATH` (or set `superc.serverPath` in VS Code settings).
2. Install extension dependencies:

```sh
cd editors/vscode
npm install
```

- **Development:** Open `editors/vscode` in VS Code and press F5 (Run Extension).
- **Package and install:** Run `npx @vscode/vsce package`, then
  `code --install-extension super-c-0.1.0.vsix`.

## Settings

- `superc.serverPath`: Path to the `super-c` binary used to spawn `super-c lsp`. When unset, the
  extension checks `<out-dir>/release/super-c`, then workspace-root `super-c`, then `super-c` on
  `PATH`.
- `superc.trace.server`: LSP wire trace level (`off`, `messages`, or `verbose`).

## Notes

- The language server re-analyzes the workspace without codegen on each edit (typically tens of
  milliseconds on a compiler-sized codebase).
- A workspace-root `build.toml` anchors analysis at its `root` entry. Files outside that module
  graph are analyzed standalone, matching `super-c lint <file>`.
