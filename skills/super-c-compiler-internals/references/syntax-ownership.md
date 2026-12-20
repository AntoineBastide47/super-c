# Syntax Ownership: Module and Body Arenas

Every module keeps two syntax arenas (`src/ast/ast.spc`):
- **Module arena (`Ast.nodes`, `Ast.children`)**: declarations, signatures, constant
  initializers, and pinned bodies (generic functions, `const fn`, interface members, generic
  `extend` members).
- **Body arena (`Ast.b`)**: releasable function bodies (non-generic, non-`const fn`,
  non-interface, non-generic-`extend`) plus desugared nodes appended to them.

`SC_SYNTAX_STATS=1` prints per-phase syntax accounting (`parse`, `resolve`, `typecheck`,
`borrowck`, `prepare`, `release`, `emit`).

## Ids and Arenas

A `NodeId` with bit 30 (`NODE_BODY`) set indexes `Ast.b` at `id & NODE_BODY_MASK`; every other
id indexes `Ast.nodes`. `NodeList` starts carry the same bit for `Ast.b`'s child array. The
body arena owns its own `types`, `resolutions`, `mono_at`, `dyn_at`, and `deref_at` tables so
releasing it frees them together.

Both arenas are `SplitVec`s: `freeze_nodes`/`freeze_resolutions` pin them before parallel
stages (publishing `SplitVec.blen` atomically), and `thaw_nodes`/`thaw_resolutions` fold
spills back after joining. Never re-pin a frozen array.

Routing and pinned bodies:
- `Parser` routes via `Ast.sink_body`. Local `const` items and `dyn fn` targets always parse
  into the module arena (`Parser::parse_dyn_target`).
- Pinned bodies parse after the module's declarations (`Parser::parse_deferred`, from
  `Ast.decl_end` on) so edits inside a pinned body do not shift declaration ids (on any parse
  diagnostic, `build_ast` reparses in source order for diagnostic ordering).
- Contract clauses parse into `Ast.contracts` (`Contract { owner, binder, expr, kind, at }`),
  persisted in the prelude image and read before release.

Rules for scans and per-node tables:
- Enumerate both arenas with `nnodes()` and `nth_id(k)` (module arena first). If a scan
  appends nodes, snapshot counts first.
- Index per-node scratch tables with `dense(id)`, never raw `NodeId` (a raw body id exceeds
  `NODE_BODY` and would allocate gigabytes). Test membership with `valid(id)`.
- Stable closure/fn-type/local-const names use `graph::items::stable_name` (owner item key +
  offset within item range) so edits elsewhere in the module do not rename them.

## Batch Release Contract

A batch build releases releasable body arenas in three steps: non-`std` modules stream-release
`Ast.b` as each `borrowck_all` job finishes (when `stream_release` is active),
`Package::release_bodies_early` frees remaining non-lazy body arenas after
`flush_asserts`/`flush_consts` and before `checks`, and `Package::release_bodies` in
`cemit_package` frees any remaining releasable arenas after `InstGraph::collect` and
`graph_inst_asserts`, together with body-arena `call_info` and `mono` entries
(`Ast::release_body_facts`; distinct body type arguments survive in `Ast.mono_live` for emission
liveness). See [core-ir-publication.md](core-ir-publication.md) for the persistent records
replacing post-release reads.

`SC_FACTS_CHECK` snapshots module and body arena counts separately and enforces the release
contract ([ir-layers.md](ir-layers.md), The Freeze Contract). `super-c lint` never reaches
emission and keeps all arenas.

## Language Server: Closed-Document Release

Between analysis rounds, the LSP releases the body arena and compacts retained side tables
(`Ast::compact_closed`) of every closed module (`release_closed`) except modules demanded by the
constant engine (`Package.body_hold`) and modules owing a borrow check (`Package.bc_pending`).
Once borrow checks finish, closed disk-backed modules also release `Module.source` (re-read lazily
through `Package::source_of` / `hydrate_source`), and a one-shot `repack_closed` compacts small
retained buffers onto main-thread slabs. Recursion summaries (`Package.recur`) and coroutine
scans (`Package.reach_scans`) persist across release.

- **On-demand reparse (`reparse_bodies`)**: reparses source to restore an identical body arena
  (parser is deterministic from source), then re-resolves and re-typechecks. Triggered for
  newly opened documents, affected modules, and CTFE-demanded modules (`Interp.body_missing`).
- **Item-level invalidation**: `Package.def_refs` tracks cross-item references across body
  release. Edits strictly inside one plain function body (`body_candidate`) invalidate only
  that body and its body readers (`RecompileStats.body_only`); `extend` header edits or
  module-arena shape changes (`same_shape`) fall back to the import closure.
- **Positional queries**: `ensure_bodies` and `hydrate_refs` reparse only the defining and
  referencing modules for references, rename, and call hierarchy; the next round releases them
  again. `SC_LSP_STATS=1` prints per-round retention and reparse counts.
