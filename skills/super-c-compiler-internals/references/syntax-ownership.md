# Syntax ownership: the body arena

Every module keeps two syntax arenas (`src/ast/ast.spc`). The module arena (`Ast.nodes`,
`Ast.children`) holds the declarations, every signature, every constant initializer and,
past them, every pinned body. The body arena (`Ast.b`) holds the releasable bodies: the block of every
function that is not generic, not `const fn`, not an interface member and not a member of
a generic `extend`, with the nodes a desugar appends to such a body. The driver frees the
body arenas once the last reader of body syntax has run, after the instance graph and
before emission plans and renders the C, which is where the build's memory peaks. This is the record of the
measurement that gated the change, the design, the release contract and the
results.

## Measurement

One transpile of the compiler (92 modules, 5.0 MiB of source, release compiler, one
worker) before the split:

| Value | Result |
|-------|-------:|
| nodes after parse | 737k at 60 B = 46.4 MiB retained (children 1.8 MiB) |
| nodes inside bodies | 641k (87%) in 4,855 bodies = 36.7 MiB |
| syntax live after resolve, typecheck, emission | unchanged: 76 MiB of frontend data survived to the peak |
| body semantic side tables | resolutions 8.7 MiB, types 4.3 MiB, other tables 5.2 MiB |
| largest module (`typechecker`) | 103k nodes, 9.9 MiB retained |
| peak live / peak RSS | 160 MiB at the plan phase / 197 MiB |
| bodies emission re-lowers | generic, `const fn` and interface-default bodies: 1,607 bodies, 65k nodes (10%) |
| LSP retention per open or closed document | the workspace package, 93.5 MiB (bodies 39%), the same for a closed document |
| body edit in the largest module | 67 ms; 365 unchanged sibling bodies re-checked (about 7 ms of it) |

Edit latency does not depend on syntax ownership: the recheck closure is the module because
the checker keeps module-level tables, and 48 ms of the 67 were a quadratic dead-store lint
(fixed separately; the round is 17 ms now). The measure that gated the change is the batch peak:
release the body syntax and its per-node tables before the C is planned. `SC_SYNTAX_STATS=1`
prints the accounting per phase (parse, resolve, typecheck, borrowck, prepare, release, emit).

## Ids and arenas

A NodeId with bit 30 (`NODE_BODY`) set indexes the body arena at `id & NODE_BODY_MASK`;
every other id indexes the module arena. A NodeList start carries the same bit for the
body arena's child array. The accessors (`at`, `at_const`, `list`, `type_of`, `set_type`,
`resolution_def`, `set_resolution_def`, `type_args`, `dyn_use_at`, `deref_use_at`)
dispatch on the bit; the body arena owns its own `types`, `resolutions`, `mono_at`,
`dyn_at` and `deref_at` tables so a release frees them too. Both arenas are `SplitVec`s:
`freeze_nodes` / `freeze_resolutions` pin both before a parallel stage appends
(`freeze_resolutions` pins the per-node `types` of both arenas too, and a checker's
`init_types` inside the stage keeps them pinned), and
`thaw_nodes` / `thaw_resolutions` fold the spill back once the stage has joined. A frozen array
publishes its base length atomically (`SplitVec.blen`): a reader on another task never reads the
base vector's own length, which the owner's append updates. Every
stage thaws exactly what it pinned, all four node arrays included: a pin of a still-frozen
array would move its split under the entries a lowering spilled past it, so `freeze`
refuses one.

The parser routes through `Ast.sink_body`: `parse_function` turns it on for a releasable
body (the `pinned` argument, the `pin_scope` of an interface or generic extend, and the
function's own generics decide) and restores it after the block and its named-return
bindings. A later stage that appends nodes sets the sink to the arena of the body it
extends: the HIR lowering per marker and the checker per function body (`check_item`). Two body constructs parse into the module
arena because a later reader needs them after the release: a local `const` (its value may
enter a type) and the target of `dyn` (a `dyn fn` signature node is the identity of its type,
which emission spells, see `Parser::parse_dyn_target`).

A pinned body (a generic function's, a `const fn`'s, an interface default, a generic extend's
member) parses after the module's last item and its root (`Parser::parse_deferred`):
`parse_function` skips the block's tokens (`block_end`) and leaves `BODY_DEFERRED` in the body
field, and the bodies then parse in source order into the module arena from `Ast.decl_end` on
(`Ast::past_decls`), each with its named returns' bindings first, so its block is the last node
of its run. An edit inside a pinned body keeps the id of every declaration, which the per-TU
cache's sections name. A parse with any diagnostic parses the module again in source order
(`build_ast`), so the diagnostics keep their order and their recovery. The owner of a node past
the declarations is the function whose run holds it, an interface's members' runs being the
interface's (`graph::items::run_slot`, `ItemSched.pin_hi`).

Contract clauses are body syntax: a function's `requires`, `ensures` and `decreases` parse after
the sink turns on for its body, a loop's `invariant` and `decreases` with the loop. An interface's
method without a body has no body arena, so its clauses parse into the module arena. The clause
records are a parse-time side table, `Ast.contracts` (`Contract { owner, binder, expr, kind, at }`,
an owner's range through `contracts_of`), which the prelude image persists. The checker, the
lowering and the prover read the clauses before the release; nothing reads them after it.

Rules for every scan and every table indexed by node id:

- Enumerate both arenas: `nnodes()` and `nth_id(k)` (module arena first). A scan that
  appends nodes walks the two arenas over their pre-loop counts, since `nth_id` reads the
  live module-arena length.
- Index a per-node scratch table by `dense(id)`, never by the raw id; test membership with
  `valid(id)`. A raw body id is above `NODE_BODY` and a table sized to it costs a gigabyte.
- Ordering by id holds inside one arena (post-order: children before parents), except that a
  pinned body follows every declaration (below). Across arenas a body id sorts after every
  module id.
- Closure symbols spell `closure_s<key>_<offset>`: the owner item's name key and the node's offset in
  the item's own range of its arena, in hex (`graph::items::stable_name`), so an item added or removed
  elsewhere in the module renames none; `closure_<node>` and `closure_b<index>` only for a node no item
  owns (`Mangler::closure_sym`). A function type's `fnt<module>_` and a local constant's `__l` suffix
  spell the same way.

## Release contract

A batch build frees every module's body arena at one point: `Package::release_bodies` in
`cemit_package` (`src/driver/emit.spc`), right after `InstGraph::collect` and
`graph_inst_asserts`. By then every body is lowered, kept (`irl::Keep`) and analyzed, every
constant and `static_assert` is evaluated, and the emission liveness and `emit_order` (each
module's row from live syntax, `emit_dep_row`) have run. The per-instance check runs after
the evaluator's view of the keep has closed, so a condition such as `T::is_signed()` lowers
its non-generic callee from syntax. The constant pre-pass before emission copies the kept
bodies it touches (`Interp.copy_kept`) before the view closes, so emission's constants need
no syntax; it skips a constant whose initializer evaluated whole before the view opened
(`Interp.whole`), whose callees are the evaluator's own boxes already. The `call_info` and `mono` entries of body-arena nodes go with the arena
(`Ast::release_body_facts`, in `Package::release_bodies`); the freed `mono` entries'
distinct type arguments stay in `Ast.mono_live` for the emission liveness. A NODE_BODY
read after the release is a bounds abort in
`Vector::at`. `super-c lint` does not reach emission and keeps every arena. The LSP
releases per document, see below. The measurements and the reader inventory are in
[core-ir-publication.md](core-ir-publication.md).

What emission reads of a body after the release, and the owned record that carries it:

| Reader | Record |
|--------|--------|
| the inliner's callee vetting (`callee_slot` lowered callees from syntax per task) | `InlineStore` (`src/ir/inline.spc`): every kept env-free lowering that some kept body calls is vetted once in `cemit_package` (size gate first), accepted callees copied compact; `Package.inl_store` for the emission's lifetime, read by every task |
| a user local's declaration: its name text and kind (`let`, parameter, loop binding, pattern name) | `LocalDecl.name()` (offset and length inside its span), `LocalDecl.dkind` (`LK_*`), filled by `Lowerer::local_decl`; the record stays 32 bytes |
| a closure's captures (names and types), parameter and return types, mutable-capture and borrowed-capture masks; a `fn(..)` type written in a body | `Ast.closure_facts` / `cap_facts` (`ClosureFact`, `CapFact`): recorded by `check_closure_in` and by the `fn` type lowering; the checker sets mask bits while it checks the body (`tc_note_capture_mut`) and at a plain `fn(..)` bound (`tc_borrow_owned_caps`), the borrow checker (`flow_ir`) adds the mutable bits Core IR shows; types remapped at publication |
| inline assembly text | `CoreBody.asms` / `asm_spans` (`AsmRec`), copied by `lower_asm`; the rvalue's `item.node` is the record index |
| the declarations a `free` method's body touches (free-glue completion) | `Ast.free_touched`, recorded by `tc_record_free_touches` after the body check |
| the type arguments of a body's recorded instantiations (`mono`), for the emission liveness (`emit_live_row`) | `Ast.mono_live`: their distinct type ids, recorded by `release_body_facts` |

The `SC_FACTS_CHECK` watermarks carry the body arena's counts separately and skip them
once the arena is released. They hold `call_info` and `mono` to their snapshot up to the body
facts release and to their released length after it (`Ast::Released`), and require that release
exactly when the arena is released (the freeze contract in [SKILL.md](../SKILL.md)).

## Results

Release compilers over the same source, one worker, `--cc=true` (`SC_BUILD_STATS=-
SC_BUILD_MEM=1`, `SC_SYNTAX_STATS=1`); before = the compiler without the split; after = the
split with the release after emission planning, before the instance graph (the release
point today follows the graph, see [core-ir-publication.md](core-ir-publication.md)):

| Measure | Before | After |
|---------|-------:|------:|
| nodes retained at typecheck (capacity) | 47.8 MiB | 56.4 MiB (the two arenas' reserves; freed at the release) |
| syntax retained after the release: nodes, children, resolutions, types, other tables | 47.8 + 1.8 + 8.7 + 4.3 + 5.2 MiB | 13.8 + 0.6 + 1.3 + 0.7 + 1.7 MiB |
| live at the borrow-check boundary | 121.5 MiB | 129.4 MiB |
| live at the plan boundary (the peak) | 160.7 MiB | 114.5 MiB |
| live at the publish boundary | 133.0 MiB | 82.9 MiB |
| peak RSS | 206 MiB | 190 MiB |
| LSP workspace package retained, every document open | 93.5 MiB | 100.8 MiB (reserves and fact tables) |
| body edit round in the largest module | 17 ms | 20 ms (under a concurrent test run) |
| serial self-transpile round, three interleaved pairs (Mcyc medians) | 1710 / 1716 / 1762 | 1757 / 1768 / 1762 (+2.7%) |
| in-process benchmark: heap requested per round, peak RSS over 100 rounds | 419 MiB, 256 MiB | 435 MiB, 270 MiB |

The peak RSS drops less than the live bytes: the high-water mark sat in the checks and
prepare phases (176 MiB after borrow checking, the always-panics engines and the flush), before
the release; the plan phase added 12 MiB over it where it added 44 before. The in-process
benchmark, which transpiles a hundred times in one process, reports a higher high-water mark
than before (the arenas' reserves and the freed body blocks' placement between rounds) even
though each round retains less. The cycle cost is the arena select in every node accessor
(typecheck and borrow checking read every body node) less the emission savings; the hot full
scans hoist the module-arena count (`Ast::nth_id_n`) and the accessors select the arena once
and inline a single access.

Two consumers of body syntax were changed rather than recorded: the inliner no longer
re-lowers a callee per emission task (1,363 lowerings per transpile of the compiler became
one vetting pass over the keep), and the free-glue pass no longer rescans the module per
`free` method at emission. Two latent defects surfaced by the release and fixed: the
emitter located a downcast's enum through a reference type's module (module 0, read as
an unrelated node), and the borrow checker's moved bitset was indexed by the raw node id.
The emitted C differs from the previous compiler only in closure symbol spelling and the
order of hoisted closure bodies; the two-generation fixpoint holds.

## The language server: closed documents release

The server keeps one package per root for its whole life, and only the open documents' bodies
serve a positional feature. After every analysis round (`lsp::analysis::compile`,
`compile_batch`, `recompile`) `release_closed` frees the body arena of every module without an
editor buffer, except the modules the constant engine has demanded (below) and the modules that
owe a borrow check (`Package.bc_pending`: the borrow round, `borrowck_pending`, lowers their
bodies and releases a closed module's after its check). `Ast::release_bodies`
also drops the seeds aimed at body nodes, so a later `init_resolutions` never writes past a
fresh arena. The module arena, its type table and every fact table stay, so declarations,
signatures, hover text and the retained diagnostics need nothing back. The unbounded-recursion
check reads no bodies either: each module's borrow round records a summary of every function it
checks (`Package.recur`, `ir::recursion::Sums`: ends, calls of reported functions and branches),
and the round that finishes checks the summaries of every module that owes no borrow check.
The coroutine and cancellation reachability reads none either: each analysis of a module records
its scan (`Package.reach_scans`, `Package::co_scan`), and `reach_solve` runs over the scans.

A released module's bodies come back through `reparse_bodies`: the module's source parses
again and that parse's body arena replaces the empty one. The parser is a function of the
source alone, so the arena is byte-identical to the one the release freed: every body id, every
fn node's body field and every parse-time side table entry (attributes, lifetimes) is valid
again, and the module resolves and typechecks again to refill the arena's per-node tables (HIR
lowering is idempotent over the module arena; the checker's `init_types` resets the fact
tables). The round parses back:

- the module of a document that opened (`opened`: re-analyzed alone, importers keep their
  analyses since the ids are stable);
- every closed member of the affected set (below), before its re-resolve;
- every module the engine demanded during the passes (`typecheck_set`).

A changed module always parses whole, so its arenas are a fresh parse's and every round leaves
the state a fresh analysis of the same buffers leaves (`incr_state_equals_fresh_over_edit_series`
in `tests/lsp/lsp_incr_test.spc`). The affected set of the round is item-level. `Package.def_refs`
records, per module after each analysis of it (`record_refs`), one edge per (item, declaration
of another item) pair its resolution tables name, keyed by the named declaration
(`module << 32 | node`) with the naming item's declaration node and a flag for a naming node
in the body arena; a node past every item's ranges (a desugar appended later) records a
module-wide owner. The record stands while the module's bodies are released. When the reparse
kept the module arena's shape (`same_shape` against a fresh parse of the old source,
`pristine_parse`, since the analysis appends desugars to the module arena: the node count, the
kind at every id and the child lists), every id names the same declaration. An edit window
strictly inside one plain function's body (`body_candidate`) seeds that function alone in the
body state (`RecompileStats.body_only`); otherwise the items the edit window touched
(`touched_items`: an item owns the bytes from the end of the item before it to its own end, an
extend the bytes before its first member and after its last) seed a walk over the records
(`propagate_touched`): a touched item is full (everything naming it is stale); a full item
reaches every item naming it, a plain function naming it only from its body becoming body
(its calls mean something else, its signature stands) and anything else (a signature or type
spelling it, a constant, a `const fn`, an enum, an interface, a struct) becoming full; a body
item reaches only the readers of its body, the compile-time evaluators and the items naming
it outside a releasable body. Every module holding a reached item re-analyzes; the others keep
their analyses (`RecompileStats.kept`). Two edits fall back to the import closure: an edit of
an extend's own bytes (the conformance it declares reaches modules that never name it) and a
reparse that changed the shape (fresh ids); a reacher whose last analysis reported an error
re-analyzes too (the edit may define the name it lacked). The result-attributability verdicts
(`ItemSched.ret_attr`, recorded at each module's type check while its bodies are live) survive
the item index rebuild of the round; a verdict the edit changed makes the borrow check of every
module that names the function owed again, with its analysis kept.

The constant engine reads foreign bodies for folds and `const fn` scans (`Interp::body_of`,
`fx_scan_fn`). `Interp::body_avail` refuses a body-arena node whose arena is released or not
sized by a check yet, and records the module in `Interp.body_missing` (a refusal for an item
not yet Checked in the item index records too). `typecheck_set` checks the members of a set in import
order (`dep_order`: closure members first, cycles in index order) with a fresh engine per
pass and the members' readiness reset to Resolved; after the pass it parses every demanded
released module back, marks it in `Package.body_hold` (held modules never release again in
that package: the next round needs no parse-back), adds it to the set, and runs the next pass
over the demanders (the members whose check or always-panics probe met a refusal) plus the
parsed-back modules, replacing their records. A refusal of a member typed later in the same
pass stays a refusal, as in a batch build; every extra pass parses at least one module back,
so the passes are bounded by the module count.

A feature that reads a closed module's bodies parses them back through `ensure_bodies`
(re-resolve and re-check with lints off, records discarded): `Server::locate`, `locate_range`
and `hier_locate` for the request's own module (a client may query a document it never
opened), the document-level handlers that map their document themselves, `hydrate_refs`
(the defining module and every module whose record names the definition, in each built root)
before references, rename and incoming calls, and the callee's module before outgoing calls. `decl_signature` finds the signature's end at the
first brace after `fn` instead of reading the body node. The next round releases those modules
again. `SC_LSP_STATS=1` prints one line per round: modules, released, held, KiB retained, ms,
parsed back, extra passes.

Release server over the compiler workspace (manifest root 92 modules, workspace batch 169
modules), one document open (`src/lsp/features.spc`), before = the server without the release:

| Measure | Before | After |
|---------|-------:|------:|
| retained after initialize: manifest root, batch root | 101.1 MiB, 124.5 MiB | 43.4 MiB, 61.7 MiB |
| RSS after initialize | 287 MiB | 224 MiB |
| initialize (compile, compile, batch; the manifest root compiled twice) | 225 + 201 + 158 ms | 227 + 158 ms (the seeding build is republished) |
| round on `didOpen` | none | 33 ms (module parsed back, one demanded module, one extra pass) |
| body edit round | 15 to 18 ms | 17 to 19 ms |
| RSS while editing | 290 MiB | 225 to 231 MiB |
| first references query after a round | 0 ms | 228 ms (261 modules parsed back and re-analyzed) |
| RSS after that query | 290 MiB | 278 MiB |
| RSS after `didClose` (a full rebuild) | 313 MiB | 314 MiB |

The full compile keeps every body live until its last phase, so a rebuild's high-water mark
does not move; the retained state between rounds halves. Held modules after the session: one
(a fold's callee), two after the references query.

The reference record and the item-level affected set, measured with the release server over
the compiler workspace (94 modules, the batch root 173), one document open
(`src/graph/items.spc`), before = the closure rule and a parse-back of every module:

| Measure | Before | After |
|---------|-------:|------:|
| first references query after a round | 320 ms | 64 ms (the defining module and the 2 naming modules parsed back) |
| references after the edits below | 113 ms | 32 ms |
| parameter rename plus a body statement in a function 2 modules call (`visible`) | 326 ms (35 parsed back, 27 held) | 66 ms (3 parsed back) |
| its revert | 186 ms | 56 ms |
| private body edit round | 12 ms | 12 ms |
| peak RSS of the session | 294 MiB | 233 MiB |
