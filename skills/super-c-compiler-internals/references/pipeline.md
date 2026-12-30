# Pipeline Overview

The compiler lowers Super-C through Core IR to LIR, optimizes LIR, emits native objects,
and links them with its own linker. `--emit-c` selects readable C11 output instead.
Stages operate on per-module data within a shared `Package`. The production pipeline
is `run_package` in `src/driver/emit/entry.spc`:

```
prelude_stage             -- the std prelude alone: load, filter, resolve, typecheck through the
  |                          prelude gate (check_prelude), saved as an image and loaded back, or
  |                          the cached image (driver::prelude_image; stages.md)
load_user                 -- the root's module closure after the prelude (Package.root_module);
  |                          its files read and parse while the prelude checks (--jobs)
  |
platform_filter           -- @platform/@arch/@when gating: compact items by target mask
  |                          (parallel under --jobs); then index_append indexes new modules
  |
resolve + HIR, per module -- resolver::resolve, then hir::lower_module immediately after
  |                          (parallel frontier under --jobs; HIR = the sugar-keyword desugar)
typecheck, per item       -- type inference, obligations, instance recording; item jobs over
  |                          the schedule graph's components (driver::sched), one checker per
  |                          module under its lease, visibility by the static component rule
  |                          (item-index.md); the prelude gate job publishes the prelude's
  |                          types (type-identity.md); the serial path runs the same jobs
  |                          in order
gen_struct::desugar       -- post-typecheck fixpoint AST desugar (`src/typechecker/gen_struct.spc`;
  |                          no-op unless `Package::has_generative_structs()`): synthesizes plain
  |                          concrete structs and unrolled generative `extend` methods (on both
  |                          generative and plain structs), lowers first-class
  |                          `std::collections::soa` syntax (`Package::soa_kind`), remaps concrete
  |                          uses, and records `Package.gen_ty_map` / `Package.gen_fn_map` before freeze
check_package_wide        -- cross-module reflection-bound obligations (`discharge_obligations`),
  |                          CPU feature call checks, SIMD table build, and `tc::check_annotated_fns`
  |                          signature validation for `Reflect::annotated_fns`, once all modules typed
  |
borrowck_all              -- lowers every body to Core IR (kept in irl::Keep, viewed by the
  |                          evaluator from here), replays the event tape, runs the loan
  |                          analysis, then elaborates each kept body's drops over the same
  |                          facts (the keep holds elaborated bodies); splits large modules into
  |                          64-item chunks (`BC_CHUNK`, worker-pinned `BcSlot`s via
  |                          `run_jobs_workers`, item-index.md); body syntax stays
  |                          until cemit_package releases it (syntax-ownership.md). With
  |                          `Package::lazy_std` (builds and non-std lints reusing the prelude
  |                          image), a std prelude module or
  |                          prelude-only dependency (Package::prelude_dep) other than a
  |                          runtime one (Package::bc_lazy) has no job: bc_std_closure then
  |                          runs the same pass, serially and in item order, over its bodies
  |                          the build reaches (reach_root's roots, then what a kept body calls
  |                          or names as a value, the conformance methods of an interface
  |                          member it calls, and for each touched module or called interface
  |                          its `Free::free` conformances once a body drops and, when proofs
  |                          run, its type invariants and conformance spec functions), to a
  |                          fixed point
[verification gates]      -- SC_FACTS_CHECK / SC_LAYOUT: each pass is a NO-OP unless its env
  |                          var is set
lint + recursion + flush  -- lint_unused_items, check_recursion (ir::recursion: unbounded
  |                          recursion over summaries of the kept bodies, an error, every build),
  |                          then cir.flush_asserts, flush_inst_asserts, cir.flush_consts
  |                          (deferred static_asserts, per-instance asserts of generic functions,
  |                          and consts a check could not fold; before proofs so proof keys see
  |                          deterministic CTFE records), `Package::release_bodies_early` +
  |                          `Global::trim()` (non-lazy body arenas freed before proofs),
  |                          prove_cached (`src/prove/`, skipped by `-fno-prove`), and check_always_panics (an error, every build; one
  |                          job per linted module, a private engine per worker); the interpreter
  |                          reads kept bodies through a read-only Keep view here (see Core IR)
runtime + external C      -- write super_rt.h (the runtime itself is std/rt/base.spc, a module);
  |                          ext_c_collect (@link flags into __ldflags)
  |
emission planning         -- compute_emit_live (module-arena resolutions + item index edges);
  |                          Package::emit_order (Kahn over dependency rows read from syntax);
  |                          every constant evaluated once more with the kept bodies it
  |                          touches copied into the evaluator, then the keep view closes
  |
cemit_package             -- InstGraph.collect() over the kept Core IR bodies of every module that
  |                          emits (dead prelude modules seed nothing; a lazy module seeds only
  |                          the bodies the borrow pass kept, and a reference lowers any other
  |                          one, `body_idx`), graph_inst_asserts
  |                          (the static_asserts of every demanded generic instance), then
  |                          Package::release_bodies frees remaining body syntax (a lazy module
  |                          keeps its arena: emission lowers its unlowered bodies); then per-module
  |                          TU emission (emit/tu.spc); per body: drop elaboration only for
  |                          a body emission lowered itself, the inliner, bounds-check
  |                          elimination, and post-inline Core IR heap-to-stack conversion
  |                          (`ir::h2s::run` in `src/ir/h2s.spc`, in `DropCtx::apply_drops`);
  |                          parallel frontier under --jobs;
  |                          a module whose backend holds BK_LIR also lowers each body
  |                          and derived destructor to LIR (see LIR); it returns at S_LOWERED,
  |                          its emitters, lowerers, instance graph and inline store going with it
syntax_done               -- the front end's data after its last reader: the line tables (kept
  |                          with std::crypto::secret, whose check reports at the sources), then
  |                          (unless a later stage reads them) every module's syntax and source,
  |                          the index, the item schedule and the build's evaluator, then
  |                          Global::trim gives the freed pages back (core-ir-publication.md)
lir_stage                 -- the LIR optimizer (opt-level > 0; a job takes an earlier build's result
  |                          when it reads the same, lir::ocache), each module's held record into the
  |                          next per-TU cache image, the constant-time check of every body and
  |                          the removal of the secret marks (lir::ct), with --emit-c the checked
  |                          @constant_time bodies (cemit::BK_CT) compiled by the native backend
  |                          (ct_object), the LIR check (SC_LIR), the render boundary
serial write-out          -- __sc_fwd.h, one __sc_t/<type>.h per type, per-module .h, then
  |                          (--emit-c) the module TU shards (<module>.c, __p<k>), per-owner
  |                          instance shards (<module>__inst.c), __sc_registry.c, __sc_ct.o and
  |                          __sc_manifest (a shard streams out as includes, head, its chunks,
  |                          tail); then prune_orphans drops stale outputs
native objects + link     -- a linking build: the generators (x64gen, a64gen, wasmgen) in
                             parallel under --jobs, then the own linker (src/link/)
```

Order facts that surprise people:

- **HIR runs inside the resolve stage**, per module, immediately after that module's
  `resolve()`, not before resolution and not after typecheck (`resolve_module`,
  `src/driver/emit/core.spc`).
- There is **no `src/desugar/`**: `src/hir/lower.spc` is the pre-typecheck sugar desugar
  (`launch`, `select`, `parallel for`, `|>`, `matches`), and `src/typechecker/gen_struct.spc` is the post-typecheck
  generative-struct and `std::collections::soa` syntax desugar (skipped when no generative syntax
  exists). The parser is `src/ast/parser.spc` (no `src/parser/` either).
- Core IR lowering happens **inside borrowck** (and again on demand during emission for
  instances); `core_ir_pass`, `layout_pass`, `cemit_pass` in the driver are env-gated
  verification reruns, not production stages.
- Core IR custom-attribute intrinsics (`IN_TYPE_ID`, `IN_CUSTOM_ATTR`, `IN_CUSTOM_ATTRS`,
  `IN_ANNOTATED`, `IN_ANNOTATED_FNS` in `src/ir/core.spc`) lower to static constant exports via
  `Interp::eval_custom_attr_export` (`src/ir/interp/eval.spc`) and `CEmit::ca_need` (`src/emit/cemit/symbols.spc`,
  journaled as `RK_CA`). `InstGraph` (`src/graph/instances.spc`) seeds `IN_ANNOTATED` /
  `IN_ANNOTATED_FNS` targets as liveness roots in both `walk_body` and `WalkCache`,
  `lint_unused_items` exempts discovered items, and `tuc::ann_pkg_digest` (`src/driver/tuc.spc`)
  invalidates TU and proof caches of querying modules when package-wide annotated items change.
- Drop elaboration is a **per-body step of the borrow pass** (`bc_elaborate`, right after
  the body's analyses): the keep holds elaborated bodies, the inliner splices elaborated
  callees, and emission elaborates only the bodies it lowers itself (per-instance
  re-lowerings, wrappers). It is not a pipeline stage.
- Self tail calls become jumps in the same per-body step, after drop elaboration
  (`flow_ir::bc_tail_calls`, `ir::tailcall::convert`; emission converts the bodies it
  lowers itself, before the inliner), in every profile. `@tail_recurse` and `@tail_call`
  (`ir::tailcall::check_tail_calls`) errors come from the borrow pass; without a keep (the
  language server, the in-process `compile` harness) only `@tail_recurse` and `@tail_call`
  functions' bodies are elaborated and checked, for their errors. `@tail_call` carries
  `Body.tail_call` into LIR (folding tail `jmp` returns at `-O0`, disabling callee inlining,
  cold outlining, duplicate folding, and `preserve_most`) and emits `SC_MUSTTAIL` in C when
  the caller and callee C signatures match.
