// Package construction and module loading: reads the root module plus its transitive imports into
// per-module Asts, auto-imports the std prelude, and seeds the nominal builtin decls. Serves the
// package-level lookups every later stage relies on (O(1) public-decl name index, cached import
// closures). After typechecking, propagates concrete generic instances to their home modules
// (owner-emits, to a fixpoint) and computes the dependency-first module emit order for codegen.
import stdio;
import stdlib;
import atomic;
import driver_shim as shim;
import std::platform::fs;
import std::platform::clock;
import std::parallel::task as ptask;
import lexer::token as tok;
import lexer::lexer as lexer;
import lexer::token_type as tt;
import ast::ast as *;
import ast::parser as parser;
import std::parallel::atomics as atm;
import std::parallel::sync as psy;
import std::parallel::runtime as prt;
import graph::items as gitems;
import ir::layout as lay;
import ir::cpu_features as cf;
import ir::recursion as recur;
import ir::lower as irl;
import target::table as tgt;
import utils::persist as *;
import driver::util as dutil;
import emit::rt_h as rth;
import utils::errors as errs;
import utils::opt_report as optr;
import build_system::manifest as bman;

/// Number of nominal builtin types; sizes Package.builtin_decls. Pinned to BuiltinType::BT_COUNT.
pub(package) const BT_COUNT_N: usize = BuiltinType::BT_COUNT as usize;

/// One loaded module: its `::`-joined module path (the mangling/lookup key), the file it came from, its
/// source text and parsed Ast. The Ast is held by value, so `has_ast` records whether lex/parse succeeded.
@derive(Persist)
pub(package) struct Module {
    pub(package) path: String, // "std::string"; the root module is its file stem (owned)
    pub(package) file: String, // filesystem path the source was read from (owned)
    pub(package) source: String, // file contents (owned; span offsets index into it)
    /// Byte length of the original file in `source` before `gen_struct::append_src` appended
    /// synthetic spans; `0xFFFFFFFF` when `source` has no synthetic suffix.
    pub(package) orig_src_len: u32,
    /// `str_id(source)`: the content this build read, what the emit stamp, the prelude image and the
    /// per-TU cache record for the module.
    pub(package) src_id: u64,
    /// The file's mtime from the stat taken before the read (`read_file_mt`); 0 when the source is not
    /// a file's.
    pub(package) mtime: i64,
    // The parsed AST; after hir::lower runs it IS the module's HIR (desugared, resolved). In a cell: the
    // parallel stages change a module's tree through the shared package, under its write lock
    // (`module_ast_ptr`, `wl_take`).
    pub(package) ast: UnsafeCell<Ast>,
    pub(package) has_ast: bool,
    pub(package) prelude: bool, // part of the auto-imported std prelude
    /// The vector backend file (`std/simd/backend/<isa>.spc`): its entries render apart, so the
    /// module emits no unit of its own.
    pub(package) backend: bool,
    /// The import root the file came from (`PKG_*`, or `PKG_VENDOR + k` for the k-th `vendor/<name>`):
    /// what `pub(package)` reaches.
    pub(package) pkg: u16,
    /// What `pub(module)` reaches: the files whose path is this one or starts with it and `::` (the
    /// declaring file's path minus its last segment, the whole path for a directory index; `std` for the
    /// prelude). Empty: the whole package.
    pub(package) scope: String,
    /// A directory imported without an index file: its source glob-imports every `.spc` file in it.
    pub(package) implicit_index: bool,
}

extend Module {
    /// Original file source bytes, excluding any synthetic suffix appended by `gen_struct`.
    pub(package) const fn orig_source(self: &Self) str {
        if self.orig_src_len == 0xFFFFFFFF || self.orig_src_len as usize >= self.source.len() {
            return self.source.as_str();
        }
        return self.source.as_str().slice(0, self.orig_src_len as usize);
    }
}

/// `Module.pkg` values: std (the prelude, the runtime and `std::`), the `ffi/` bindings, the project (its
/// root, `src/`, `tests/`, `bench/`), then one per `vendor/<name>`.
pub(package) const PKG_STD: u16 = 0;
pub(package) const PKG_FFI: u16 = 1;
pub(package) const PKG_PROJECT: u16 = 2;
pub(package) const PKG_VENDOR: u16 = 3;

/// `Package::soa_kind` return tags for `std::collections::soa` container types.
pub(package) const SOA_NONE: u8 = 0;
pub(package) const SOA_DYN: u8 = 1;
pub(package) const SOA_SLICE: u8 = 2;
pub(package) const SOA_SLICE_MUT: u8 = 3;
pub(package) const SOA_ARRAY: u8 = 4;
pub(package) const SOA_AOSOA: u8 = 5;

/// `lookup`'s asking module for a lookup the compiler makes itself: every exported item answers.
pub(package) const FROM_ANY: u32 = 0xFFFFFFFF;

/// One shard-policy entry: module `module` (its `::` path) emits `tus` module TUs and `insts`
/// instance shards; a count is a schema, changed only by editing the policy.
pub(package) struct ShardRule {
    pub(package) module: String,
    pub(package) tus: u32,
    pub(package) insts: u32,
}

/// Item readiness states (`ItemSched.state`), monotone per item: a transition only moves up,
/// and every semantic write an item publishes lands before its state does (release store),
/// so a reader that observes a state (acquire load) sees those writes. The batch build's
/// visibility is the static schedule rule (`graph::items::visible`); the states serve the
/// language server's module-order passes, the digest and the tests. An item goes Resolved ->
/// Checking -> Checked -> IrReady; values 2 and 3 are unused.
pub(package) const IS_PARSED: u8 = 0;
pub(package) const IS_RESOLVED: u8 = 1;
pub(package) const IS_CHECKING: u8 = 4;
pub(package) const IS_CHECKED: u8 = 5;
pub(package) const IS_IR_READY: u8 = 6;

/// The item schedule index (`graph::items`): one record per `PkgIndex.items` entry, stored as
/// parallel arrays indexed by ItemId. `key` is the stable item key (module path, top-level
/// ordinal, member ordinal: independent of node ids, so a body edit renumbers nothing);
/// `sig_hash` the post-typecheck signature hash; `pre_off`/`pre_edges` the precheck dependency
/// ranges (CSR by owner, targets ascending) read from the resolution tables after resolution;
/// `fin_off`/`fin_edges` the final ranges refined after the checks (typecheck resolutions and
/// the engine's dynamic body edges); `comp` the precheck strongly connected component of each
/// item in dependency-first order; `state` the readiness state; `by_node` the items of each
/// module (the `mod_items` ranges) ordered by declaration node for the (module, node) lookup.
/// The diagnostic owner of an item is its module (`ItemMeta.module`).
pub(package) struct ItemSched {
    pub(package) key: Vector<u64>,
    /// Per item, a key that names it by its module's path, its kind, its name and its owner's key (an
    /// extend by its target's and interface's text), with its occurrence among the module's items of
    /// the same: an item added or removed elsewhere renumbers none (`graph::items::open`).
    pub(package) skey: Vector<u64>,
    /// Per item, what another module's code may read of it: the targets of its declaration's references
    /// (its module-arena resolutions, the type check's included: no body in the body arena), the extends
    /// of each type among them, its extend and its members (`build_final`). CSR.
    pub(package) shp_off: Vector<u32>,
    pub(package) shp_edges: Vector<u32>,
    /// The extends of each type item (`build`): CSR by the target's item.
    pub(package) xoff: Vector<u32>,
    pub(package) xtgt: Vector<u32>,
    pub(package) sig_hash: Vector<u64>,
    pub(package) pre_off: Vector<u32>,
    pub(package) pre_edges: Vector<u32>,
    pub(package) fin_off: Vector<u32>,
    pub(package) fin_edges: Vector<u32>,
    pub(package) comp: Vector<u32>,
    pub(package) ncomp: u32,
    pub(package) state: Vector<u8>,
    /// Per item: 1 when every borrow-carrying `return` of the function is a bare parameter (the
    /// modular lifetime check pinned the result's borrows), 0 when not, 2 while unrecorded. The
    /// driver records a module's verdicts right after its type check (`bc_record_ret_attr`); the
    /// borrow pass reads them at every call, so a callee's body syntax can be released before its
    /// callers are analyzed.
    pub(package) ret_attr: Vector<u8>,
    pub(package) dyn_edges: UnsafeCell<Set<u64>>, // caller item << 32 | callee item, recorded by the master engine
    pub(package) by_node: Vector<u32>,
    pub(package) by_node_key: Vector<u64>, // parallel to `by_node`: decl node << 32 | item id
    /// Per item: the declaration node of the top-level item before it in node order (0 for a
    /// module's first), the exclusive start of the item's own module-arena range; a member
    /// carries its extend's. `body_hi` is a function's body block id (untagged), else 0.
    pub(package) top_lo: Vector<u32>,
    pub(package) body_hi: Vector<u32>,
    /// `body_hi` over the pinned bodies past the declarations (`Ast.decl_end`): a function's body id.
    pub(package) pin_hi: Vector<u32>,
    /// Per item, the nodes of its pinned bodies past the declarations (an interface's: its members'
    /// defaults), which its own module-arena range (`top_lo`) does not hold.
    pub(package) pin_n: Vector<u32>,
    /// The member names of the builtin extends outside the prelude (`graph::items::builtin_edges`):
    /// the name's 32-bit hash << 32 | the extend item, sorted; `bmask` a bit per first byte and
    /// length class of those names, the prefilter of the scan.
    pub(package) bnames: Vector<u64>,
    pub(package) bmask: u64,
    /// The component graph (`build`): `cdep` the components each component depends on, `citem`
    /// each component's items ascending. Both CSR by component.
    pub(package) cdep_off: Vector<u32>,
    pub(package) cdep: Vector<u32>,
    pub(package) citem_off: Vector<u32>,
    pub(package) citem: Vector<u32>,
    pub(package) built: bool,
    /// The final ranges hold the post-typecheck edges (`build_final` after the typecheck frontier,
    /// or `finalize`): what the unused-item lint and the emission liveness read.
    pub(package) final_edges: bool,
    pub(package) finalized: bool, // `finalize` ran: final ranges and signature hashes are current
    pub(package) build_ns: u64, // time of the last `build` (the frontier's per-task edges apart)
    pub(package) final_ns: u64, // time of `finalize`'s final-edge scan
    pub(package) hash_ns: u64, // time of `finalize`'s signature hashes
}

extend ItemSched {
    /// Approximate owned bytes.
    pub(package) const fn retained(self: &Self) usize {
        return (self.key.capacity() + self.sig_hash.capacity()) * 8 + (self.pre_off.capacity() + self.pre_edges.capacity() + self.fin_off.capacity() + self.fin_edges.capacity() + self.comp.capacity() + self.by_node.capacity() + self.top_lo.capacity() + self.body_hi.capacity() + self.pin_hi.capacity() + self.pin_n.capacity() + self.bnames.capacity() * 2 + self.cdep_off.capacity() + self.cdep.capacity() + self.citem_off.capacity() + self.citem.capacity()) * 4 + self.state.capacity() + self.ret_attr.capacity() + self.dyn_edges.get_ref().len() * 16;
    }
}

/// The whole compilation: the root module plus every module reachable through `import`. Modules are kept as
/// separate Asts; cross-module references are DefId{module, node} into this array.
/// LSP: proofs a request stopped between two bodies (`lsp::analysis::prove_module`): the bodies they
/// read, the direct-call components, the modules whose contracts of functions without a body they lower,
/// the kept slot to resume at and the reports so far. An analysis or a parse-back ends them: the bodies
/// name the types of their modules as those were checked.
pub(package) struct ProveResume {
    pub(package) owner: u32, // the module plus one; 0 for none
    pub(package) keep: irl::Keep,
    pub(package) comp: Vector<u32>,
    pub(package) mods: Vector<bool>,
    pub(package) next: usize,
    pub(package) errs: errs::Errors,
}

/// What `lint --proofs` measured: the solver steps of the obligations (`lint --proofs --fix` keeps a
/// change that lowers them), and the rewrites of costly proofs it proposes, by module and position. The
/// lint shows a rewrite only when the file proves with fewer steps after it (`proof_hints` in main).
pub(package) struct ProofLint {
    pub(package) spent: u64,
    pub(package) hints: Vector<ProofHint>,
}

/// A rewrite of the `assert` at [`start`, `end`) of module `module` (`prove::cost_warnings`): the lemma
/// `lemma` (its text) before the item of the function at `item`, and its call `call` in place of the
/// statement. `code` and `msg` are the warning's; `steps`, the solver steps of the function's proof.
pub(package) struct ProofHint {
    pub(package) module: u32,
    pub(package) steps: u64,
    pub(package) code: u16,
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) item: u32,
    pub(package) msg: String,
    pub(package) lemma: String,
    pub(package) call: String,
}

pub(package) struct Package {
    pub(package) modules: Vector<Module>,
    /// The module path index `find` reads: FNV hash of a module path -> the newest module with that
    /// hash, and per module the next older module whose path has the same hash (SYM_NONE ends a
    /// chain). `add_module` is the one place modules join the package, and paths never change.
    pub(package) mod_index: Map<u64, u32>,
    pub(package) mod_chain: Vector<u32>,
    /// Instruction set `@arch` items are gated against: 0 x86_64, 1 aarch64, 2 wasm32, -1 unknown.
    /// Defaults to the host the compiler runs on; the driver overwrites it for `--arch=`.
    pub(package) arch: i32,
    /// The resolved CPU features of the build (`--target-feature`, `target-features`): the baseline of
    /// `arch` unless the driver sets them.
    pub(package) features: cf::CpuFeatureSet,
    /// The vector width in bits the planner prefers where AVX-512 is enabled: 256 (the default) or 512.
    pub(package) simd_width: u32,
    /// `--simd-dispatch` / `simd-dispatch`: `off`, or override of the x86-64 levels (comma-separated) each
    /// function with vector code gets a copy for, chosen at run time; empty: `x86-64-v2,x86-64-v3,x86-64-v4+`
    /// (`build::dispatch_for` sets `off` for a profile at opt-level 0 or 1).
    pub(package) simd_dispatch: String,
    /// The copies' feature sets: `simd_dispatch`'s levels beyond the build's, closed, by size (the
    /// load computes them); on arm64 Linux the target's run-time levels (`Target.run_time`: LSE and RCPC,
    /// then CSSC too) beyond the build's. Empty elsewhere and with `off`.
    pub(package) simd_levels: Vector<cf::CpuFeatureSet>,
    /// Per level of `simd_levels` from `Target.run_time`, the HWCAP and HWCAP2 bits that report it (two
    /// words a level, `Target.run_time_hwcap`); empty for levels the CPU detector reports.
    pub(package) simd_hwcap: Vector<u64>,
    /// The effective features of the `@target_feature` functions, joined (`check_feature_calls`): what
    /// some function of the program may plan with beyond `features`.
    pub(package) fn_union: cf::CpuFeatureSet,
    /// The backend table: every `@simd_impl` entry by key, then by feature count, the largest first
    /// (built once every module is typed; `emit::simd_plan` reads it).
    pub(package) simd_table: Vector<cf::SimdEntry>,
    /// The build makes a shared library: its code is position-independent.
    pub(package) pic: bool,
    /// The build's configuration (`bsys::build_cfg`): bit `k - BC_LOCKDEP` holds build constant
    /// `k`, except that the OVERFLOW_CHECKS bit is set where the profile wraps.
    pub(package) build_cfg: u32,
    /// The profile's `opt-level` (`bman::OPT_NONE` when it names none), and whether the objects carry debug
    /// information (`debug`).
    pub(package) opt: i32,
    pub(package) debug_info: bool,
    /// The code-generation flags (`bman::CG_*`) the profile sets and clears, and the set the build runs
    /// with (`bman::cg_effective`; set by `driver::emit::run_package`).
    pub(package) cg_on: u64,
    pub(package) cg_off: u64,
    pub(package) cg: u64,
    /// `--sysroot`: the target's C library tree (headers and libraries); empty: discovered.
    pub(package) sysroot: String,
    /// The settings the build-constant module spells and the early prune decides by: a `--test`
    /// build (TEST), the profile name (PROFILE; empty is `debug`), and the profile names a PROFILE
    /// comparison may name (empty: unchecked). The driver sets them before the platform filter.
    pub(package) test_build: bool,
    pub(package) profile: String,
    pub(package) profiles: Vector<String>,
    /// The build-constant module (`__std::build`), -1 until the platform filter adds it; the
    /// target platform it spells.
    pub(package) build_module: i32,
    pub(package) build_target: i32,
    /// The runtime every program links (`std::rt::base`, loaded with the vector backend); -1 when the
    /// package has no std directory.
    pub(package) rt_module: i32,
    /// The test runner a `--test` build links (`std::rt::test`, loaded with the runtime); -1 in any
    /// other build.
    pub(package) rt_test: i32,
    /// The block counts' writer a `-fblock-counts` build links (`std::rt::counts`, loaded with the
    /// runtime); -1 in any other build.
    pub(package) rt_counts: i32,
    /// The branch-hint verifier a `-fbranch-hint-check` build links (`std::rt::branch_hints`, loaded with
    /// the runtime); -1 in any other build.
    pub(package) rt_branch_hints: i32,
    /// The statistical sampler a `-fsample-profile` build links (`std::rt::sampler`, loaded with the
    /// runtime); -1 in any other build.
    pub(package) rt_sampler: i32,
    /// The C library of a wasm build (`std::rt::libc` and `std::rt::libm`, loaded with the runtime): wasm
    /// has no system C library, and these call WASI directly; -1 for any other target.
    pub(package) rt_libc: i32,
    /// `std::rt::builtins`: the compiler-rt routines the native backends call, for a target whose C library
    /// lacks them (all but Apple's); -1 when not loaded.
    pub(package) rt_builtins: i32,
    pub(package) rt_libm: i32,
    /// The traps of the native backends' vector code (`std::rt::lanes`), loaded with a vector; -1 else.
    pub(package) rt_lanes: i32,
    /// The borrow pass checks the std prelude's bodies only where the build reaches them (`bc_lazy`):
    /// set by a build that emits, never by a lint.
    pub(package) lazy_std: bool,
    /// Per-module override for `SC_PROVE_FULL_STD=<std::...>`: true entries force a prelude module
    /// non-lazy so full-module proof records can be generated for a subset of `std` modules.
    pub(package) full_std_mask: Vector<bool>,
    /// The module the package was loaded from, whose top-level `main` is the program entry; -1 when
    /// the package has none (a batch lint, whose listed files `lint_set` marks as roots instead).
    pub(package) root: i32,
    /// The user's root module: 0 when the root loads first, the first module after the prelude in a
    /// prelude-first build (`load_user`).
    pub(package) root_module: u32,
    /// The `--bootstrap-tags` flag the ASTs were loaded under: gating changes item sets while
    /// leaving sources identical, so build caches keyed on sources must include it.
    pub(package) bootstrap: bool,
    pub(package) root_dir: String, // source root: the directory of the root file; imports resolve relative to it
    pub(package) gen_root: String, // where codegen writes the emitted C tree: <build dir>/raw, set by the driver
    pub(package) prove_dir: String, // the proof records every build tree shares: <cache base>/.prove; empty without a cache
    pub(package) obj_dir: String, // shared native objects: <cache base>/.obj; empty without a cache
    pub(package) unit_files: u64, // the `.c` and `.o` files the emission left under gen_root (`run_package`), for the emit stamp
    pub(package) std_root: String, // second import search root (parent of std/); empty = none
    /// The project's manifest sets `std_internals = true`: its files see std's `pub(package)` items.
    pub(package) std_internals: bool,
    /// The build emits the manifest's `[lib]` target: the project's exported functions are its API, so
    /// each is emitted whether or not the library calls it (`reach_roots`).
    pub(package) lib_build: bool,
    /// The library target sets `[lib] exports = "c"`: only `@export` symbols form its ABI, enabling
    /// closed-world internalization, dead-function pruning, table trimming, and IPRA.
    pub(package) lib_exports_c: bool,
    /// The modules' syntax and source text are gone (`release_syntax`).
    pub(package) syntax_released: bool,
    /// The `vendor/<name>` packages in load order: `Module.pkg` is `PKG_VENDOR` plus the index.
    pub(package) vendors: Vector<String>,
    /// Per vendored package, its own `build.toml` sets `std_internals = true`.
    pub(package) vendor_std: Vector<bool>,
    /// Packages forbidden from containing trusted code (`no-trusted-code` in build.toml / `--no-trusted-code`).
    pub(package) no_trusted_code: Vector<String>,
    /// Per-package forbidden OS/FFI capabilities (`<pkg>=cap1,cap2,...`).
    pub(package) forbid_capabilities: Vector<String>,
    pub(package) alt_root: String, // optional search root between the project root and std (manifest src/ dir)
    pub(package) ok: bool, // false if any read/parse/cycle error was reported during loading
    /// The load errors, as diagnostics of the modules that import (`LoadError`).
    pub(package) load_errors: Vector<LoadError>,
    /// Builtins as nominal types: a synthetic decl per builtin is injected into the `core` prelude module so
    /// `extend i32 { .. }` resolves and dispatches like any other type. `core_seeded` gates it.
    pub(package) core_module: ModuleId,
    pub(package) core_seeded: bool,
    pub(package) builtin_decls: [NodeId; BT_COUNT_N],
    /// Demand-driven method emission: method_used[module][node] set for every method referenced during
    /// type-checking. Ragged: outer grown to module count, each inner grown to cover the node id.
    pub(package) method_used: Vector<Vector<bool>>,
    /// Coroutine-reachability for preemption safepoints: 0 = uncomputed (emit everywhere),
    /// 1 = computed (only bodies inside co_spans need safepoints). co_spans[m] holds start<<32|end
    /// body spans, in marking order, of the functions and closures a coroutine can execute
    /// (`reach_solve`); everything else can never starve a worker, so its loops need no safepoint tick.
    pub(package) co_state: u8,
    pub(package) co_spans: Vector<Vector<u64>>,
    /// Per module: the decl spans of `co_spans` in std whose bodies run user code only through bound
    /// dispatch, so an instance ticks only when it binds a type that can reach user code (`co_inst_on`).
    pub(package) co_inst: Vector<Vector<u64>>,
    /// The fn values `reach_solve` found (module << 32 | decl node): every closure but a coroutine
    /// entry's, every function named as a value outside std::parallel. The cancellation half reads them
    /// for `cancel_fnv`.
    pub(package) co_fnv: Vector<u64>,
    /// Cancellation-edge reachability: 0 = uncomputed (no cancellation checks anywhere), 1 =
    /// computed. cancel_marks[m] holds start<<32|end DECL spans of the functions and closures whose
    /// bodies can reach `runtime::cancel_accept`; a call to one of these from a task-reachable
    /// body is followed by a compiled cancellation check with a cleanup edge.
    pub(package) cancel_state: u8,
    pub(package) cancel_marks: Vector<Set<u64>>,
    /// Can a call to a fn value nothing pins reach `runtime::cancel_accept` (some fn value of
    /// `co_fnv` can)? Then such a call in a task-reachable body carries a cancellation check too.
    pub(package) cancel_fnv: bool,
    /// Per-(arity, returns_non_void) bitmask of fn values in `co_fnv` that can reach
    /// `runtime::cancel_accept`: bit `k` (0..30) = arity `k` void return, bit `32 + k` = arity `k`
    /// non-void return (`~0u64` if variadic or arity >= 31).
    pub(package) cancel_fnv_mask: u64,
    /// Does any non-std module request cancellation (runtime::request_cancel, runtime::try_shutdown,
    /// or anything in std::parallel::task)? Combined loop safepoints are emitted only then: a
    /// program that never cancels pays no per-loop ladder, and its shutdown reports a spinning task
    /// as unresponsive instead of reclaiming it.
    pub(package) cancel_used: bool,
    /// Methods resolved with NO receiver in hand: the format helpers the print lowering reaches for,
    /// and anything else the compiler names by decl alone. Nothing says which instance wants them, so
    /// every instance does: (module << 32 | node), exempt from the per-instance demand test.
    pub(package) always_methods: Set<u64>,
    /// The Core IR constant interpreter (a *mut ir::interp::Interp, kept opaque here to avoid a type
    /// cycle); owned by the driver, created after load, set before type-checking. Null in library use.
    pub(package) cir: *mut void,
    /// The parallel type check's module write locks are on (`Ast::wl_sem`): the engine lock's
    /// holder (`wl_eng`, its task token) takes a module's lock in `module_ast_const`, and drops the
    /// locks it took (`wl_got`) with the engine lock (`wl_eng_end`).
    pub(package) wl_on: bool,
    pub(package) wl_eng: UnsafeCell<usize>,
    pub(package) wl_got: UnsafeCell<Vector<u32>>,
    pub(package) wl_slot_tok: Vector<atm::Atomic<usize>>,
    pub(package) wl_slot_mid: UnsafeCell<Vector<i64>>,
    /// The emission's inline-candidate store (`ir::inline::InlineStore`), set for the emission's
    /// lifetime by `cemit_package`; null outside it.
    pub(package) inl_store: *const void,
    /// The emission's capture summary (`ir::capture::CaptureStore`): which `&mut` parameters a call may let
    /// outlive it, set for the emission's lifetime by `cemit_package`; null outside it.
    pub(package) cap_store: *const void,
    /// The functions with a body in the body arena or past the declarations that an evaluation whose
    /// result reaches the code ran (the type check's and the emission's constants:
    /// `ir::interp::Interp.reads`), as `site << 48 | module << 32 | node`, each once per site: the module
    /// whose code or declarations the value reaches (`Interp::read_site`), `CE_SITE_NONE` when unknown.
    /// The per-TU cache and the proof record keep them with their text, by site. A read while a constant
    /// item's value computes is not here: the value is (`ce_vals`); nor one for a node inside a function's
    /// body (`ce_breads`).
    pub(package) ce_reads: UnsafeCell<Vector<u64>>,
    /// The reads (`ce_reads`) of the evaluations of nodes inside a function's body, whose values reach that
    /// function's code alone, as pairs of the function's `module << 32 | node` and the read function's,
    /// each pair once.
    pub(package) ce_breads: UnsafeCell<Vector<u64>>,
    /// Each constant item value an evaluation computed, as pairs of its `module << 32 | node` and the
    /// value's hash (`Interp::val_hash`), one per computation (`tuc::ce_sites` counts a pair once).
    pub(package) ce_vals: UnsafeCell<Vector<u64>>,
    /// The hash of the bounds checks the prover proved in each kept body, by its function's `module << 32
    /// | node` (`prove_cached`): they shape the function's code and its inlined copies'.
    pub(package) prove_fd: Map<u64, u64>,
    /// The items of the extern blocks whose header is scoped, as `module << 32 | node`
    /// (`scope_extern_items`); empty outside an emission.
    pub(package) xscoped: Set<u64>,
    /// The values of the integer constants of extern blocks with a header, as `module << 32 | node`, that a
    /// native build reads from the headers (`driver::emit::native_header_facts`); empty otherwise.
    pub(package) extern_ints: Map<u64, i64>,
    /// The C symbols of the `extern` objects the other constants of those blocks name, as `extern_ints`.
    pub(package) extern_objs: Map<u64, String>,
    /// The functions of extern blocks that only a C compile defines, as `module << 32 | node`, in a native
    /// build: the instruction set's intrinsics (`Isa.intrinsics`) and a header's `static` functions. Empty
    /// otherwise.
    pub(package) c_fns: Set<u64>,
    /// The scalar class (`bindgen::SC_*`) of the opaque `@layout` types of extern blocks with a header, as
    /// `module << 32 | node`, in a native build: what the calling conventions pass them as.
    pub(package) opaque_cls: Map<u64, u8>,
    /// The structs and enums C code reads, as `module << 32 | node`: those an extern function's or an
    /// `@export` function's signature reaches by value or through a pointer (`driver::emit::mark_c_shaped`),
    /// and those a pointer argument of an `extern "C"` call reaches (`c_reads`,
    /// `driver::emit::mark_c_reads`; no payload-less enum). Their
    /// fields keep the declared order (`layout::Svc::ordered_prefix`), and a payload-less enum among them is
    /// the C enum (`layout::bare_int`).
    pub(package) c_shaped: Set<u64>,
    /// The declarations the typechecker saw an `extern "C"` call reach through a pointer argument,
    /// as `module << 32 | node` (`TypeChecker::tc_c_arg`), until the end of the typecheck stage adds them
    /// to `c_shaped`.
    pub(package) c_reads: Vector<u64>,
    /// The layout of those of class `bindgen::SC_REC`: `<size> <align>`, then its leaves (`bindgen::c_layout`).
    pub(package) opaque_lay: Map<u64, String>,
    /// The C header files those facts were read from (`extern_ints`, `extern_objs`, `c_fns`, `opaque_cls`): inputs of the
    /// emission.
    pub(package) header_files: Vector<String>,
    /// Per module, the offsets where its source's lines start, for the locations of LIR and the per-TU
    /// cache's keys (`driver::emit::lir_lines`); filled before the emission.
    pub(package) lines: Vector<Vector<u32>>,
    /// Whether the build writes native objects for its modules (a build whose link takes objects); set by
    /// `driver::emit::run_package`.
    pub(package) native: bool,
    /// Whether the LIR bodies go through the optimizer (`lir::opt`): an `opt-level` past 0, or SC_LIR_OPT
    /// is 1; set by `driver::emit::run_package`.
    pub(package) lir_opt: bool,
    /// `--opt-report[=PATH]` output path (`""` = off, `"-"` = stderr).
    pub(package) opt_report: String,
    /// `--layout-report[=PATH]` output path (`""` = off, `"-"` = stderr).
    pub(package) layout_report: String,
    /// `--emit-dts[=PATH]` TypeScript declaration output path (`""` = off, `"-"` = stdout).
    pub(package) dts_out: String,
    /// Live report sink while `cemit_package` and `lir_stage` run; null when off.
    pub(package) opt_rep: *const optr::Report,
    /// Compiler-stage parallelism: worker count for the parallel frontiers (0/1 = serial). Set by
    /// the driver from --jobs before run_package; the parallel cc window reads its own copy.
    pub(package) jobs: u32,
    /// The item schedule index: the readiness states, the component graph the item scheduler
    /// runs, and the visibility rule the constant engine and the checker read (`graph::items`).
    /// Parallel checkers write disjoint items.
    pub(package) sched: ItemSched,
    /// The output shard policy (build.toml `[shards]` / `[instance-shards]`): modules absent
    /// from it emit one TU and one instance shard.
    pub(package) shard_rules: Vector<ShardRule>,
    /// The package type table: every published type, one final id each (`Ast::intern_type_i`).
    /// Boxed so the module Asts can hold its address while the package moves. `bind_types` puts
    /// the modules under it; until then (the LSP, standalone checks) they keep module-local pools.
    // In a cell: the instance graph adds types through the shared package (`InstGraph::g`).
    pub(package) tt: Box<UnsafeCell<TypePool>>,
    /// The map of the last `publish_types`: per module, provisional pool index to final type id.
    /// Read through `map_type`.
    pub(package) pub_map: Vector<Vector<TypeId>>,
    pub(package) publications: u32, // batches published so far
    /// Per final id: the publication class that numbered it (0 signature-reachable, 1 body-only of
    /// the first batch, 2 a later batch, 3 interned by the instance graph between checkpoints); the
    /// seeds carry 0.
    pub(package) tt_class: Vector<u8>,
    /// Cross-module reference bitset: mod_refs[from*mod_refs_w + to/64] bit (to%64) is set iff module `from`
    /// has any resolution into module `to`, in either arena. The borrow stage fills it once
    /// (`mod_refs_row` per module), while every body is live and after the last resolution write (type check); from
    /// then on module_imports is an O(1) query whose answer does not depend on which modules have
    /// released their bodies. `mod_refs_ready` gates it (module_imports falls back to the linear scan
    /// on the paths that never build it).
    pub(package) mod_refs: Vector<u64>,
    pub(package) mod_refs_w: usize,
    pub(package) mod_refs_ready: bool,
    /// The package declaration index: symbols, ItemMeta records, per-module name maps,
    /// import adjacency, and SCCs. Built once on first use after loading
    /// (top-level decl names and imports are parse-final); `ensure_index` rebuilds it when a module
    /// is appended later (the LSP's batch load). `lookup`/`glob_lookup`/`prelude_lookup` and the
    /// import-closure cache are adapters over it. A cell: the lookups build it through a shared `&`
    /// (`idx` reads it).
    index: UnsafeCell<PkgIndex>,
    /// Per-module transitive import closure: clo_lists[mid] = [mid, BFS over its imports...],
    /// built lazily on first glob_lookup into `mid` (imports are load-final). Replaces glob_lookup's
    /// per-call seen/queue vectors and per-import path re-joins with a flat cached walk. Cells, as
    /// `index`.
    clo_lists: UnsafeCell<Vector<Vector<ModuleId>>>,
    clo_built: UnsafeCell<Vector<bool>>,
    /// Recycled token vector: each module's lexer adopts it (capacity kept), the parser hands it back.
    /// The batch driver frees it once the load is done.
    pub(package) tok_scratch: Vector<tok::Token>,
    /// Import-resolution directory cache: each candidate search directory is scanned once (opendir/
    /// readdir) and its entry names cached, so resolve_import_file answers "does <dir>/<file> exist?" from
    /// memory instead of an fopen probe per candidate. Scales: a directory with N modules imported M times
    /// costs 1 scan, not M*<up to 3> fopens. A listing MISS still falls back to fopen (byte-identical vs the
    /// old path_exists even under case-insensitive filesystems).
    pub(package) dir_cache: DirCache,
    /// The user closure `adopt_user` took from a `UserSpec`, which `load_user` replays.
    spec: PUnits,
    pub(package) lint_warnings: u32, // total lint warnings across modules (the `lint` subcommand exits 1 when > 0)
    /// Batch-lint module mask (`super-c lint` over many files sharing ONE package): when non-empty,
    /// the lint passes report exactly the modules set here instead of the only_mod/prelude filter.
    pub(package) lint_set: Vector<bool>,
    /// Binary-project lint (`pub` earns nothing in a program nobody links against): when true, public
    /// functions join the unused-item candidates instead of rooting the reachability graph. Set only
    /// for whole-program lints of manifests without a [lib] target (and for script builds).
    pub(package) lint_pub: bool,
    /// `lint --proofs`: the lint runs the prover over its modules and reports the proofs that cost the
    /// most and their causes (`prove::check_kept`).
    pub(package) lint_proofs: bool,
    /// What the proofs `lint --proofs` ran measured (`prove::check_kept`).
    pub(package) proof_lint: ProofLint,
    /// A probe of the rewrites of one function by `lint --proofs` (`proof_hints` in main), when not
    /// empty: the prover proves only the function that holds offset `proof_only[0]` (a call the rewrites
    /// put) and the functions at the other offsets (the lemmas they add); the rest of the file is as it
    /// was.
    pub(package) proof_only: Vector<u32>,
    /// Such a probe's solver steps, when not 0, past which a prover stops: the rewrite cannot win.
    pub(package) proof_cap: u64,
    /// build.toml's `prove-steps`: the blocks, chain blocks and solver steps the proof of one body outside
    /// std may spend; 0 = the prover's default (`prove::solver::STEP_BUDGET`). Part of the proof record's
    /// key of each module outside std.
    pub(package) prove_steps: u32,
    /// A compile asked for its program's LIR (an API client's): emission lowers every body to LIR, as under
    /// `SC_LIR=1`, and leaves the checked package's text form here. Null otherwise.
    pub(package) lir_out: *mut String,
    /// An analysis that keeps the body syntax of every module outside std and `ffi/` between rounds (an API
    /// session's), where the language server keeps only its open documents'.
    pub(package) keep_bodies: bool,
    /// In-memory source overlays (the LSP's open editor buffers): a module whose file resolves to
    /// overlay_files[i] loads overlay_texts[i] instead of the on-disk bytes. Parallel vectors, canonical
    /// (realpath'd) absolute paths preferred: overlay_index falls back to a raw compare for files not on
    /// disk yet. Empty outside the LSP.
    pub(package) overlay_files: Vector<String>,
    pub(package) overlay_texts: Vector<String>,
    /// SC_ITEM_STATS (`graph::items`): per-item costs and dynamic evaluation edges recorded by
    /// the serial pipeline for the item-schedule measurement. `icost_on` gates every record;
    /// `icost_tc` holds one (module << 32 | item node, ns) pair per checked item, `icost_bc` one
    /// per borrow-checked body (owner node), `icost_mod` two per module (seed ns, panics ns),
    /// `ctfe_edges` (caller key, callee key) pairs for every body the engine lowered from
    /// syntax while `cur_item` was checking.
    pub(package) icost_on: bool,
    pub(package) icost_tc: Vector<u64>,
    pub(package) icost_rs: UnsafeCell<Vector<u64>>, // per resolved item (module << 32 | item node, ns)
    pub(package) icost_bc: Vector<u64>,
    pub(package) icost_lw: Vector<u64>, // per body lowered to Core IR (owner key, ns)
    pub(package) icost_mod: Vector<u64>,
    pub(package) ctfe_edges: UnsafeCell<Vector<u64>>,
    /// LSP: modules whose body syntax the constant engine read in some analysis round (a fold's
    /// or a `const fn` scan's callee); their bodies stay live when their documents are closed, so
    /// the next round needs no parse-back. Indexed by module; shorter than the module table means
    /// "not held".
    pub(package) body_hold: Vector<bool>,
    /// LSP: per module, the references its items made to declarations of other items when its
    /// last analysis finished (`RefEdge`, ascending by key): what an edit's dependents and a
    /// reference scan read about a module whose bodies are released. Indexed by module; shorter
    /// than the module table means "unrecorded".
    pub(package) def_refs: Vector<Vector<RefEdge>>,
    /// LSP: per module, the post-typecheck item edges of its last analysis
    /// (`graph::items::module_edges`), keyed by declaration nodes so they survive a rebuild of the
    /// item index: `key` names the target item (`module << 32 | node`), `owner` the declaration
    /// node of the module's item that names it. The unused-item lint reads them while the module's
    /// bodies are released. Indexed by module; shorter than the module table means "unrecorded".
    pub(package) item_edges: Vector<Vector<RefEdge>>,
    /// LSP: per module, the bodies of closed files are released; their source text may also be
    /// dropped from RAM (`Package::release_source`) and re-read lazily on demand via `source_of` /
    /// `hydrate_source`, verified against `Module.src_id`.
    pub(package) src_released: Vector<bool>,
    pub(package) src_cache: UnsafeCell<SourceCache>,
    /// LSP: true once one-shot small-buffer slab compaction (`lsp::analysis::repack_closed`) has
    /// evacuated surviving closed-module allocations out of abandoned worker slabs.
    pub(package) lsp_packed: bool,
    /// LSP: per module, the borrow check an analysis still owes it (the module was analyzed again
    /// and its borrow records are not current). Its body syntax stays live until the check ran.
    pub(package) bc_pending: Vector<bool>,
    /// LSP: per module, the proofs its last borrow check did not finish: the module had no editor
    /// buffer, or a request stopped them. An open module's run again: from `prove_resume` when it holds
    /// them, else with a new borrow check.
    pub(package) prove_owed: Vector<bool>,
    /// LSP: the proofs of an open module that a request stopped between two bodies.
    pub(package) prove_resume: ProveResume,
    /// LSP: the bodies the proofs of the open modules read besides their own, as their lowering left them
    /// (`lsp::analysis::prove_reach`); a module's go once it is analyzed again.
    pub(package) prove_cache: irl::Keep,
    /// LSP: the unbounded-recursion summaries of the borrow-checked modules, per module from its last
    /// borrow round (`ir::recursion::Summaries`).
    pub(package) recur: recur::Summaries,
    /// LSP: per module, its reachability scan from its last analysis (`co_scan`; empty when the
    /// coroutine runtime is not loaded or the module was not typed), and whether one changed since
    /// the last `reach_solve` over them.
    pub(package) reach_scans: Vector<ReachScan>,
    pub(package) reach_scanned: bool,
    pub(package) reach_stale: bool,
    /// LSP: the reachability the last solve over `reach_scans` gave (`driver::tuc::reach_fold`).
    pub(package) reach_key: u64,
    /// LSP: the constant engine budgets of the build the analysis stands for (build.toml's
    /// `const-eval-steps` and `const-eval-memory`); 0 = the engine default.
    pub(package) ce_steps: u32,
    pub(package) ce_mem: u64,
    /// What the checked prelude stage left for the second one (`driver::emit::check_prelude`).
    pub(package) carry: PreludeCarry,
    /// Generative struct desugar tables (`typechecker::gen_struct::desugar_package`): empty unless
    /// the package uses at least one struct with `inline for` fields.
    pub(package) has_gen_syntax: bool,
    /// `gen_ty_map`: concrete `TYPE_INSTANCE` -> synthesized concrete `TYPE_STRUCT`.
    pub(package) gen_ty_map: Map<TypeId, TypeId>,
    /// `gen_fn_map`: concrete `(ext_mod, ext_fn, inst_ty)` -> synthesized concrete method `DefId`.
    pub(package) gen_fn_map: Vector<GenFnEntry>,
    pub(package) gen_fn_idx: Map<u64, u32>,
    /// Abstract `extend` blocks targeting a generative struct (key `module << 32 | node`): skipped
    /// by borrowck/lint/emission because their demanded concrete copies are synthesized per instance.
    pub(package) gen_tmpl_exts: Set<u64>,
    /// Synthesized concrete structs and `extend` blocks emitted by `gen_struct::desugar_package`
    /// (key `module << 32 | node`): skipped by report-only unused/const-suggest lints.
    pub(package) gen_synth_items: Set<u64>,
}

/// Transient per-request cache of lazily re-read closed-module sources (`Package::source_of`):
/// boxed strings keep stable addresses across append-only reads within one LSP request and are
/// dropped between requests (`Package::clear_src_cache`).
pub(package) struct SourceCache {
    pub(package) mods: Vector<u32>,
    pub(package) texts: Vector<Box<String>>,
}

/// One synthesized concrete method entry for a generative struct (`Package.gen_fn_map`).
@derive(Copy)
pub(package) struct GenFnEntry {
    pub(package) ext_mod: ModuleId,
    pub(package) ext_fn: NodeId,
    pub(package) inst_ty: TypeId,
    pub(package) synth: DefId,
}

/// The prelude stage's results the second stage's item schedule starts from: the prelude items'
/// resolution edges and post-typecheck edges (`graph::items` raw edges), and their readiness
/// states, result-attributability verdicts and dynamic evaluation edges. `items` 0: no prelude
/// stage ran (the one-stage pipeline).
@derive(Persist)
pub(package) struct PreludeCarry {
    pub(package) items: u32,
    /// The package runs the prelude stage: its analysis keeps its raw edges here.
    pub(package) keep: bool,
    pub(package) rs_edges: Vector<u64>,
    pub(package) tc_edges: Vector<u64>,
    pub(package) state: Vector<u8>,
    pub(package) ret_attr: Vector<u8>,
    pub(package) dyn_edges: Set<u64>,
    /// Cached prelude proof-key metadata (populated in `check_prelude`, verified by `prove_mh`
    /// before reuse in `prove_cached`).
    pub(package) prove_mh: Vector<u64>,
    pub(package) prove_nonfn: Vector<u64>,
    pub(package) prove_shell_h: Vector<u64>,
    pub(package) prove_shells: Vector<u64>,
    pub(package) prove_sym_off: Vector<u32>,
    pub(package) prove_sym_len: Vector<u32>,
    pub(package) prove_sids: Vector<u64>,
}

extend ItemMeta as PlainPersist {}
extend ItemSig as PlainPersist {}
extend LookupHit as PlainPersist {}

/// One recorded reference (`Package.def_refs`): the declaration named (`module << 32 | node`)
/// and the declaration node of the item whose nodes name it (`REF_MODULE_WIDE` for a node no
/// item's ranges hold: a desugar appended past them), with `REF_BODY_EDGE` set when the naming
/// node sits in the body arena (a call or a use inside a releasable body) rather than in a
/// signature, a type, a constant or a body the module arena holds.
pub(package) struct RefEdge {
    pub(package) key: u64,
    pub(package) owner: u32,
}

pub(package) const REF_MODULE_WIDE: u32 = 0x7FFFFFFF;
pub(package) const REF_BODY_EDGE: u32 = 0x80000000;

/// Parallel-table cache of directory listings for import resolution. `state[i]` is what `dir_listing`
/// gave for `dirs[i]`, `entries[i]` its sorted names; `heads` maps a directory hash to the newest index
/// with that hash, `next[i]` to the one before it (SYM_NONE ends the chain).
pub(package) struct DirCache {
    pub(package) dirs: Vector<String>,
    pub(package) entries: Vector<Vector<String>>,
    pub(package) state: Vector<u8>,
    pub(package) heads: Map<u64, u32>,
    pub(package) next: Vector<u32>,
}

/// The parse pipeline's result: an Ast plus whether lex/parse succeeded (mirrors the C `Ast*`/NULL return).
pub(package) struct ParseResult {
    pub(package) ast: Ast,
    pub(package) ok: bool,
    pub(package) tokens: Vector<tok::Token>, // handed back for capacity recycling (Package.tok_scratch)
}

/// A module-qualified declaration hit: the decl's NodeId within module `mid`. `node == NODE_NONE` means miss.
pub(package) struct LookupHit {
    pub(package) node: NodeId,
    pub(package) mid: ModuleId,
}

/// Dense index into PkgIndex.items; assigned in module order then source order, never from hash order.
pub(package) type ItemId = u32;
pub(package) const ITEM_NONE: ItemId = 0xFFFFFFFF;
/// The site of an evaluator read (`Package.ce_reads`) whose module is not known: a change of it misses
/// every module.
pub(package) const CE_SITE_NONE: u32 = 0xFFFF;

/// Dense insertion-order id into the package symbol interner.
pub(package) type SymbolId = u32;
pub(package) const SYM_NONE: SymbolId = 0xFFFFFFFF;

/// Item classification in the package declaration index. Append-only: later phases key on the tags.
pub(package) enum ItemKind {
    IK_FUNCTION,
    IK_STRUCT, // struct or union (`is_union` stays on the node)
    IK_ENUM,
    IK_TYPE_ALIAS,
    IK_INTERFACE,
    IK_CONST,
    IK_EXTEND, // associated-item owner; unnamed
    IK_METHOD, // fn inside an extend
    IK_ASSOC_CONST, // const inside an extend
}

/// One record per top-level or associated declaration. `node` is the declaration NodeId:
/// DefId{module, node} identity and C mangling key off it. Signatures and attributes stay
/// reachable through the node (the Ast side tables are their owner). Fields are ordered widest first,
/// so the record is 28 bytes with no interior padding.
pub(package) struct ItemMeta {
    pub(package) node: NodeId,
    pub(package) owner: ItemId, // enclosing IK_EXTEND for methods/assoc consts; ITEM_NONE at top level
    pub(package) name: SymbolId, // SYM_NONE for unnamed declarations (extends)
    pub(package) start: u32, // name span in the module source (the whole-decl span start for unnamed items)
    pub(package) len: u32,
    pub(package) module: ModuleId,
    pub(package) kind: u8, // ItemKind
    pub(package) vis: u8, // VIS_*
    pub(package) is_type: bool, // occupies the type namespace in name lookup
}

static_assert(sizeof(ItemMeta) == 28, "ItemMeta must stay 28 bytes");

/// Package symbol interner: identifier bytes -> dense insertion-order SymbolId. The hash map only
/// FINDS an entry, identity is the dense `names` vector; same-hash names chain through `chain` and
/// every probe is verified byte-exact, so a 64-bit collision degrades to a short walk, never a wrong
/// answer. Built in deterministic module and source order by build_index.
@derive(Persist)
pub(package) struct SymTab {
    pub(package) names: Vector<String>,
    pub(package) index: Map<u64, u32>, // fnv(name) -> first SymbolId with that hash
    pub(package) chain: Vector<u32>, // SymbolId -> next same-hash SymbolId; SYM_NONE ends the walk
}

/// One function item's signature record: `start` indexes PkgIndex.sig_types, which holds the `np`
/// param types then the `nr` return types (owner-pool TypeIds). `generic` marks a generic function,
/// whose signature types mention its own parameters and substitute per instantiation.
pub(package) struct ItemSig {
    pub(package) start: u32,
    pub(package) np: u16,
    pub(package) nr: u16,
    pub(package) generic: bool,
}

/// Runtime shims the sugar lowering (hir::lower) seeds call resolutions to: free FUNCTIONS in fixed
/// std modules, so they resolve by (module path, name) rather than through the prelude scan. Resolved
/// once per index build; an entry whose module is not loaded stays NODE_NONE and the lowering leaves
/// its marker untouched (the demand-loading of these modules is keyed on the keyword's use).
pub(package) enum SugarItem {
    SI_SUBMIT, // `launch`
    SI_PAR_RANGE, // `parallel for`
    SI_SEL_NEW,
    SI_SEL_ARM_RECV,
    SI_SEL_ARM_SEND,
    SI_SEL_WAIT,
    SI_SEL_WAIT_TIMEOUT,
    SI_SEL_POLL,
    SI_SEL_WON,
    SI_SEL_RECV,
    SI_SEL_SEND,
    SI_CANCEL_PROBE, // the compiled cancellation-edge probe
    SI_CANCEL_LBEGIN, // ladder open: cleanup masked
    SI_CANCEL_LEND, // ladder close: hand the edge to the caller
    SI_CANCEL_MENTER, // a destructor's masked region: open
    SI_CANCEL_MEXIT, // a destructor's masked region: close
    SI_DISJOINT_WRITE, // `parallel for` disjoint-write buffer wrap
    SI_DISJOINT_PTR_AT, // `parallel for` bounds-checked disjoint element ptr
    SI_DISTINCT_AT, // `parallel for` `Distinct<usize>` index check
    SI_DISJOINT_RANGE_AT, // `parallel for` `DisjointRanges<usize>` range check
    SI_COUNT,
}

const SI_COUNT_N: usize = SugarItem::SI_COUNT as usize;

// (module path, function name) per SugarItem, indexed by the enum value.
const SI_MODULES: [str<'static>; SI_COUNT_N] = [
    "std::parallel::runtime",
    "std::parallel::data",
    "std::parallel::selector",
    "std::parallel::selector",
    "std::parallel::selector",
    "std::parallel::selector",
    "std::parallel::selector",
    "std::parallel::selector",
    "std::parallel::selector",
    "std::parallel::selector",
    "std::parallel::selector",
    "std::parallel::runtime",
    "std::parallel::runtime",
    "std::parallel::runtime",
    "std::parallel::runtime",
    "std::parallel::runtime",
    "std::parallel::disjoint",
    "std::parallel::disjoint",
    "std::parallel::disjoint",
    "std::parallel::disjoint",
];
const SI_NAMES: [str<'static>; SI_COUNT_N] = [
    "submit",
    "range",
    "sugar_new",
    "sugar_arm_recv",
    "sugar_arm_send",
    "sugar_wait",
    "sugar_wait_timeout",
    "sugar_poll",
    "sugar_won",
    "sugar_recv",
    "sugar_send",
    "cancel_probe",
    "cancel_ladder_begin",
    "cancel_ladder_end",
    "cancel_mask_enter",
    "cancel_mask_exit",
    "sugar_write_buf",
    "sugar_ptr_at",
    "sugar_distinct_at",
    "sugar_range_at",
];

/// The package declaration index: the immutable package interface built once after every module has
/// parsed (and rebuilt if a module is appended, e.g. the LSP's batch load). Owns the symbol table,
/// one ItemMeta per declaration (module order, source order), per-module name maps for O(1) lookup,
/// the resolved direct-import adjacency, and its strongly connected components.
@derive(Persist)
pub(package) struct PkgIndex {
    pub(package) syms: SymTab,
    pub(package) items: Vector<ItemMeta>,
    pub(package) mod_items: Vector<u32>, // modules+1 offsets into `items`
    pub(package) name_maps: Vector<Map<u64, u32>>, // per module: sym*4 + is_type*2 + exported -> ItemId, first wins
    pub(package) globs: Vector<ModuleId>, // the modules each module glob-imports, declaration order, per-module dedup
    pub(package) mod_globs: Vector<u32>, // modules+1 offsets into `globs`
    pub(package) imports: Vector<ModuleId>, // resolved direct imports, declaration order, per-module dedup
    pub(package) mod_imports: Vector<u32>, // modules+1 offsets into `imports`
    pub(package) scc_of: Vector<u32>, // module -> import-graph SCC id (completion order; deterministic)
    pub(package) sugar_items: Vector<LookupHit>, // SugarItem -> std shim fn (node == NODE_NONE when absent)
    pub(package) pl_map: Map<u64, u64>, // sym*2 + want_type -> node << 32 | module: every exported top-level prelude name, the first prelude module wins (prelude_lookup)
    /// Every top-level prelude declaration's name, public or not: the prelude's bare C symbols.
    pub(package) pl_names: Set<SymbolId>,
    /// The name of every variant of a top-level enum: the resolver leaves a bare value name it does not
    /// find to the type checker only when it is one (a variant the expected type names, `Circle(r)`).
    pub(package) variant_names: Set<SymbolId>,
    /// The `pl_names` that begin longer prelude C symbols: a type's, an interface's or a generic
    /// function's (`String__new`, `Vector__i32`, `replace__u64`). `Mangler::prelude_stem` reads them.
    pub(package) pl_stems: Set<SymbolId>,
    /// With one program module besides the runtime, whose symbols take no module prefix: each of its
    /// top-level non-extern names that a top-level prelude declaration also has, so would spell the
    /// prelude's C symbol. The mangler escapes them (`Mangler::ident`). Empty with more user modules.
    pub(package) shadow: Set<SymbolId>,
    /// Per module: a std module that only prelude modules import, directly or through other such
    /// modules (`Package::prelude_dep`).
    pub(package) pl_dep: Vector<bool>,
    /// Function-item signatures as package metadata (see ensure_sigs): sig_of keys
    /// skey_mix(module << 32 | fn node) (MIXED: u64 maps hash by identity and structured keys
    /// cluster) to a `sigs` record whose types live in the `sig_types` CSR pool,
    /// params first then returns, as TypeIds in the OWNER module's pool. Filled once from the owners'
    /// typed facts after the whole package is checked; signature queries read this, not the syntax.
    pub(package) sigs: Vector<ItemSig>,
    pub(package) sig_types: Vector<TypeId>,
    pub(package) sig_of: Map<u64, u32>,
    pub(package) sigs_built: bool,
    pub(package) built_mods: u32, // module count at build time; a later module append invalidates the index
    /// Enum members: skey_mix(module << 32 | member node) -> enum node << 32 | member position.
    pub(package) variants: Map<u64, u64>,
    pub(package) exts: Vector<NodeId>, // top-level extend items, module order then item order
    pub(package) mod_exts: Vector<u32>, // modules+1 offsets into `exts`
    /// The conformances by interface (see ensure_sigs): module << 32 | extend node of every extend in
    /// `exts` whose interface path resolves, grouped by interface, each group in `exts` order.
    /// `conf_of` maps skey_mix(0, interface module << 32 | node) to its group, start << 32 | end.
    pub(package) confs: Vector<u64>,
    pub(package) conf_of: Map<u64, u64>,
}

extend SymTab {
    /// The SymbolId already interned for `name`, or SYM_NONE. Byte-exact.
    @always_inline
    pub(package) fn find(self: &Self, name: str) SymbolId {
        return switch self.index.get(&fnv(name)) {
            Some(h) => {
                let mut s = *h;
                while s != SYM_NONE && !self.names[s as usize].eq_str(name) {
                    s = self.chain[s as usize];
                }
                s
            },
            None => SYM_NONE,
        };
    }

    /// Intern `name`, returning its dense SymbolId (existing entries are found byte-exact).
    pub(package) fn intern(self: &mut Self, name: str) SymbolId {
        let h = fnv(name);
        let head = switch self.index.get(&h) {
            Some(v) => *v,
            None => SYM_NONE,
        };
        let mut s = head;
        while s != SYM_NONE && !self.names[s as usize].eq_str(name) {
            s = self.chain[s as usize];
        }
        if s != SYM_NONE {
            return s;
        }
        let id = self.names.len() as SymbolId;
        self.names.push(String::from_str(name));
        // New entry heads the (~always empty) same-hash chain.
        self.chain.push(head);
        self.index.insert(h, id);
        return id;
    }
}

// The function call `ni` (callee node `callee`) pins to: the checker's call record, else the callee's
// resolution, else a member callee's; NODE_NONE for a fn value or a dyn dispatch.
// Sort `key` ascending, `val` alongside, stably: one scan when the keys are in order already (node
// order is nearly source order), else a least-significant-digit radix sort, one counting pass of
// O(n + 256) per key byte that differs among the keys.
fn sort_spans(key: &mut Vector<u64>, val: &mut Vector<u32>) {
    let n = key.len();
    let mut sorted = true;
    let mut diff: u64 = 0;
    for i in 1..n {
        if key[i - 1] > key[i] {
            sorted = false;
        }
        diff = diff | key[i] ^ key[0];
    }
    if sorted {
        return;
    }
    let mut k2 = Vector::<u64>::new();
    let mut v2 = Vector::<u32>::new();
    k2.resize_default(n);
    v2.resize_default(n);
    let mut at = Array::<u32, 257>::new();
    for d in 0..8u64 {
        let sh = d * 8;
        if (diff >> sh & 0xFFu64) == 0 {
            continue;
        }
        for c in 0..257usize {
            at[c] = 0;
        }
        for i in 0..n {
            let b = (key[i] >> sh & 0xFFu64) as usize;
            at[b + 1] += 1;
        }
        for c in 0..256usize {
            at[c + 1] += at[c];
        }
        for i in 0..n {
            let b = (key[i] >> sh & 0xFFu64) as usize;
            k2.set(at[b] as usize, key[i]);
            v2.set(at[b] as usize, val[i]);
            at[b] += 1;
        }
        let kt = replace(key, k2);
        k2 = kt;
        let vt = replace(val, v2);
        v2 = vt;
    }
}

fn pin_callee(a: &Ast, ni: NodeId, callee: NodeId) DefId {
    switch a.call_info_of(ni) {
        Some(v) => {
            let t = DefId { module: (v >> 40) as ModuleId, node: (v >> 8 & 0xFFFFFFFFu64) as NodeId };
            if t.node != NODE_NONE {
                return t;
            }
        },
        _ => {},
    }
    let t = a.resolution_def(callee);
    if t.node == NODE_NONE && a.at_const(callee).kind == NodeKind::NODE_MEMBER {
        return a.resolution_def(a.at_const(callee).as_data.member.member);
    }
    return t;
}

// The coroutine entry APIs: calling one runs its entry argument (a parameter, by declaration index)
// on a fresh coroutine. Resolved by (module, extended type or "" for a free function, name). A call
// inside std::parallel is one of its own trampolines, covered by the seed at the public API.
const CO_ENTRY_N: usize = 4;
const CO_ENTRY_MOD: [str<'static>; CO_ENTRY_N] = [
    "std::parallel::runtime",
    "std::parallel::runtime",
    "std::parallel::runtime",
    "std::parallel::task",
];
const CO_ENTRY_TYPE: [str<'static>; CO_ENTRY_N] = ["", "", "", "TaskGroup"];
const CO_ENTRY_FN: [str<'static>; CO_ENTRY_N] = ["submit", "spawn_coroutine", "spawn_coroutine_env", "spawn"];
const CO_ENTRY_PARAM: [u32; CO_ENTRY_N] = [0, 0, 0, 1];

// A declaration index or record target that names none.
const CO_NONE: u32 = 0xFFFFFFFFu32;
// The record target of a call to a fn value that nothing pins: every fn value may run.
const CO_ESC: u32 = 0xFFFFFFFEu32;
// A record without a call site whose arguments to check.
const CO_NO_SITE: u64 = 0xFFFFFFFFFFFFFFFFu64;

// The name of function `n`, as written.
const fn fn_name<'s>(a: &Ast, src: str<'s>, n: NodeId) str<'s> {
    let sp = a.at_const(a.ext_name(n)).as_data.name.text;
    return src.slice(sp.start as usize, sp.end as usize);
}

// The node an argument or callee names a declaration through: `&x`, `move x` and `unsafe x` name
// what `x` names, a turbofish what its expression names, and a path what its last segment names.
fn named_node(a: &Ast, n0: NodeId) NodeId {
    let mut n = n0;
    loop {
        let nd = a.at_const(n);
        if nd.kind == NodeKind::NODE_UNARY && (nd.as_unary().op == tt::TokenType::Ampersand || nd.as_unary().op == tt::TokenType::Move || nd.as_unary().op == tt::TokenType::Unsafe) {
            n = nd.as_data.unary.operand;
        } else if nd.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            n = nd.as_data.specialization.expression;
        } else {
            return n;
        }
    }
}

// The declaration node `n` names, or NODE_NONE.
fn named_decl(a: &Ast, n: NodeId) DefId {
    let r = a.resolution_def(n);
    if r.node == NODE_NONE && a.at_const(n).kind == NodeKind::NODE_MEMBER {
        return a.resolution_def(a.at_const(n).as_data.member.member);
    }
    return r;
}

// The index of parameter `p` among the parameters of function or closure `d` (module-local), or -1.
fn param_index(a: &Ast, d: NodeId, p: NodeId) i64 {
    let dn = a.at_const(d);
    let ps = if dn.kind == NodeKind::NODE_FUNCTION {
        a.ext(d).function.params
    } else {
        a.ext(d).closure.params
    };
    for i in 0..ps.len {
        if a.list(ps)[i as usize] == p {
            return i;
        }
    }
    return -1;
}

// The argument node call `ni` passes for parameter `p` of its callee, or NODE_NONE: method-call
// syntax passes parameter 0 as its receiver.
const fn site_arg(a: &Ast, ni: NodeId, p: u32) NodeId {
    let cd = a.at_const(ni).as_data.call;
    let c = a.at_const(cd.callee);
    let mut i = p;
    if c.kind == NodeKind::NODE_MEMBER && !c.as_member().path {
        if p == 0 {
            return NODE_NONE;
        }
        i = p - 1;
    }
    if i >= cd.args.len {
        return NODE_NONE;
    }
    return a.list(cd.args)[i as usize];
}

// Is call `ni` a method call through a `dyn` receiver (behind references and pointers)?
fn dyn_receiver(a: &Ast, ni: NodeId) bool {
    let c = a.at_const(a.at_const(ni).as_data.call.callee);
    if c.kind != NodeKind::NODE_MEMBER || c.as_member().path {
        return false;
    }
    let mut t = a.type_of(c.as_data.member.object);
    for _ in 0..8 {
        if t == TYPE_NONE {
            return false;
        }
        let y = a.type_at(t);
        if y.kind == TypeKind::TYPE_DYN {
            return true;
        }
        if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
            return false;
        }
        t = y.as_data.elem;
    }
    return false;
}

// Can argument `arg` hold a fn value: is its type a function (behind references and pointers) or a
// type parameter with a fn bound? An unbounded parameter's value cannot be called, nor passed where a
// fn is expected.
fn fn_valued(a: &Ast, arg: NodeId) bool {
    let mut t = a.type_of(arg);
    for _ in 0..8 {
        if t == TYPE_NONE {
            return false;
        }
        let y = a.type_at(t);
        if y.kind == TypeKind::TYPE_FUNCTION {
            return true;
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            return fn_bounded(a, y.module, y.as_data.decl);
        }
        if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
            return false;
        }
        t = y.as_data.elem;
    }
    return true;
}

// The method a binary operator or compound assignment `n` calls with no method the checker
// recorded: an aggregate or type-parameter operand (behind references) dispatches `==`/`!=` to
// `eq`, an ordering to `cmp` and arithmetic to its operator method at emission. "" for any other.
fn agg_op_name(a: &Ast, n: &Node) str<'static> {
    let mut t = a.type_of(n.as_data.binary.left);
    for _ in 0..4 {
        let y = a.type_at(t);
        if y.kind != TypeKind::TYPE_REFERENCE {
            break;
        }
        t = y.as_data.elem;
    }
    let k = a.type_at(t).kind;
    if k != TypeKind::TYPE_STRUCT && k != TypeKind::TYPE_INSTANCE && k != TypeKind::TYPE_ENUM && k != TypeKind::TYPE_GENERIC && k != TypeKind::TYPE_MASK {
        return "";
    }
    let op = n.as_binary().op;
    if op == tt::TokenType::EqualEqual || op == tt::TokenType::BangEqual {
        return "eq";
    }
    if op == tt::TokenType::LessThan || op == tt::TokenType::LessThanEqual || op == tt::TokenType::GreaterThan || op == tt::TokenType::GreaterThanEqual {
        return "cmp";
    }
    return op.op_method();
}

// Does type parameter `gp` (module `gm`) carry a fn bound, inline or in a where clause? One declared
// in another module than `a`'s answers yes.
fn fn_bounded(a: &Ast, gm: ModuleId, gp: NodeId) bool {
    if gm != a.module || a.at_const(gp).kind != NodeKind::NODE_GENERIC_PARAM {
        return true;
    }
    let bs = a.ext(gp).generic_param.bounds;
    for i in 0..bs.len {
        if a.at_const(a.list(bs)[i as usize]).kind == NodeKind::NODE_FUNCTION_TYPE {
            return true;
        }
    }
    for w in 0..a.where_bounds.len() {
        let wp = a.at_const(a.where_bounds.at(w).pred).as_data.where_predicate;
        if a.resolution_def(wp.ty).node != gp {
            continue;
        }
        for i in 0..wp.bounds.len {
            if a.at_const(a.list(wp.bounds)[i as usize]).kind == NodeKind::NODE_FUNCTION_TYPE {
                return true;
            }
        }
    }
    return false;
}

// The coroutine-reachability graph of `Package::reach_solve`: every function and closure declaration
// of the package, per module in span order, and the marking state of the closure over them.
struct CoGraph {
    pub(package) start: Vector<u32>, // per module (+ sentinel): its first decl
    pub(package) span: Vector<u64>, // start << 32 | end
    pub(package) parent: Vector<u32>, // innermost enclosing decl, or CO_NONE
    pub(package) lim: Vector<u32>, // one past the last decl of the decl's module
    pub(package) dmod: Vector<u32>, // the decl's module
    pub(package) node: Vector<u32>, // the decl's node
    pub(package) closure: Vector<u8>, // 1 for a closure
    pub(package) need: Vector<u64>, // bit p: parameter p holds a fn value the body may call (checked at call sites)
    pub(package) ix: Vector<u32>, // per node of every module (dense order): its decl + 1, or 0
    pub(package) ix_start: Vector<usize>, // per module (+ sentinel): its first `ix` slot
    pub(package) nb: Vector<usize>, // per module: the node count of its main arena (the dense offset of its body arena)
    pub(package) on: Vector<u8>, // the decl runs on a coroutine (marked, or inside a marked decl)
    pub(package) marked: Vector<u8>, // the decl's span is in the output
    pub(package) queue: Vector<u32>,
    pub(package) spans: Vector<Vector<u64>>, // the output, per module
    pub(package) esc: Vector<u32>, // the fn values: every closure, every function named as a value outside std::parallel
    pub(package) in_esc: Vector<u8>,
    pub(package) escaped: bool,
    pub(package) stdm: Vector<u8>, // per module: 0 user code, 1 std, 2 std::parallel
    // Per decl of std: whether its body can run user code (see `reach_solve`): 0 no, 1 only through
    // bound dispatch (its instances decide), 2 through a fn value or `dyn`.
    pub(package) ureach: Vector<u8>,
    pub(package) inst: Vector<Vector<u64>>, // the output's spans whose ticks the emitting instance decides
}

extend CoGraph {
    // The decl of module `m` declared at node `n`, or CO_NONE (also for a module without a scan).
    const fn decl_of(self: &Self, m: ModuleId, n: NodeId) u32 {
        let mut k = n as usize;
        if (n & NODE_BODY) != 0 {
            k = self.nb[m as usize] + (n & NODE_BODY_MASK) as usize;
        }
        if k >= self.ix_start[m as usize + 1] - self.ix_start[m as usize] {
            return CO_NONE;
        }
        let v = self.ix[self.ix_start[m as usize] + k];
        if v == 0 {
            return CO_NONE;
        }
        return v - 1;
    }

    // The module of decl `d`.
    const fn module_of(self: &Self, d: u32) usize {
        return self.dmod[d as usize] as usize;
    }

    // Mark decl `d`: it turns on, and its span joins the output unless it is std code that runs no
    // user code, or std::parallel.
    fn mark(self: &mut Self, d: u32) {
        if self.marked[d as usize] != 0 {
            return;
        }
        self.marked.set(d as usize, 1);
        let m = self.module_of(d);
        if self.stdm[m] == 0 || self.stdm[m] == 1 && self.ureach[d as usize] != 0 {
            self.spans.index_mut(m).push(self.span[d as usize]);
        }
        if self.stdm[m] == 1 && self.ureach[d as usize] == 1 {
            self.inst.index_mut(m).push(self.span[d as usize]);
        }
        if self.on[d as usize] == 0 {
            self.on.set(d as usize, 1);
            self.queue.push(d);
        }
    }

    // A fn value nothing pins may run: mark every fn value of the package.
    fn escape(self: &mut Self) {
        if self.escaped {
            return;
        }
        self.escaped = true;
        for i in 0..self.esc.len() {
            self.mark(self.esc[i]);
        }
    }

    // Add decl `d` to the fn values.
    fn add_esc(self: &mut Self, d: u32) {
        if self.in_esc[d as usize] == 0 {
            self.in_esc.set(d as usize, 1);
            self.esc.push(d);
        }
    }
}

// A coroutine record target (`ReachScan.r_tgt`) other than a declaration key: a call to a fn value
// nothing pins, and the interface methods of an operator's method name (the low 32 bits hash it).
const CO_TGT_ESC: u64 = 0xFFFFFFFFFFFFFFFFu64;
const CO_TGT_OP: u64 = 1u64 << 63;

// `ReachScan.s_par` bits: the call into std::parallel passes a fn value the tracker cannot pin; the
// call dispatches through a `dyn` receiver.
const CO_PAR_BAD: u8 = 1;
const CO_DYN: u8 = 2;

const fn def_key(d: DefId) u64 {
    return d.module as u64 << 32 | d.node as u64;
}

/// The inputs every module's reachability scan shares (`Package::co_scan`), resolved once.
pub(package) struct ReachCtx {
    pub(package) rt: bool, // std::parallel::runtime is loaded: without it nothing launches or cancels
    pub(package) ent: Vector<u64>, // the coroutine entry APIs (`co_entries`)
    pub(package) ent_p: Vector<u32>,
    pub(package) acc: DefId, // runtime::cancel_accept; NODE_NONE: no cancellation analysis
    pub(package) req: NodeId, // runtime::request_cancel
    pub(package) tsh: NodeId, // runtime::try_shutdown
    pub(package) task_mid: i32, // std::parallel::task, or -1
}

/// One module's part of the coroutine and cancellation reachability (`Package::reach_solve`): what
/// one scan of its nodes finds while its bodies and checked tables are live (`Package::co_scan`). A
/// target is a declaration key (`module << 32 | node`), so the scan of a module stays valid while the
/// module and the declarations it names keep their ids; the language server keeps one per module.
pub(package) struct ReachScan {
    pub(package) nb: u32, // nodes of the module arena
    pub(package) nn: u32, // nodes of both arenas
    // The function and closure declarations, sorted by span start.
    pub(package) d_span: Vector<u64>, // start << 32 | end
    pub(package) d_node: Vector<u32>,
    pub(package) d_parent: Vector<u32>, // the innermost enclosing declaration (an index here), or CO_NONE
    pub(package) d_clo: Vector<u8>, // 1 for a closure
    pub(package) d_need: Vector<u64>, // the parameters whose fn value the body calls or hands to std::parallel
    // The coroutine records, in site order: the declaration (an index here), the target (a
    // declaration key, CO_TGT_ESC or CO_TGT_OP), the call site (an index into `s_*`, or CO_NONE),
    // and whether the entry is checked.
    pub(package) r_decl: Vector<u32>,
    pub(package) r_tgt: Vector<u64>,
    pub(package) r_site: Vector<u32>,
    pub(package) r_chk: Vector<u8>,
    // Per call site: the parameters whose argument no need check accepts, the CO_PAR_BAD and CO_DYN
    // bits, and its run in `prop` (+ sentinel): parameter p << 8 | the caller's parameter q passed
    // for it, by ascending p.
    pub(package) s_bad: Vector<u64>,
    pub(package) s_par: Vector<u8>,
    pub(package) s_prop: Vector<u32>,
    pub(package) prop: Vector<u16>,
    pub(package) seeds: Vector<u64>, // the coroutine entry arguments: declaration keys, CO_TGT_ESC when unpinned
    pub(package) esc: Vector<u64>, // the functions named as values, in site order
    // The cancellation records: the declaration spans in node order, and per call the site span and
    // the target key, in node order, then the operator methods and the `Deref` hops.
    pub(package) c_row: Vector<u64>,
    pub(package) c_span: Vector<u64>,
    pub(package) c_tgt: Vector<u64>,
    pub(package) c_used: bool, // the module requests cancellation (only a module outside std)
}

extend ReachScan {
    pub(package) const fn new() ReachScan {
        return ReachScan {};
    }

    /// Heap bytes held (capacity).
    pub(package) const fn retained_bytes(self: &Self) usize {
        return (self.d_span.capacity() + self.d_need.capacity() + self.r_tgt.capacity() + self.s_bad.capacity() + self.seeds.capacity() + self.esc.capacity() + self.c_row.capacity() + self.c_span.capacity() + self.c_tgt.capacity()) * 8 + (self.d_node.capacity() + self.d_parent.capacity() + self.r_decl.capacity() + self.r_site.capacity() + self.s_prop.capacity()) * 4 + self.prop.capacity() * 2 + self.d_clo.capacity() + self.r_chk.capacity() + self.s_par.capacity();
    }

    // The innermost declaration whose span covers `sp`, or CO_NONE (a site outside every
    // declaration, such as a const initializer, never runs on a coroutine).
    const fn decl_at(self: &Self, sp: tok::Span) u32 {
        let mut l: usize = 0;
        let mut h = self.d_span.len();
        while l < h {
            let mid = (l + h) / 2;
            if (self.d_span[mid] >> 32) as u32 <= sp.start {
                l = mid + 1;
            } else {
                h = mid;
            }
        }
        if l == 0 {
            return CO_NONE;
        }
        let mut d = (l - 1) as u32;
        while d != CO_NONE && (self.d_span[d as usize] & 0xFFFFFFFFu64) as u32 < sp.end {
            d = self.d_parent[d as usize];
        }
        return d;
    }

    // `decl_at` for a site near the one whose innermost declaration is `hint` (CO_NONE: none): `hint`
    // itself when it covers `sp` and the next declaration starts after `sp` (none inside `hint` can
    // cover it), else the search. Sites in node order mostly share their declaration.
    const fn decl_near(self: &Self, sp: tok::Span, hint: u32) u32 {
        if hint != CO_NONE {
            let hs = self.d_span[hint as usize];
            let nx = hint as usize + 1;
            if (hs >> 32) as u32 <= sp.start && sp.end <= (hs & 0xFFFFFFFFu64) as u32 && (nx >= self.d_span.len() || (self.d_span[nx] >> 32) as u32 > sp.start) {
                return hint;
            }
        }
        return self.decl_at(sp);
    }
}

// Path + string helpers (heap-allocated results; callers own them).

/// A file system the loader reads in place of the host's on one thread (`set_files`): an API session's
/// file provider. `read` puts the bytes of file `path` into `out` and is true, false when `path` is no
/// file; `list` pushes the names directly in directory `dir` into `out` and is true, false when `dir` is no
/// directory.
pub(package) struct FileSource {
    pub(package) ctx: *mut void,
    pub(package) read: fn(*mut void, str, &mut String) bool,
    pub(package) list: fn(*mut void, str, &mut Vector<String>) bool,
}

// The calling thread's file source, null for the host's files. Loads with one stay serial: a parse task on
// another thread would not see it.
@thread_local
static mut G_FILES: *const FileSource = null;

/// Read files through `fs` on the calling thread until `set_files(null)`; `fs` must stay valid until then.
pub(package) fn set_files(fs: *const FileSource) {
    unsafe G_FILES = fs;
}

/// Whether the calling thread reads files through a `FileSource`.
pub(package) fn files_set() bool {
    return unsafe G_FILES != null;
}

/// A load error: the module that names the failing import (-1: none, the root itself), where the import is
/// written in it (`IMPORT_OFF_NONE`: no import), and the message.
pub(package) struct LoadError {
    pub(package) module: i32,
    pub(package) off: u32,
    pub(package) msg: String,
}

/// The offset of no import: a load error of a whole module.
pub(package) const IMPORT_OFF_NONE: u32 = 0xFFFFFFFF;

// The calling thread's load log, null to print load errors to stderr.
@thread_local
static mut G_LOAD_LOG: *mut String = null;

/// Append the load errors of the calling thread (a module that does not read, an import that does not
/// resolve) to `log` until `set_load_log(null)`, in place of printing them; `log` must stay valid until then.
pub(package) fn set_load_log(log: *mut String) {
    unsafe G_LOAD_LOG = log;
}

// Report load errors `msg`: into the thread's load log, else to stderr.
fn load_error(msg: &String) {
    let log = unsafe G_LOAD_LOG;
    if log != null {
        unsafe (*log).push_string(msg);
    } else {
        msg.eprint();
    }
}

/// The cancellation of the API request whose analysis runs on one thread (`set_stop`): its token (null:
/// none) and its monotonic deadline in ns (0: none). `stopped` records that a poll saw it: the analysis
/// ended early and its package is incomplete.
pub(package) struct StopReq {
    pub(package) tok: *const ptask::CancelToken,
    pub(package) deadline: u64,
    pub(package) poll_fn: Option<fn(*mut void) bool>,
    pub(package) poll_ctx: *mut void,
    pub(package) stopped: bool,
}

// The calling thread's request cancellation, null outside an API request.
@thread_local
static mut G_STOP: *mut StopReq = null;

/// Poll `req` from the analysis on the calling thread until `set_stop(null)`; `req` must stay valid
/// until then.
pub(package) fn set_stop(req: *mut StopReq) {
    unsafe G_STOP = req;
}

/// Whether the API request that runs the analysis on this thread asked it to stop: its token cancelled
/// or its deadline passed. False outside a request. Polled between items and modules, and every 65536
/// steps of a constant evaluation.
pub(package) fn stop_now() bool {
    let r = unsafe G_STOP;
    if r == null {
        return false;
    }
    let rr = unsafe &*r;
    if rr.stopped || rr.tok != null && unsafe (*rr.tok).is_cancelled() || rr.deadline != 0 && clock::monotonic_ns() >= rr.deadline {
        return true;
    }
    if let Some(pf) = rr.poll_fn {
        return pf(rr.poll_ctx);
    }
    return false;
}

/// `stop_now`, recorded in the request when true: the analysis that polls ends early.
pub(package) fn poll_stop() bool {
    if !stop_now() {
        return false;
    }
    let r = unsafe G_STOP;
    unsafe (*r).stopped = true;
    return true;
}

// True if `path` names something that can be opened for reading (replaces access(path, F_OK)).
fn path_exists(path: str) bool {
    let fsrc = unsafe G_FILES;
    if fsrc != null {
        let mut t = String::new();
        return unsafe (*fsrc).read((*fsrc).ctx, path, &mut t);
    }
    let f = stdio::fopen(path, "rb");
    if f == null {
        return false;
    }
    unsafe stdio::fclose(f);
    return true;
}

/// Read a whole file into a String padded with lexer::SOURCE_PAD trailing NULs past len (the lexer's
/// read-ahead sentinel); None when `path` is no regular file (a directory opens on Linux, and its size
/// reads as the largest offset) or on any I/O error.
pub(package) fn read_file(path: str) Option<String> {
    let mut mt: i64 = 0;
    return read_file_mt(path, &mut mt);
}

/// `read_file`, and the file's mtime (`dutil::file_mtime`) into `mt` from the fstat taken before the read: a
/// later edit changes the mtime, so the pair vouches for the content read.
pub(package) fn read_file_mt(path: str, mt: &mut i64) Option<String> {
    let fsrc = unsafe G_FILES;
    if fsrc != null {
        let mut t = String::new();
        if !unsafe (*fsrc).read((*fsrc).ctx, path, &mut t) {
            return None;
        }
        *mt = 0;
        t.pad_nul(lexer::SOURCE_PAD);
        return Some(t);
    }
    let opened = fs::open(path, fs::OpenOptions { read: true });
    if opened.is_err() {
        return None;
    }
    let mut f = opened.unwrap();
    let md = f.metadata();
    if md.is_err() {
        return None;
    }
    let m = md.unwrap();
    if m.kind != fs::FileKind::File {
        return None;
    }
    *mt = dutil::mtime_s(m.modified_ns);
    // Read straight into the result, pre-sized to content + read-ahead padding so pad_nul does not
    // reallocate, then append lexer::SOURCE_PAD trailing NUL bytes PAST len (len stays n): a read-ahead
    // sentinel the lexer relies on to over-read safely (see lexer::SOURCE_PAD).
    let sz = m.size as usize;
    let mut out = String::with_capacity(sz + lexer::SOURCE_PAD);
    let n = switch f.read_full(unsafe SliceMut::<u8> { ptr: out.spare_mut(sz), len: sz }) {
        Ok(k) => k,
        Err(_) => {
            return None;
        },
    };
    if f.close().is_err() {
        return None;
    }
    out.advance_len(n);
    out.pad_nul(lexer::SOURCE_PAD);
    return Some(out);
}

/// The source of module `path` read from `file`: the file's text (`read_file_mt`), or for an implicit
/// directory index (`file` is the directory and a '/'), one glob import of `path::<stem>` per `.spc` file
/// directly in the directory whose stem is an identifier, in name order. Subdirectories stay modules of
/// their own. `id` takes the identity (`str_id`) of the text read from `file`.
pub(package) fn read_module(path: str, file: str, mt: &mut i64, id: &mut u64) Option<String> {
    if path == "__std::tuple" {
        // The tuple structs and their conformances, built by the compiler for every arity: the file
        // only places the module, and its text is what a cache records.
        let disk = read_file_mt(file, mt);
        if disk.is_none() {
            return disk;
        }
        *id = dutil::str_id(disk.unwrap().as_str());
        return Some(tuple_module_source());
    }
    if path == "__std::target" {
        // The target table is the source of the build-setting enums: the file serves only releases that
        // predate the table, and its text is what a cache records.
        let disk = read_file_mt(file, mt);
        if disk.is_none() {
            return disk;
        }
        *id = dutil::str_id(disk.unwrap().as_str());
        return Some(target_module_source());
    }
    if !file.ends_with("/") {
        let t = read_file_mt(file, mt);
        if let Some(x) = &t {
            *id = dutil::str_id(x.as_str());
        }
        return t;
    }
    let mut names = Vector::<String>::new();
    if dir_listing(file.slice(0, file.len() - 1), &mut names) != DIR_LISTED {
        return None;
    }
    let mut out = String::new();
    for i in 0..names.len() {
        let n = names.at(i).as_str();
        if !n.ends_with(".spc") || !ident_text(n.slice(0, n.len() - 4)) {
            continue;
        }
        out.push_str("import ");
        out.push_str(path);
        out.push_str("::");
        out.push_str(n.slice(0, n.len() - 4));
        out.push_str(" as *;\n");
    }
    *id = dutil::str_id(&out);
    out.pad_nul(lexer::SOURCE_PAD);
    return Some(out);
}

// The source of std's `target` module: `Platform` and `Arch` with one variant per name of the target
// table's `@platform` and `@arch` axes, in mask-bit order, and `Endian`.
fn target_module_source() String {
    let mut out = String::from_str(
        "// The build-setting enums, built by the compiler from its target table. The compiler defines the\n// constants `PLATFORM: Platform`, `ARCH: Arch` and `ENDIAN: Endian` from its flags; the variant order is\n// the bit order of `@platform` and `@arch`.\n\n/// An operating system target: the names `@platform(...)` accepts.\npub enum Platform {\n",
    );
    for is_isa in [false, true] {
        if is_isa {
            out.push_str("}\n\n/// An instruction set: the names `@arch(...)` accepts.\npub enum Arch {\n");
        }
        let vs = tgt::axis_variants(is_isa);
        for i in 0..vs.len() {
            out.push_str("    ");
            out.push_str(vs[i]);
            out.push_str(",\n");
        }
    }
    out.push_str("}\n\n/// The byte order of the target.\npub enum Endian {\n    Little,\n    Big,\n}\n");
    out.pad_nul(lexer::SOURCE_PAD);
    return out;
}

// `TupleN<T0, .., T{n-1}>` for arity `n`, appended to `out`.
fn tuple_name(out: &mut String, n: u32) {
    out.format_into("Tuple{}<", n);
    for i in 0..n {
        out.format_into("{}T{}", pick(i == 0, "", ", "), i);
    }
    out.push_str(">");
}

// `extend<T0: I, ..> TupleN<..> as I {` for interface `iface`, appended to `out`.
fn tuple_extend(out: &mut String, n: u32, iface: str) {
    out.push_str("\nextend<");
    for i in 0..n {
        out.format_into("{}T{}: {}", pick(i == 0, "", ", "), i, iface);
    }
    out.push_str("> ");
    tuple_name(out, n);
    out.format_into(" as {} {{\n", iface);
}

// `self._0.hash_chunks().concat(..)` of the first `n` elements.
fn tuple_chunks(out: &mut String, n: u32) {
    out.push_str("self._0.hash_chunks()");
    for i in 1..n {
        out.format_into(".concat(self._{}.hash_chunks())", i);
    }
}

// `less` and `equiv` of the elements of tuples `x` and `y` from position `k` on (`lt`), flat: the bodies
// of `lt_k` and `eq_k`, which `less` and `equiv` are at 0.
fn tuple_suffix(out: &mut String, n: u32, k: u32, lt: bool, x: str, y: str) {
    for i in k..n {
        if lt {
            out.format_into("T{}::less(&{}._{}, &{}._{})", i, x, i, y, i);
            if i + 1 < n {
                out.format_into(" || T{}::equiv(&{}._{}, &{}._{}) && (", i, x, i, y, i);
            }
        } else {
            out.format_into("{}T{}::equiv(&{}._{}, &{}._{})", pick(i == k, "", " && "), i, x, i, y, i);
        }
    }
    if lt {
        for _i in k + 1..n {
            out.push_str(")");
        }
    }
}

// The lexicographic order laws of `TupleN` at position `k`: `k == 0` emits `Ord`'s own `less_*`
// lemmas inside the `Ord` conformance; `1 <= k < n - 1` emits the suffix specs `lt_k`/`eq_k` and
// their laws inside `tuple_lex`, delegating position `n - 1` straight to `T{n-1}`'s own `Ord` laws.
fn tuple_lex_laws(out: &mut String, n: u32, k: u32) {
    let top = k == 0;
    let next_lex = k + 2 < n;
    if !top {
        out.format_into("    spec fn lt_{}(self: &Self, other: &Self) bool {{\n        return ", k);
        tuple_suffix(out, n, k, true, "self", "other");
        out.format_into(";\n    }}\n\n    spec fn eq_{}(self: &Self, other: &Self) bool {{\n        return ", k);
        tuple_suffix(out, n, k, false, "self", "other");
        out.push_str(";\n    }\n\n");
    }
    // Irreflexive.
    if top {
        out.push_str("    lemma less_irrefl(a: &Self) {\n");
    } else {
        out.format_into("    lemma irrefl_{}(a: &Self)\n        ensures !Self::lt_{}(a, a)\n    {{\n", k, k);
    }
    out.format_into("        T{}::less_irrefl(&a._{});\n", k, k);
    if next_lex {
        out.format_into("        Self::irrefl_{}(a);\n", k + 1);
    } else {
        out.format_into("        T{}::less_irrefl(&a._{});\n", k + 1, k + 1);
    }
    out.push_str("    }\n\n");
    // Transitive: at `k`, less and less, less and equivalent, equivalent and less, or equivalent twice
    // (then the next position decides, and `less` at `k` holds of neither pair).
    if top {
        out.push_str("    lemma less_trans(a: &Self, b: &Self, c: &Self) {\n");
    } else {
        out.format_into(
            "    lemma trans_{}(a: &Self, b: &Self, c: &Self)\n        requires Self::lt_{}(a, b) && Self::lt_{}(b, c)\n        ensures Self::lt_{}(a, c)\n    {{\n",
            k,
            k,
            k,
            k,
        );
    }
    out.format_into("        if T{}::equiv(&b._{}, &c._{}) {{\n", k, k, k);
    out.format_into("            T{}::less_equiv(&b._{}, &c._{}, &a._{});\n        }}\n", k, k, k, k);
    out.format_into("        if T{}::equiv(&a._{}, &b._{}) {{\n", k, k, k);
    out.format_into("            T{}::less_equiv(&a._{}, &b._{}, &c._{});\n        }}\n", k, k, k, k);
    out.format_into("        if T{}::less(&a._{}, &b._{}) && T{}::less(&b._{}, &c._{}) {{\n", k, k, k, k, k, k);
    out.format_into("            T{}::less_trans(&a._{}, &b._{}, &c._{});\n        }}\n", k, k, k, k);
    out.format_into("        if T{}::equiv(&a._{}, &b._{}) && T{}::equiv(&b._{}, &c._{}) {{\n", k, k, k, k, k, k);
    out.format_into("            T{}::equiv_trans(&a._{}, &b._{}, &c._{});\n", k, k, k, k);
    out.format_into("            T{}::less_equiv(&a._{}, &b._{}, &b._{});\n", k, k, k, k);
    out.format_into("            T{}::less_equiv(&b._{}, &c._{}, &c._{});\n", k, k, k, k);
    out.format_into("            T{}::less_irrefl(&b._{});\n            T{}::less_irrefl(&c._{});\n", k, k, k, k);
    if next_lex {
        out.format_into("            Self::trans_{}(a, b, c);\n", k + 1);
    } else {
        out.format_into("            T{}::less_trans(&a._{}, &b._{}, &c._{});\n", k + 1, k + 1, k + 1, k + 1);
    }
    out.push_str("        }\n");
    // Where `a` is less than `c` at `k`, it is not equivalent to it there.
    out.format_into("        if T{}::equiv(&a._{}, &c._{}) && T{}::less(&a._{}, &c._{}) {{\n", k, k, k, k, k, k);
    out.format_into("            T{}::less_equiv(&a._{}, &c._{}, &c._{});\n", k, k, k, k);
    out.format_into("            T{}::less_irrefl(&c._{});\n        }}\n    }}\n\n", k, k);
    // Total.
    if top {
        out.push_str("    lemma less_total(a: &Self, b: &Self) {\n");
    } else {
        out.format_into(
            "    lemma total_{}(a: &Self, b: &Self)\n        ensures Self::lt_{}(a, b) || Self::eq_{}(a, b) || Self::lt_{}(b, a)\n    {{\n",
            k,
            k,
            k,
            k,
        );
    }
    out.format_into("        T{}::less_total(&a._{}, &b._{});\n", k, k, k);
    out.format_into(
        "        if T{}::equiv(&a._{}, &b._{}) {{\n            T{}::equiv_sym(&a._{}, &b._{});\n",
        k,
        k,
        k,
        k,
        k,
        k,
    );
    if next_lex {
        out.format_into("            Self::total_{}(a, b);\n", k + 1);
    } else {
        out.format_into("            T{}::less_total(&a._{}, &b._{});\n", k + 1, k + 1, k + 1);
    }
    out.push_str("        }\n    }\n\n");
    // Equivalent values order alike.
    if top {
        out.push_str("    lemma less_equiv(a: &Self, b: &Self, c: &Self) {\n");
    } else {
        out.format_into(
            "    lemma equiv_{}(a: &Self, b: &Self, c: &Self)\n        requires Self::eq_{}(a, b)\n        ensures Self::lt_{}(a, c) == Self::lt_{}(b, c) && Self::lt_{}(c, a) == Self::lt_{}(c, b)\n    {{\n",
            k,
            k,
            k,
            k,
            k,
            k,
        );
    }
    out.format_into("        T{}::less_equiv(&a._{}, &b._{}, &c._{});\n", k, k, k, k);
    out.format_into("        T{}::equiv_sym(&a._{}, &b._{});\n", k, k, k);
    out.format_into("        if T{}::equiv(&a._{}, &c._{}) {{\n", k, k, k);
    out.format_into("            T{}::equiv_trans(&b._{}, &a._{}, &c._{});\n        }}\n", k, k, k, k);
    out.format_into("        if T{}::equiv(&b._{}, &c._{}) {{\n", k, k, k);
    out.format_into("            T{}::equiv_trans(&a._{}, &b._{}, &c._{});\n        }}\n", k, k, k, k);
    out.format_into("        if T{}::equiv(&c._{}, &a._{}) {{\n", k, k, k);
    out.format_into("            T{}::equiv_trans(&c._{}, &a._{}, &b._{});\n        }}\n", k, k, k, k);
    out.format_into("        if T{}::equiv(&c._{}, &b._{}) {{\n", k, k, k);
    out.format_into("            T{}::equiv_trans(&c._{}, &b._{}, &a._{});\n        }}\n", k, k, k, k);
    if next_lex {
        out.format_into("        Self::equiv_{}(a, b, c);\n", k + 1);
    } else {
        out.format_into("        T{}::less_equiv(&a._{}, &b._{}, &c._{});\n", k + 1, k + 1, k + 1, k + 1);
    }
    out.push_str("    }\n");
    if !top {
        out.push_str("\n");
    }
}

// The order of `TupleN` from each interior position `1 <= k < n - 1`: `lt_k` and `eq_k`
// (`tuple_suffix`), and its laws there. One position per lemma keeps each proof's cases to one
// element; position 0 lives directly on `Ord` and position `n - 1` calls `T{n-1}`'s own laws.
fn tuple_lex(out: &mut String, n: u32) {
    if n <= 2 {
        return;
    }
    out.push_str("\nextend<");
    for i in 0..n {
        out.format_into("{}T{}: Ord", pick(i == 0, "", ", "), i);
    }
    out.push_str("> ");
    tuple_name(out, n);
    out.push_str(" {\n");
    for k in 1..n - 1 {
        tuple_lex_laws(out, n, k);
    }
    out.push_str("}\n");
}

// The tuple module: `TupleN` for every arity from 2 to `TUPLE_MAX`, and its `Eq`, `Ord`
// (lexicographic), `Hash`, `Clone`, `Default` and `Format` when every element has them, field by
// field as `@derive` writes them.
fn tuple_module_source() String {
    let mut out = String::with_capacity(65536);
    out.push_str(
        "// First-class tuples, built by the compiler. `(A, B)` is `Tuple2<A, B>`, `t.0` reads field `_0`, and\n// `let (a, b) = t;` destructures by field.\n\nimport std::spec::seq as *;\n\n// `sep`, then `v` rendered through its own `fmt`.\nfn push_element<T: Format>(s: &mut String, sep: str, v: &T) {\n    s.push_str(sep);\n    let f = v.fmt();\n    s.push_string(&f);\n}\n",
    );
    for n in 2..TUPLE_MAX + 1 {
        out.format_into("\n/// The struct behind a tuple of {} elements; `.N` is `_N`.\npub struct ", n);
        tuple_name(&mut out, n);
        out.push_str(" {\n");
        for i in 0..n {
            out.format_into("    pub _{}: T{},\n", i, i);
        }
        out.push_str("}\n");
        // `Eq`: each element's `equiv`, and the laws from each element's.
        tuple_extend(&mut out, n, "Eq");
        out.push_str("    spec fn equiv(self: &Self, other: &Self) bool {\n        return ");
        tuple_suffix(&mut out, n, 0, false, "self", "other");
        out.push_str(";\n    }\n\n    pub fn eq(self: &Self, other: &Self) bool {\n        return ");
        for i in 0..n {
            out.format_into("{}self._{} == other._{}", pick(i == 0, "", " && "), i, i);
        }
        out.push_str(";\n    }\n\n    lemma equiv_refl(a: &Self) {\n");
        for i in 0..n {
            out.format_into("        T{}::equiv_refl(&a._{});\n", i, i);
        }
        out.push_str("    }\n\n    lemma equiv_sym(a: &Self, b: &Self) {\n");
        for i in 0..n {
            out.format_into("        T{}::equiv_sym(&a._{}, &b._{});\n", i, i, i);
        }
        out.push_str("    }\n\n    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {\n");
        for i in 0..n {
            out.format_into("        T{}::equiv_trans(&a._{}, &b._{}, &c._{});\n", i, i, i, i);
        }
        out.push_str("    }\n}\n");
        // `Ord`: lexicographic, the first element not equivalent to the other's deciding by its `less`; the
        // laws from each element's, at the positions that decide.
        tuple_extend(&mut out, n, "Ord");
        out.push_str("    spec fn less(self: &Self, other: &Self) bool {\n        return ");
        tuple_suffix(&mut out, n, 0, true, "self", "other");
        out.format_into(
            ";\n    }}\n\n    pub fn cmp(self: &Self, other: &Self) i32 {{\n        let {}c = self._0.cmp(&other._0);\n",
            pick(n > 2, "mut ", ""),
        );
        for i in 0..n - 1 {
            if i != 0 {
                out.format_into("        c = self._{}.cmp(&other._{});\n", i, i);
            }
            out.format_into(
                "        if c != 0 {{\n            assert !T{}::equiv(&other._{}, &self._{}) by {{\n                if T{}::equiv(&other._{}, &self._{}) {{\n                    T{}::equiv_sym(&other._{}, &self._{});\n                }}\n            }};\n            return c;\n        }}\n        T{}::equiv_sym(&self._{}, &other._{});\n",
                i,
                i,
                i,
                i,
                i,
                i,
                i,
                i,
                i,
                i,
                i,
                i,
            );
        }
        out.format_into("        return self._{}.cmp(&other._{});\n    }}\n\n", n - 1, n - 1);
        tuple_lex_laws(&mut out, n, 0);
        out.push_str("}\n");
        tuple_lex(&mut out, n);
        // `Hash`: each element's chunks in order, written one element after the other.
        tuple_extend(&mut out, n, "Hash");
        out.push_str("    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {\n        return ");
        tuple_chunks(&mut out, n);
        out.push_str(
            ";\n    }\n\n    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {\n        ghost let h0 = &old(*h);\n        self._0.hash_into(h);\n",
        );
        for i in 1..n {
            out.format_into(
                "        ghost let m{} = &*h;\n        self._{}.hash_into(h);\n        after_all_concat(h0, m{}, ",
                i,
                i,
                i,
            );
            tuple_chunks(&mut out, i);
            out.format_into(", self._{}.hash_chunks());\n", i);
        }
        out.push_str("    }\n\n    lemma hash_equiv(a: &Self, b: &Self) {\n");
        for i in 0..n {
            out.format_into("        T{}::hash_equiv(&a._{}, &b._{});\n", i, i, i);
        }
        out.push_str("    }\n}\n");
        tuple_extend(&mut out, n, "Clone");
        out.push_str("    pub fn clone(self: &Self) Self {\n        return (");
        for i in 0..n {
            out.format_into("{}self._{}.clone()", pick(i == 0, "", ", "), i);
        }
        out.push_str(");\n    }\n}\n");
        tuple_extend(&mut out, n, "Default");
        out.push_str("    pub fn default() Self {\n        return (");
        for i in 0..n {
            out.format_into("{}T{}::default()", pick(i == 0, "", ", "), i);
        }
        out.push_str(");\n    }\n}\n");
        tuple_extend(&mut out, n, "Format");
        out.push_str("    pub fn fmt(self: &Self) String {\n        let mut s = String::from_str(\"(\");\n");
        for i in 0..n {
            out.format_into("        push_element(&mut s, \"{}\", &self._{});\n", pick(i == 0, "", ", "), i);
        }
        out.push_str("        s.push_str(\")\");\n        return s;\n    }\n}\n");
    }
    out.pad_nul(lexer::SOURCE_PAD);
    return out;
}

// Whether `s` spells an identifier: a letter or '_', then letters, digits and '_'.
const fn ident_text(s: str) bool {
    for i in 0..s.len() {
        let c = s.byte_at(i);
        let alpha = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c == b'_';
        if !alpha && (i == 0 || c < b'0' || c > b'9') {
            return false;
        }
    }
    return s.len() != 0;
}

/// The directory portion of `path` (a view into it, without the trailing slash), or "." when there is none.
pub(package) const fn dirname_of(path: str) str {
    let k = path.len() - basename_of(path).len();
    if k == 0 {
        return ".";
    }
    return path.slice(0, k - 1);
}

// The file stem (basename without extension): "dir/std/string.spc" -> "string".
fn stem_of(path: str) String {
    let b = basename_of(path);
    let mut k = b.len();
    while k > 0 && b[k - 1] != b'.' {
        k -= 1;
    }
    let end = if k == 0 {
        b.len()
    } else {
        k - 1
    };
    return String::from_str(b.slice(0, end));
}

/// Join an import's path parts with `sep` ("::" for a module path, "/" for a file path).
pub(package) fn join_parts(ast: &Ast, src: str, parts: NodeList, sep: str) String {
    let ids = ast.list(parts);
    let mut out = String::new();
    let mut i: u32 = 0;
    while i < parts.len {
        if i != 0 {
            out.push_str(sep);
        }
        let sp = ast.at_const(ids[i as usize]).as_data.name.text;
        out.push_str(src.slice(sp.start as usize, sp.end as usize));
        i = i + 1;
    }
    return out;
}

// "<root_dir>/<parts joined by '/'>.spc".
fn module_file_path(root_dir: str, ast: &Ast, src: str, parts: NodeList) String {
    let rel = join_parts(ast, src, parts, "/");
    let mut out = String::from_str(root_dir);
    out.push_str("/");
    out.push_str(&rel);
    out.push_str(".spc");
    return out;
}

// The directory-index form of the same import: `std::parallel` -> `<root>/std/parallel/parallel.spc`. A
// directory of modules can then name itself, so `import std::parallel;` works alongside the explicit
// `import std::parallel::data as parallel;` instead of the alias being the only spelling.
fn module_index_path(root_dir: str, ast: &Ast, src: str, parts: NodeList) String {
    let rel = join_parts(ast, src, parts, "/");
    let last = join_parts(ast, src, NodeList { start: parts.start + parts.len - 1, len: 1 }, "/");
    let mut out = String::from_str(root_dir);
    out.push_str("/");
    out.push_str(&rel);
    out.push_str("/");
    out.push_str(&last);
    out.push_str(".spc");
    return out;
}

/// Returns a new string containing `a`/`b`
pub(package) fn join2(a: str, b: str) String {
    let mut out = String::with_capacity(a.len() + 1 + b.len());
    out.push_str(a);
    out.push_byte(b'/');
    out.push_str(b);
    return out;
}

extend DirCache {
    // Index of `dir` in the cache, scanning (opendir/readdir) it once on first request.
    fn index_of(self: &mut Self, dir: str) usize {
        let h = fnv(dir);
        let head = switch self.heads.get(&h) {
            Some(i) => *i,
            None => SYM_NONE,
        };
        let mut i = head;
        while i != SYM_NONE {
            if self.dirs[i as usize].as_str() == dir {
                return i as usize;
            }
            i = self.next[i as usize];
        }
        let mut names = Vector::<String>::new();
        let st = dir_listing(dir, &mut names);
        self.heads.insert(h, self.dirs.len() as u32);
        self.next.push(head);
        self.dirs.push(String::from_str(dir));
        self.entries.push(names);
        self.state.push(st);
        return self.dirs.len() - 1;
    }
    // Order the directories by name, rebuilding the hash chains.
    fn sort(self: &mut Self) {
        let n = self.dirs.len();
        let mut ix = Vector::<u32>::with_capacity(n);
        for i in 0..n {
            ix.push(i as u32);
        }
        ix.sort_by(|a: &u32, b: &u32| self.dirs[(*a) as usize].cmp(&self.dirs[(*b) as usize]));
        let mut d = DirCache {};
        for j in 0..n {
            let i = ix[j] as usize;
            let h = fnv(&self.dirs[i]);
            d.next.push(
                switch d.heads.get(&h) {
                    Some(v) => *v,
                    None => SYM_NONE,
                },
            );
            d.heads.insert(h, j as u32);
            d.dirs.push(replace(self.dirs.index_mut(i), String::new()));
            d.entries.push(replace(self.entries.index_mut(i), Vector::<String>::new()));
            d.state.push(self.state[i]);
        }
        *self = d;
    }
    /// Whether `dir` is a directory that lists.
    pub(package) fn listed(self: &mut Self, dir: str) bool {
        let i = self.index_of(dir);
        return self.state[i] == DIR_LISTED;
    }
    /// Does `path` (a <dir>/<file>) exist? Answered from the cached listing; a listing miss (dir present but
    /// the name not listed) falls back to fopen so the result matches path_exists exactly, incl. case-
    /// insensitive filesystems. A missing directory is authoritative (fopen would fail too), saving the probe;
    /// a directory that exists but does not list asks fopen.
    pub(package) fn exists(self: &mut Self, path: str) bool {
        let n = path.len();
        let mut slash: i64 = -1;
        let mut i: usize = 0;
        while i < n {
            if path.byte_at(i) == b'/' {
                slash = i as i64;
            }
            i = i + 1;
        }
        if slash < 0 {
            return path_exists(path);
        }
        let dir = path.slice(0, slash as usize);
        let file = path.slice(slash as usize + 1, n);
        let idx = self.index_of(dir);
        if self.state[idx] == DIR_ABSENT {
            return false;
        }
        if self.state[idx] == DIR_UNREAD {
            return path_exists(path);
        }
        let ents = self.entries.at(idx);
        let mut lo: usize = 0;
        let mut hi = ents.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let c = ents[mid].as_str().cmp(&file);
            if c == 0 {
                return true;
            }
            if c < 0 {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return path_exists(path);
    }
}
/// The source of item `id` of `a` with its visibility modifier, which its span starts after.
const fn item_span(src: str, a: &Ast, id: NodeId) tok::Span {
    let n = a.at_const(id);
    let v = node_vis(a, id);
    let mut i = n.span.start as usize;
    while i > 0 && (src.byte_at(i - 1) == b' ' || src.byte_at(i - 1) == b'\t') {
        i -= 1;
    }
    let t = vis_text(v).trim();
    if v == VIS_PRIVATE || i < t.len() || src.slice(i - t.len(), i) != t {
        return n.span;
    }
    return tok::Span { start: (i - t.len()) as u32, end: n.span.end };
}

/// `dir_listing` results: the directory listed, does not exist (nothing under it does), or exists but
/// does not list (no read permission, no descriptor left): only an open of a file under it tells.
pub(package) const DIR_ABSENT: u8 = 0;
pub(package) const DIR_LISTED: u8 = 1;
pub(package) const DIR_UNREAD: u8 = 2;

/// The entry names of `dir`, sorted, into `names`, and whether it listed (`DIR_LISTED`, `DIR_ABSENT`,
/// `DIR_UNREAD`). What `DirCache` answers from, and what the prelude image checks its directories against.
pub(package) fn dir_listing(dir: str, names: &mut Vector<String>) u8 {
    let fsrc = unsafe G_FILES;
    if fsrc != null {
        if !unsafe (*fsrc).list((*fsrc).ctx, dir, names) {
            return DIR_ABSENT;
        }
        names.sort();
        return DIR_LISTED;
    }
    let opened = fs::read_dir(dir);
    if opened.is_err() {
        if opened.unwrap_err().kind == IoErrorKind::NotFound {
            return DIR_ABSENT;
        }
        return DIR_UNREAD;
    }
    let mut d = opened.unwrap();
    // Bounded by the entries of the directory; a read error ends the listing, as the end does.
    while let Some(Ok(e)) = d.next() {
        names.push(String::from_str(e.name));
    }
    names.sort();
    return DIR_LISTED;
}

/// The vendored package of module `path` read from `file`: the directory `vendor/<name>` that holds the
/// file and the module path prefix `vendor::<name>::`; both empty for a module outside `vendor/`.
pub(package) fn vendor_root(path: str, file: str) (String, String) {
    if !path.starts_with("vendor::") {
        return (String::new(), String::new());
    }
    let rest = path.slice(8, path.len());
    let f = rest.find("::");
    if f <= 0 {
        return (String::new(), String::new());
    }
    let name = rest.slice(0, f as usize);
    let mut key = String::from_str("vendor/");
    key.push_str(name);
    key.push_byte(b'/');
    let mut base = String::new();
    if file.starts_with(&key) {
        base.push_str(key.as_str().slice(0, key.len() - 1));
    } else {
        let mut sk = String::from_str("/");
        sk.push_str(&key);
        let at = file.find(&sk);
        if at < 0 {
            return (String::new(), String::new());
        }
        base.push_str(file.slice(0, at as usize + sk.len() - 1));
    }
    let mut prefix = String::from_str("vendor::");
    prefix.push_str(name);
    prefix.push_str("::");
    return (base, prefix);
}

// Whether the `build.toml` of vendored package directory `vbase` sets `std_internals = true`. Read as a
// bootstrap build reads a manifest, so a key of a newer compiler does not fail it.
fn vendor_std_internals(vbase: str) bool {
    if vbase.is_empty() {
        return false;
    }
    let mp = join2(vbase, "build.toml");
    let mut mt: i64 = 0;
    let t = read_file_mt(&mp, &mut mt);
    if t.is_none() {
        return false;
    }
    let src = t.unwrap();
    let (m, _) = bman::parse_check(&src, "", true);
    return m.is_some() && m.unwrap().std_internals;
}

// An import of a module in vendored package directory `vbase` (module path prefix `vprefix`): the package
// resolves its own imports against `vbase` and `vbase/src`, before the importing project's roots, so a
// vendored project's modules import each other by the paths they use at home. `std::` imports keep the
// std root. True with `path` (the module's path under the package prefix) and `file` set when one of
// the two roots holds the module.
fn vendor_import(
    dc: &mut DirCache,
    vbase: str,
    vprefix: str,
    ast: &Ast,
    src: str,
    parts: NodeList,
    path: &mut String,
    file: &mut String,
) bool {
    let cp = join_parts(ast, src, parts, "::");
    if cp.as_str() == "std" || cp.as_str().starts_with("std::") {
        return false;
    }
    let src_base = join2(vbase, "src");
    for (base, pre) in [(vbase, ""), (src_base.as_str(), "src::")] {
        let f = module_file_path(base, ast, src, parts);
        let i = module_index_path(base, ast, src, parts);
        let mut d = String::new();
        if dc.exists(&f) {
            *file = f;
        } else if dc.exists(&i) {
            *file = i;
        } else if dc.listed(f.as_str().slice(0, f.len() - 4)) {
            d.push_str(f.as_str().slice(0, f.len() - 4));
            d.push_byte(b'/');
            *file = d;
        } else {
            continue;
        }
        let mut mp = String::from_str(vprefix);
        mp.push_str(pre);
        mp.push_str(&cp);
        *path = mp;
        return true;
    }
    return false;
}

// Resolve an import's file by searching the project root first, then the std root (so `import std::x;`
// finds <std_root>/std/x.spc), then the bundled `ffi/` bindings (so a bare `import stdio;` finds
// <std_root>/ffi/stdio.spc). Returns the first path that exists, else the project-relative path. Owned.
fn resolve_import_file(
    dc: &mut DirCache,
    root_dir: str,
    alt_root: str,
    std_root: str,
    ast: &Ast,
    src: str,
    parts: NodeList,
) String {
    let root_rel = module_file_path(root_dir, ast, src, parts);
    if dc.exists(&root_rel) {
        return root_rel;
    }
    let root_idx = module_index_path(root_dir, ast, src, parts);
    if dc.exists(&root_idx) {
        return root_idx;
    }
    // Manifest convention fallback: tests/ and bench/ live beside src/, so a project-root-rooted
    // load still resolves the compiler's own modules (and vice versa) through the src/ alt root.
    if !alt_root.is_empty() {
        let alt_rel = module_file_path(alt_root, ast, src, parts);
        if dc.exists(&alt_rel) {
            return alt_rel;
        }
    }
    if std_root.is_empty() {
        return root_rel;
    }
    let std_rel = module_file_path(std_root, ast, src, parts);
    if dc.exists(&std_rel) {
        return std_rel;
    }
    let std_idx = module_index_path(std_root, ast, src, parts);
    if dc.exists(&std_idx) {
        return std_idx;
    }
    let ffi_base = join2(std_root, "ffi");
    let ffi_rel = module_file_path(&ffi_base, ast, src, parts);
    if dc.exists(&ffi_rel) {
        return ffi_rel;
    }
    // Last, a directory without an index file: an implicit index (`read_module`), named by the directory
    // and a '/'.
    for r in [root_dir, alt_root, std_root] {
        if !r.is_empty() {
            let f = module_file_path(r, ast, src, parts);
            let d = f.as_str().slice(0, f.len() - 4);
            if dc.listed(d) {
                let mut out = String::from_str(d);
                out.push_byte(b'/');
                return out;
            }
        }
    }
    return root_rel;
}

const fn is_import_ident(k: tt::TokenType) bool {
    return k == tt::TokenType::Identifier || k == tt::TokenType::Underscore || k == tt::TokenType::Static || k == tt::TokenType::StaticAssert || k == tt::TokenType::VaStart || k == tt::TokenType::VaArg || k == tt::TokenType::VaEnd;
}

fn import_rel_resolves(dc: &mut DirCache, root_dir: str, alt_root: str, std_root: str, rel: str, last: str) bool {
    let mut p = String::with_capacity(root_dir.len() + rel.len() + last.len() + 8);
    p.push_str(root_dir);
    p.push_byte(b'/');
    p.push_str(rel);
    p.push_str(".spc");
    if dc.exists(&p) {
        return true;
    }
    p.clear();
    p.push_str(root_dir);
    p.push_byte(b'/');
    p.push_str(rel);
    p.push_byte(b'/');
    p.push_str(last);
    p.push_str(".spc");
    if dc.exists(&p) {
        return true;
    }
    if !alt_root.is_empty() {
        p.clear();
        p.push_str(alt_root);
        p.push_byte(b'/');
        p.push_str(rel);
        p.push_str(".spc");
        if dc.exists(&p) {
            return true;
        }
    }
    if !std_root.is_empty() {
        p.clear();
        p.push_str(std_root);
        p.push_byte(b'/');
        p.push_str(rel);
        p.push_str(".spc");
        if dc.exists(&p) {
            return true;
        }
        p.clear();
        p.push_str(std_root);
        p.push_byte(b'/');
        p.push_str(rel);
        p.push_byte(b'/');
        p.push_str(last);
        p.push_str(".spc");
        if dc.exists(&p) {
            return true;
        }
        p.clear();
        p.push_str(std_root);
        p.push_str("/ffi/");
        p.push_str(rel);
        p.push_str(".spc");
        if dc.exists(&p) {
            return true;
        }
    }
    for r in [root_dir, alt_root, std_root] {
        if !r.is_empty() {
            p.clear();
            p.push_str(r);
            p.push_byte(b'/');
            p.push_str(rel);
            if dc.listed(&p) {
                return true;
            }
        }
    }
    return false;
}

// Lex `path` and extract top-level (brace-depth 0) `import` paths as `(rel, last)` pairs. Returns
// true when the file cannot be read or fails to lex (matching `imports_resolve`'s true-on-error).
fn extract_file_imports(
    path: str,
    recycled: &mut Vector<tok::Token>,
    out_rels: &mut Vector<String>,
    out_lasts: &mut Vector<String>,
) bool {
    let r = read_file(path);
    if r.is_none() {
        return true;
    }
    let mut src = r.unwrap();
    let mut lx = lexer::Lexer::new(&mut src, path);
    recycled.clear();
    lx.tokens = replace(recycled, Vector::<tok::Token>::new());
    lx.scan_tokens();
    let has_err = lx.has_errors();
    *recycled = lx.take_tokens();
    if has_err {
        return true;
    }
    let s = src.as_str();
    let n = recycled.len();
    let mut depth: i32 = 0;
    let mut i: usize = 0;
    while i < n {
        let k = recycled[i].kind();
        if k == tt::TokenType::LeftBrace {
            depth += 1;
            i += 1;
        } else if k == tt::TokenType::RightBrace {
            if depth > 0 {
                depth -= 1;
            }
            i += 1;
        } else if depth == 0 && k == tt::TokenType::Import {
            i += 1;
            if i < n && is_import_ident(recycled[i].kind()) {
                let mut rel = String::new();
                let mut last = String::new();
                loop {
                    let t = recycled[i];
                    let seg = s.slice(t.start() as usize, t.end() as usize);
                    if rel.len() != 0 {
                        rel.push_byte(b'/');
                    }
                    rel.push_str(seg);
                    last.clear();
                    last.push_str(seg);
                    i += 1;
                    if i + 1 < n && recycled[i].kind() == tt::TokenType::PathSeparator && is_import_ident(
                        recycled[i + 1].kind(),
                    ) {
                        i += 1;
                    } else {
                        break;
                    }
                }
                out_rels.push(rel);
                out_lasts.push(last);
            }
        } else {
            i += 1;
        }
    }
    return false;
}

// Exact parser fallback for `imports_resolve` sharing `dc`: called only when the fast lex scan
// sees an unresolved import, so parse errors still return true identically.
fn imports_resolve_parse(dc: &mut DirCache, path: str, root_dir: str, alt_root: str, std_root: str) bool {
    let r = read_file(path);
    if r.is_none() {
        return true;
    }
    let mut src = r.unwrap();
    let pr = parse_source_q(&mut src, path, false, Vector::<tok::Token>::new(), true);
    if !pr.ok {
        return true;
    }
    let a = &pr.ast;
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let n = a.at_const(a.list(items)[i as usize]);
        if n.kind == NodeKind::NODE_IMPORT {
            let f = resolve_import_file(dc, root_dir, alt_root, std_root, a, &src, n.as_data.import_decl.path);
            if !f.as_str().ends_with("/") && !dc.exists(&f) {
                return false;
            }
        }
    }
    return true;
}

struct ImpScanItem {
    skip: bool,
    rels: Vector<String>,
    lasts: Vector<String>,
}

struct ImpScanCtx {
    files: *const Vector<String>,
    out: *mut ImpScanItem,
    next: atm::Atomic<usize>,
    n: usize,
}

fn imp_scan_worker(ctx: *const ImpScanCtx) {
    let mut recycled = Vector::<tok::Token>::new();
    loop {
        let k = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if k >= unsafe (*ctx).n {
            return;
        }
        let f = unsafe (*(*ctx).files).at(k).as_str();
        let slot = unsafe &mut *((*ctx).out + k);
        slot.skip = extract_file_imports(f, &mut recycled, &mut slot.rels, &mut slot.lasts);
    }
}

/// Batch version of `imports_resolve`: lex-extracts top-level imports across `jobs` workers and
/// resolves them against one shared directory cache, falling back to full parsing only on a miss.
pub(package) fn imports_resolve_batch(files: &Vector<String>, root_dir: str, alt_root: str, std_dir: str, jobs: u32) Vector<
    bool
> {
    let n = files.len();
    let mut ok = Vector::<bool>::with_capacity(n);
    if n == 0 {
        return ok;
    }
    let mut items = Vector::<ImpScanItem>::with_capacity(n);
    for _ in 0..n {
        items.push(ImpScanItem { skip: false, rels: Vector::<String>::new(), lasts: Vector::<String>::new() });
    }
    let mut nw = if jobs == 0 {
        1usize
    } else {
        jobs as usize
    };
    if nw > n {
        nw = n;
    }
    let ctx = ImpScanCtx { files: files, out: items.index_mut(0), next: atm::Atomic::<usize>::new(0), n: n };
    if nw > 1 {
        prt::set_stack_size(8usize << 20);
        prt::set_worker_count(nw);
        let wg = psy::WaitGroup::new();
        let ctx_addr = ((&ctx) as *const ImpScanCtx) as usize;
        for _ in 1..nw {
            wg.add(1);
            let wgc = wg.clone();
            launch || {
                imp_scan_worker(ctx_addr as *const ImpScanCtx);
                wgc.done();
            };
        }
        imp_scan_worker(&ctx);
        wg.wait_masked();
    } else {
        imp_scan_worker(&ctx);
    }
    let mut dc = DirCache {};
    let std_root = dirname_of(std_dir);
    for k in 0..n {
        let it = items.at(k);
        if it.skip {
            ok.push(true);
            continue;
        }
        let mut all_ok = true;
        for j in 0..it.rels.len() {
            if !import_rel_resolves(&mut dc, root_dir, alt_root, std_root, &it.rels[j], &it.lasts[j]) {
                all_ok = false;
                break;
            }
        }
        if !all_ok {
            all_ok = imports_resolve_parse(&mut dc, files.at(k).as_str(), root_dir, alt_root, std_root);
        }
        ok.push(all_ok);
    }
    return ok;
}

/// Whether every import of the module in file `path` names a file a load rooted at `root_dir` (alt
/// root `alt_root`, std/ in `std_dir`) finds, as `resolve_import_file` searches; true when the file
/// does not read, lex or parse (the load reports it).
pub(package) fn imports_resolve(path: str, root_dir: str, alt_root: str, std_dir: str) bool {
    let mut recycled = Vector::<tok::Token>::new();
    let mut rels = Vector::<String>::new();
    let mut lasts = Vector::<String>::new();
    if extract_file_imports(path, &mut recycled, &mut rels, &mut lasts) {
        return true;
    }
    let mut dc = DirCache {};
    let std_root = dirname_of(std_dir);
    for j in 0..rels.len() {
        if !import_rel_resolves(&mut dc, root_dir, alt_root, std_root, &rels[j], &lasts[j]) {
            return imports_resolve_parse(&mut dc, path, root_dir, alt_root, std_root);
        }
    }
    return true;
}

// Lex + parse one module's source into an Ast, printing diagnostics. ok=false on a lex/parse error.
fn parse_source(source: &mut String, file: str, bootstrap_tags: bool, recycled: Vector<tok::Token>) ParseResult {
    return parse_source_q(source, file, bootstrap_tags, recycled, false);
}

fn parse_source_q(source: &mut String, file: str, bootstrap_tags: bool, recycled: Vector<tok::Token>, quiet: bool) ParseResult {
    let mut lx = lexer::Lexer::new(source, file);
    // Adopt the recycled capacity (caller passes it cleared).
    lx.tokens = recycled;
    lx.scan_tokens();
    if lx.has_errors() {
        if !quiet {
            lx.log_errors();
        }
        return ParseResult { ast: Ast::new(0), ok: false, tokens: lx.take_tokens() };
    }
    let toks = lx.take_tokens();
    let vectors = lx.vectors;
    let src = source.as_str(); // padding lives past len -> invisible to the parser
    let mut ps = parser::Parser::new(toks, src, file);
    ps.set_bootstrap_tags(bootstrap_tags);
    ps.build_ast();
    if ps.has_errors() {
        if !quiet {
            ps.log_errors();
        }
        return ParseResult { ast: Ast::new(0), ok: false, tokens: ps.take_tokens() };
    }
    let mut out = ps.take_ast();
    // Seed the type tables at load: builtin TypeIds are positional (b + 1), and the constant
    // engine may read a module's pool BEFORE its typecheck (a const initializer demanded by an
    // importer). The checker's init_types re-seeds identically.
    out.init_types();
    out.names_vectors = vectors;
    return ParseResult { ast: out, ok: true, tokens: ps.take_tokens() };
}

// Package construction + module loading.

const fn norm_std_path(p: str) str {
    return if p.starts_with("__std::") {
        p.slice(2, p.len())
    } else {
        p
    };
}

fn full_std_env() String {
    let raw = stdlib::getenv("SC_PROVE_FULL_STD");
    if raw == null {
        return String::new();
    }
    return String::from_str(unsafe str::from_cstr(raw));
}

fn full_std_is_list(env: str) bool {
    return env.find("std::") >= 0;
}

fn full_std_matches(env: str, path: str) bool {
    if env.len() == 0 {
        return false;
    }
    if !full_std_is_list(env) {
        return true;
    }
    let want = norm_std_path(path);
    for part in env.split(",") {
        let mut s: usize = 0;
        let mut e = part.len();
        while s < e && part.byte_at(s) == b' ' {
            s += 1;
        }
        while e > s && part.byte_at(e - 1) == b' ' {
            e -= 1;
        }
        if e > s && norm_std_path(part.slice(s, e)) == want {
            return true;
        }
    }
    return false;
}

/// True when `SC_PROVE_FULL_STD` is non-empty (either `1` for all `std` modules or a comma-separated
/// `std::...` module list).
pub(package) fn full_std_active() bool {
    return full_std_env().len() != 0;
}

// Worker count for parallel module discovery: 1 = the serial reference loader; 0 or >= 2 lets
// speculative parse tasks run on the coroutine pool. Set by the DRIVER before package_load; the
// LSP and library users keep the serial default (overlaid loads always stay serial).
static mut G_LOAD_JOBS: u32 = 1;

// The instruction set and features of every package `Package::new` makes; arch -1: the host's. The
// lint driver sets them from `--arch` and `--target-feature` before its loads.
static mut G_ARCH: i32 = -1;
static mut G_FEATURES: cf::CpuFeatureSet = cf::CpuFeatureSet { w: [0, 0] };

/// Set the instruction set and features of the packages loaded from now on.
pub(package) fn set_load_target(arch: i32, features: cf::CpuFeatureSet) {
    unsafe G_ARCH = arch;
    unsafe G_FEATURES = features;
}

/// Set the worker count for parallel module loading (1 = serial; 0 = one per CPU) before the first
/// load. It is the task pool's worker count too: the load launches the pool's first tasks, and the
/// analysis that follows runs on the same pool.
pub(package) fn set_load_jobs(j: u32) {
    unsafe G_LOAD_JOBS = j;
    // Compiler tasks recurse deeply (parser, checker); reserve thread-sized task stacks BEFORE the
    // pool's first launch (a later call is ignored), with one worker too: a serial load leaves later
    // phases to start the pool.
    prt::set_stack_size(8usize << 20);
    if j != 1 {
        prt::set_worker_count(j as usize);
    }
}

// One speculative parse unit: filled by a worker task; imports are collected and resolved by the
// coordinator as each unit finishes (the dir cache is a serial memo), and ids are assigned afterwards
// by a serial DFS replay, so module identity is byte-for-byte the recursive loader's.
pub(package) struct PUnit {
    pub(package) path: String,
    pub(package) file: String,
    pub(package) source: String,
    pub(package) src_id: u64,
    pub(package) mtime: i64,
    pub(package) ast: Ast,
    pub(package) ok: bool,
    pub(package) resolved: bool, // `file` is what resolve_import_file gives for `path`
    pub(package) child_paths: Vector<String>,
    pub(package) child_files: Vector<String>,
    pub(package) child_offs: Vector<u32>, // where each import is written (IMPORT_OFF_NONE: a keyword's dependency)
    pub(package) log: String, // the errors its imports gave (`std_shadowed`), printed when it gets its id
    pub(package) next: u32, // the previous unit whose path hashes alike, or SYM_NONE
}

// The units of one parallel load, each in a box of its own so a task's unit stays in place while the
// vector grows, and `heads`: a path hash -> the newest unit with that hash.
pub(package) struct PUnits {
    pub(package) units: Vector<Box<PUnit>>,
    pub(package) heads: Map<u64, u32>,
}

extend PUnits {
    // Append the unit for `path`, read from `file`; `resolved` as PUnit.resolved.
    fn push(self: &mut Self, path: str, file: str, resolved: bool) {
        let h = fnv(path);
        let next = switch self.heads.get(&h) {
            Some(u) => *u,
            None => SYM_NONE,
        };
        self.heads.insert(h, self.units.len() as u32);
        self.units.push(
            Box::<PUnit>::new(
                PUnit {
                    path: String::from_str(path),
                    file: String::from_str(file),
                    source: String::new(),
                    src_id: 0,
                    mtime: 0,
                    ast: Ast::new(0),
                    ok: false,
                    resolved: resolved,
                    child_paths: Vector::<String>::new(),
                    child_files: Vector::<String>::new(),
                    child_offs: Vector::<u32>::new(),
                    log: String::new(),
                    next: next,
                },
            ),
        );
    }

    // The index of the unit for `path`, or `units.len()`.
    fn find(self: &Self, path: str) usize {
        let mut u = switch self.heads.get(&fnv(path)) {
            Some(h) => *h,
            None => SYM_NONE,
        };
        while u != SYM_NONE {
            if self.units.at(u as usize).path.as_str() == path {
                return u as usize;
            }
            u = self.units.at(u as usize).next;
        }
        return self.units.len();
    }

    // The parse task of unit `k`, which reports to `done`.
    const fn task(self: &mut Self, k: usize, tags: bool, done: *const PDone, toks: *mut Vector<tok::Token>) PParse {
        return PParse {
            u: self.units.index_mut(k).deref_mut(),
            k: k as u32,
            tags: tags,
            done: done,
            toks: toks,
            ov_ptr: null,
            ov_len: 0,
            has_ov: false,
        };
    }
}

struct PfCtx {
    p: *mut Package,
    next: *const atm::Atomic<usize>,
    n: usize,
    target: i32,
}

// The units whose parse tasks finished, in the order they finished, for the discovery's coordinator.
struct PDone {
    pub(package) m: psy::Mutex<Vector<u32>>,
    pub(package) cv: psy::Condvar,
}

// One module on the serial loader's depth-first stack: its unloaded imports and the next to load.
// The offset of an import a keyword implies (`launch`, `select`, `parallel for`, `@blocking`): it is
// written nowhere.

struct LoadFrame {
    pub(package) owner: i32, // the importing module
    pub(package) paths: Vector<String>,
    pub(package) files: Vector<String>,
    pub(package) offs: Vector<u32>, // where each import is written (IMPORT_OFF_NONE: a keyword's dependency)
    pub(package) next: usize,
}

struct PParse {
    pub(package) u: *mut PUnit,
    pub(package) k: u32,
    pub(package) tags: bool,
    pub(package) done: *const PDone,
    pub(package) toks: *mut Vector<tok::Token>,
    pub(package) ov_ptr: *const u8,
    pub(package) ov_len: usize,
    pub(package) has_ov: bool,
}

// The unit is boxed, so it stays in place for the task's lifetime, and each task owns exactly one unit;
// the coordinator keeps `done` until every task has finished.
unsafe extend PParse as Send {}

/// A user closure read and parsed while the prelude stage checks (`Package::spec_user`): its units, and
/// the package it loads against, a copy of the prelude's module table, which holds its dir cache.
pub(package) struct UserSpec {
    pub(package) v: Package,
    pub(package) units: PUnits,
    pub(package) wg: psy::WaitGroup,
}

extend UserSpec {
    /// A spec that loads nothing.
    pub(package) fn new() Box<UserSpec> {
        return Box::<UserSpec>::new(UserSpec { v: Package::new(), units: PUnits {}, wg: psy::WaitGroup::new() });
    }

    /// Wait for the tasks of the load.
    pub(package) fn join(self: &Self) {
        self.wg.wait_masked();
    }
}

struct SpecTask {
    pub(package) s: *mut UserSpec,
    pub(package) target: i32,
}

// The spec is boxed and joined before it drops; until then only the task reaches its package.
unsafe extend SpecTask as Send {}

// Parse the unit of `t`, then report it to the coordinator.
fn par_parse_task(t: PParse) {
    par_parse_one(t);
    let d = unsafe &*t.done;
    let mut g = d.m.lock();
    g.get_mut().push(t.k);
    d.cv.notify_one();
}

fn par_parse_one(t: PParse) {
    let u = unsafe &mut *t.u;
    if t.has_ov {
        let mut s = String::with_capacity(t.ov_len + lexer::SOURCE_PAD);
        if t.ov_len != 0 {
            s.push_str(unsafe str::from_raw(t.ov_ptr, t.ov_len));
        }
        s.pad_nul(lexer::SOURCE_PAD);
        u.src_id = dutil::str_id(&s);
        u.mtime = 0;
        u.source = s;
    } else {
        switch read_module(&u.path, &u.file, &mut u.mtime, &mut u.src_id) {
            Some(sx) => {
                u.source = sx;
            },
            None => {
                u.ok = false;
                return;
            },
        }
    }
    let mut recycled = replace(unsafe &mut *t.toks, Vector::<tok::Token>::new());
    recycled.clear();
    let mut parsed = parse_source_q(&mut u.source, &u.file, t.tags, recycled, true);
    let mut ret_toks = replace(&mut parsed.tokens, Vector::<tok::Token>::new());
    ret_toks.clear();
    *unsafe &mut *t.toks = ret_toks;
    if !parsed.ok {
        u.ok = false;
        return;
    }
    u.ast = replace(&mut parsed.ast, Ast::new(0));
    u.ok = true;
}

/// Load `root_file` and, transitively, every module it imports, then append the std prelude found under
/// `std_dir` (empty skips it). Diagnostics are printed as encountered. Returns a Package (check `.ok`).
pub(package) fn package_load(root_file: str, std_dir: str, bootstrap_tags: bool, target: i32) Package {
    return package_load_rooted(root_file, dirname_of(root_file), "", std_dir, bootstrap_tags, target);
}

/// Like package_load, but imports resolve against an explicit package root instead of the root
/// file's own directory (`super-c lint <dir>` lints nested package files in their true package).
pub(package) fn package_load_rooted(
    root_file: str,
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    bootstrap_tags: bool,
    target: i32,
) Package {
    ts_init();
    return package_load_overlaid(
        root_file,
        root_dir,
        alt_dir,
        std_dir,
        bootstrap_tags,
        target,
        Vector::<String>::new(),
        Vector::<String>::new(),
    );
}

/// Like package_load_rooted, with in-memory source overlays (see Package.overlay_files). Takes ownership
/// of both parallel vectors.
pub(package) fn package_load_overlaid(
    root_file: str,
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    bootstrap_tags: bool,
    target: i32,
    overlay_files: Vector<String>,
    overlay_texts: Vector<String>,
) Package {
    let mut p = package_base(root_dir, alt_dir, std_dir, overlay_files, overlay_texts);
    p.load_root(root_file, std_dir, bootstrap_tags, target);
    return p;
}

/// The real path of file `path`, or empty when it does not resolve.
pub(package) fn real_path_of(path: str) String {
    return fs::realpath(path).unwrap_or(String::new());
}

/// An empty package with its import roots, for a driver that sets the build settings (`arch`,
/// `test_build`, `profile`) before `load_root`: the prelude's build-constant module spells them.
pub(package) fn package_new(root_dir: str, alt_dir: str, std_dir: str) Package {
    ts_init();
    return package_base(root_dir, alt_dir, std_dir, Vector::<String>::new(), Vector::<String>::new());
}

/// Prelude-only package (import roots set, no root module): the batch `lint` driver and the LSP's
/// workspace batch load_module each listed file into it afterwards, so every file shares one closure
/// instead of reloading its own. Takes ownership of the overlay vectors (empty for CLI use).
pub(package) fn package_load_prelude(
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    target: i32,
    overlay_files: Vector<String>,
    overlay_texts: Vector<String>,
) Package {
    return package_load_prelude_as(root_dir, alt_dir, std_dir, target, false, overlay_files, overlay_texts);
}

/// `package_load_prelude` for a test build when `test_build` (the TEST build constant).
pub(package) fn package_load_prelude_as(
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    target: i32,
    test_build: bool,
    overlay_files: Vector<String>,
    overlay_texts: Vector<String>,
) Package {
    let mut p = package_base(root_dir, alt_dir, std_dir, overlay_files, overlay_texts);
    p.test_build = test_build;
    p.load_prelude(std_dir, target, false);
    p.seed_core();
    p.bind_types();
    return p;
}

// An empty package with its import roots and source overlays set.
fn package_base(root_dir: str, alt_dir: str, std_dir: str, overlay_files: Vector<String>, overlay_texts: Vector<String>) Package {
    let mut p = Package::new();
    p.overlay_files = overlay_files;
    p.overlay_texts = overlay_texts;
    p.root_dir = String::from_str(root_dir);
    p.alt_root = String::from_str(alt_dir);
    if std_dir.len() != 0 {
        p.std_root = String::from_str(dirname_of(std_dir));
    }
    return p;
}

/// `file` spelled from `std_root` when it is a file of the std tree in use (`std/` or `ffi/` under
/// `std_root`, whose real path is `std_real`, "" for none), as the package's imports name it; else "".
pub(package) fn std_tree_file(file: str, std_root: str, std_real: str) String {
    if std_real.len() == 0 {
        return String::new();
    }
    let rf = real_path_of(file);
    if rf.len() <= std_real.len() + 5 || !rf.as_str().starts_with(std_real) || rf.as_str().byte_at(std_real.len()) != b'/' {
        return String::new();
    }
    let rel = rf.as_str().slice(std_real.len() + 1, rf.len());
    if !rel.starts_with("std/") && !rel.starts_with("ffi/") {
        return String::new();
    }
    return join2(std_root, rel);
}

/// Batch-listed `file`'s module path (`batch_mod_path`) and the file to load it from. A file of the std
/// tree in use (`std_tree_file`) is the module its imports name there (`std::vec`), at the file they
/// name it by, wherever the package roots: a workspace that holds the std it builds with checks those
/// files as std. A file the roots already name so (the std at the package root) keeps its spelling.
pub(package) fn batch_module(file: str, root: str, alt: str, std_root: str, std_real: str) (String, String) {
    let mp = batch_mod_path(file, root, alt);
    if !mp.as_str().starts_with("std::") && !mp.as_str().starts_with("ffi::") {
        let f = std_tree_file(file, std_root, std_real);
        if f.len() != 0 {
            return (batch_mod_path(&f, std_root, ""), f);
        }
    }
    return (mp, String::from_str(file));
}

/// A batch-listed file's canonical module path: relative to the alt root when under it (the spelling
/// manifest imports must use: the alt root has no index form), else to the package root, `/` -> `::`.
/// A root-level index file (<root>/x/x.spc with no <root>/x.spc beside it) collapses to `x`, mirroring
/// module_index_path, so imports of it dedup against the listed copy.
pub(package) fn batch_mod_path(file: str, root: str, alt: str) String {
    let mut rel = file;
    if rel.len() > 2 && rel.byte_at(0) == b'.' && rel.byte_at(1) == b'/' {
        rel = rel.slice(2, rel.len());
    }
    let mut from_alt = false;
    if alt.len() != 0 && rel.len() > alt.len() && rel.starts_with(alt) && rel.byte_at(alt.len()) == b'/' {
        rel = rel.slice(alt.len() + 1, rel.len());
        from_alt = true;
    } else if root.len() > 1 && rel.len() > root.len() && rel.starts_with(root) && rel.byte_at(root.len()) == b'/' {
        rel = rel.slice(root.len() + 1, rel.len());
    }
    let mut end = rel.len();
    if rel.ends_with(".spc") {
        end = end - 4;
    }
    let mut ls: i64 = -1;
    let mut pv: i64 = -1;
    for i in 0..end {
        if rel.byte_at(i) == b'/' {
            pv = ls;
            ls = i as i64;
        }
    }
    // The index collapse mirrors module_index_path, which only ever probes the PACKAGE root:
    // an alt-rooted `a/a.spc` is imported as `a::a`, so collapsing it would fork a duplicate module.
    if !from_alt && ls >= 0 && rel.slice(ls as usize + 1, end) == rel.slice((pv + 1) as usize, ls as usize) {
        let mut sib = String::from_str(file.slice(0, file.len() - rel.len() + ls as usize));
        sib.push_str(".spc");
        let sf = stdio::fopen(&sib, "rb");
        if sf == null {
            end = ls as usize;
        } else {
            unsafe stdio::fclose(sf);
        }
    }
    let mut out = String::new();
    for i in 0..end {
        if rel.byte_at(i) == b'/' {
            out.push_str("::");
        } else {
            out.push_byte(rel.byte_at(i));
        }
    }
    return out;
}

/// Like package_load, but the root module is an in-memory source STRING (path "main"), with no user-import
/// recursion. The source lexes first, as a real build loads its root before the prelude, so whether it
/// names a vector decides the vector backend; the module is appended LAST, after the prelude: the user
/// module is always `p.modules.len() - 1`. Honors `set_load_target` when set, else the host arch.
pub(package) fn package_from_source(src: str, std_dir: str, target: i32) Package {
    if unsafe G_ARCH >= 0 {
        let mut p = prelude_package_for(std_dir, target, unsafe G_ARCH, unsafe G_FEATURES, source_names_vectors(src));
        p.add_source_module(src, target);
        return p;
    }
    return package_from_source_arch(src, std_dir, target, unsafe shim::sc_host_arch());
}

/// `package_from_source` for instruction set `arch` (loader arch codes) with its baseline features.
pub(package) fn package_from_source_arch(src: str, std_dir: str, target: i32, arch: i32) Package {
    let mut p = prelude_package_arch(std_dir, target, arch, source_names_vectors(src));
    p.add_source_module(src, target);
    return p;
}

/// Whether in-memory source `src` names a vector (`Ast.names_vectors`), which decides whether its
/// prelude loads the vector backend; false when it does not lex.
pub(package) fn source_names_vectors(src: str) bool {
    let mut source = String::from_str(src);
    let mut lx = lexer::Lexer::new(&mut source, "<harness>");
    lx.scan_tokens();
    return !lx.has_errors() && lx.vectors;
}

/// The package `package_from_source_arch` builds before its source module joins: the std prelude for
/// `target` and instruction set `arch`, with the vector backend when `vectors` (the source names a
/// vector). `Package::add_source_module` appends the source.
pub(package) fn prelude_package_arch(std_dir: str, target: i32, arch: i32, vectors: bool) Package {
    return prelude_package_for(std_dir, target, arch, tgt::baseline(target, arch), vectors);
}

fn prelude_package_for(std_dir: str, target: i32, arch: i32, features: cf::CpuFeatureSet, vectors: bool) Package {
    let mut p = package_base(".", "", std_dir, Vector::<String>::new(), Vector::<String>::new());
    p.arch = arch;
    p.features = features;
    p.load_prelude(std_dir, target, vectors);
    p.seed_core();
    p.bind_types();
    p.platform_filter(target);
    return p;
}

// Append the `str::hash` of every identifier of `src[lo..hi]` to `out` (a word that starts with a
// digit is a number, not a name).
fn bc_scan_names(src: str, lo: u32, hi: u32, out: &mut Vector<u64>) {
    let mut i = lo as usize;
    while i < hi as usize {
        let c = src[i];
        if !bc_name_byte(c) {
            i += 1;
            continue;
        }
        let st = i;
        while i < hi as usize && bc_name_byte(src[i]) {
            i += 1;
        }
        if c < b'0' || c > b'9' {
            out.push(fnv(src.slice(st, i)));
        }
    }
}

const fn bc_name_byte(c: u8) bool {
    return c == b'_' || c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9';
}

/// Whether module `path` is part of the runtime: std::parallel, its platform substrate `sc_runtime`, and
/// the runtime every program links (`std::rt`). Their loops never tick and their calls carry no
/// cancellation edge of a task: they hold spinlocks, OS locks and signal handlers that a preemption or an
/// unwind must not cross.
pub(package) const fn runtime_path(path: str) bool {
    return path.starts_with("std::parallel") || path.starts_with("std::rt::") || path == "sc_runtime";
}

/// The final path component of `path` (a view into it): "dir/std/string.spc" -> "string.spc".
pub(package) const fn basename_of(path: str) str {
    let mut k = path.len();
    while k > 0 && path[k - 1] != b'/' {
        k -= 1;
    }
    return path.slice(k, path.len());
}

/// One sortable image of a batch record with its children as final ids: kind, qualifier, module
/// and the payload words, compared lexicographically (`pub_key_cmp`). Two distinct records never
/// compare equal: the words hold every field the record's identity has.
struct PubKey {
    pub(package) w: [u64; 11],
    pub(package) idx: u32,
    pub(package) rec: Ty, // the record with every child final, inserted in key order
}

const fn pub_key_cmp(a: &PubKey, b: &PubKey) i32 {
    for i in 0..11 {
        let x = a.w[i];
        let y = b.w[i];
        if x != y {
            return pick(x < y, -1, 1);
        }
    }
    return 0;
}

// Collect the provisional child batch indices of batch record `b` into `out`, returning the count.
const fn pub_child_ids(batch: &TypePool, b: usize, out: &mut [u32; 10]) usize {
    let y = batch.at(b);
    let k = y.kind;
    let mut n: usize = 0;
    let mut raw: [TypeId; 10] = [[0] = 0];
    let mut nr: usize = 0;
    if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
        raw[nr] = y.as_data.elem;
        nr += 1;
    } else if y.arr_like() {
        raw[nr] = y.as_data.arr.elem;
        nr += 1;
        if y.arr_sym() {
            raw[nr] = y.as_data.arr.len;
            nr += 1;
        }
    } else if k == TypeKind::TYPE_FIELD_PROJECTION {
        raw[nr] = y.as_data.proj.owner;
        nr += 1;
    } else if k == TypeKind::TYPE_PATTERN {
        raw[nr] = y.as_data.arr.elem;
        raw[nr + 1] = y.as_data.arr.len;
        nr += 2;
    } else if y.rec() != NO_REC && (y.rec() & TYPE_PROV) != 0 {
        let it = batch.instance((y.rec() & TYPE_PROV_MASK) as usize);
        for q in 0..it.n {
            raw[nr] = it.args[q as usize];
            nr += 1;
        }
    }
    if y.has_pat() {
        raw[nr] = y.pat();
        nr += 1;
    }
    for i in 0..nr {
        let t = raw[i];
        if (t & TYPE_PROV) != 0 {
            out[n] = t & TYPE_PROV_MASK;
            n += 1;
        }
    }
    return n;
}

// The depth of batch record `b`: 1 + the deepest batch child, 0 for a record whose children are all
// final (`depth` holds the answers for the smaller batch ids).
const fn pub_depth(batch: &TypePool, depth: &Vector<u32>, b: usize) u32 {
    let mut kids: [u32; 10] = [[0] = 0];
    let n = pub_child_ids(batch, b, &mut kids);
    let mut d: u32 = 0;
    for i in 0..n {
        d = d.max(depth[kids[i] as usize] + 1);
    }
    return d;
}

// Push the batch children of batch record `b`.
fn pub_children(batch: &TypePool, b: usize, out: &mut Vector<u32>) {
    let mut kids: [u32; 10] = [[0] = 0];
    let n = pub_child_ids(batch, b, &mut kids);
    for i in 0..n {
        out.push(kids[i]);
    }
}

// A batch child as its final id (numbered already: lower depth).
const fn pub_fin(fin: &Vector<TypeId>, t: TypeId) TypeId {
    if (t & TYPE_PROV) == 0 {
        return t;
    }
    return fin[(t & TYPE_PROV_MASK) as usize];
}

// Batch record `b` with every child final; a batch instance record is moved into the package table
// on first use (`ifin`).
fn pub_final_rec(batch: &TypePool, fin: &Vector<TypeId>, ifin: &mut Vector<u32>, g: &mut TypePool, b: usize) Ty {
    let mut y = *batch.at(b);
    let k = y.kind;
    if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
        y.as_data.elem = pub_fin(fin, y.as_data.elem);
    } else if y.arr_like() {
        y.as_data.arr.elem = pub_fin(fin, y.as_data.arr.elem);
        if y.arr_sym() {
            y.as_data.arr.len = pub_fin(fin, y.as_data.arr.len);
        }
    } else if k == TypeKind::TYPE_FIELD_PROJECTION {
        y.as_data.proj.owner = pub_fin(fin, y.as_data.proj.owner);
    } else if k == TypeKind::TYPE_PATTERN {
        y.as_data.arr.elem = pub_fin(fin, y.as_data.arr.elem);
        y.as_data.arr.len = pub_fin(fin, y.as_data.arr.len);
    } else if y.rec() != NO_REC && (y.rec() & TYPE_PROV) != 0 {
        let bi = (y.rec() & TYPE_PROV_MASK) as usize;
        if ifin[bi] == 0xFFFFFFFFu32 {
            let mut it = *batch.instance(bi);
            for q in 0..it.n {
                it.args[q as usize] = pub_fin(fin, it.args[q as usize]);
            }
            ifin[bi] = g.insert_inst(&it);
        }
        y.set_rec(ifin[bi]);
    }
    if y.has_pat() {
        y.as_data.pat.slot = pub_fin(fin, y.pat());
    }
    return y;
}

fn pub_key(batch: &TypePool, fin: &Vector<TypeId>, ifin: &mut Vector<u32>, g: &mut TypePool, b: usize) PubKey {
    let y = pub_final_rec(batch, fin, ifin, g, b);
    let mut k = PubKey { w: [[0] = 0u64], idx: b as u32, rec: y };
    k.w[0] = y.kind as u64 << 56 | y.qualifier as u64 << 48 | y.module as u64 << 32 | y.pat() as u64;
    let kd = y.kind;
    if kd == TypeKind::TYPE_POINTER || kd == TypeKind::TYPE_REFERENCE || kd == TypeKind::TYPE_SLICE {
        k.w[1] = y.as_data.elem;
    } else if y.arr_like() || kd == TypeKind::TYPE_PATTERN {
        k.w[1] = y.as_data.arr.elem;
        k.w[2] = y.as_data.arr.len;
    } else if kd == TypeKind::TYPE_FIELD_PROJECTION {
        k.w[1] = y.as_data.proj.owner;
        k.w[2] = y.as_data.proj.binder;
    } else if y.rec() != NO_REC {
        let it = g.instance(y.rec() as usize);
        k.w[1] = it.module as u64 << 40 | it.decl as u64 << 8 | it.n as u64;
        for q in 0..it.n {
            k.w[2 + q as usize] = it.args[q as usize];
        }
        k.w[10] = if y.fn_inst() {
            y.as_data.fnp.decl
        } else {
            it.lts
        };
    } else if kd == TypeKind::TYPE_CONST {
        k.w[1] = y.as_data.value as u64;
    } else {
        k.w[1] = y.as_data.decl; // decl, builtin, or the const-expression form index
    }
    return k;
}

// A provisional child of the record at pool index `i`: it must precede it in the same pool.
fn pub_child(map: &Vector<TypeId>, t: TypeId, i: usize) TypeId {
    if (t & TYPE_PROV) == 0 {
        return t;
    }
    let pi = (t & TYPE_PROV_MASK) as usize;
    if pi >= i || pi >= map.len() {
        eprintln("fatal: provisional type {} references a later or foreign provisional type {}", i, pi);
        unsafe stdlib::exit(1);
    }
    return map[pi];
}

/// The variance of an aggregate's parameters, for `Package::lt_walk`.
pub(package) interface SlotVariance {
    /// The variance (`V_*`) of slot `i` (its lifetime parameters, then its type parameters) of
    /// declaration `d` of module `m`.
    fn slot_variance(self: &mut Self, m: ModuleId, d: NodeId, i: u32) u32;
}

/// Every slot invariant: for a walk that reads only positions and reference flags.
pub(package) struct Invariant {}

extend Invariant as SlotVariance {
    fn slot_variance(self: &mut Self, m: ModuleId, d: NodeId, i: u32) u32 {
        return V_INVARIANT;
    }
}

// Flags `f` of a position under a slot of variance `v`: a bivariant slot (one its declaration does
// not use) counts as invariant.
const fn ltf_vary(f: u8, v: u32) u8 {
    if (f & LTF_INV) != 0 || v != V_COVARIANT && v != V_CONTRAVARIANT {
        return f & ~LTF_CONTRA | LTF_INV;
    }
    if v == V_CONTRAVARIANT {
        return f ^ LTF_CONTRA;
    }
    return f;
}

extend Package {
    /// Whether module `m` is a runtime module: the runtime every program links, a test build's runner, a
    /// `-fblock-counts` build's counts writer, or wasm's C library. None is a program module: its symbols always take their module prefix, it shadows
    /// no name, its allocations are not tracked, and its extern headers stay out of the forward header.
    pub(package) const fn is_rt(self: &Self, m: i32) bool {
        return m >= 0 && (m == self.rt_module || m == self.rt_test || m == self.rt_counts || m == self.rt_branch_hints || m == self.rt_sampler || m == self.rt_builtins || self.is_libc(
            m,
        ));
    }

    /// Whether module `m` is a std module that only prelude modules import, directly or through other
    /// such modules (`std::spec::seq` for `Vector`'s `view`): part of the prelude, not of the program.
    /// Its symbols always take their module prefix, it does not count as a program module (the one
    /// program module's symbols take none), and it emits only what live code names.
    pub(package) const fn prelude_dep(self: &Self, m: usize) bool {
        let d = &self.idx().pl_dep;
        return m < d.len() && d[m];
    }

    /// Whether the borrow pass lowers module `m`'s bodies only where the build reaches them
    /// (`driver::emit::bc_std_closure`), and the instance graph seeds only those: a std prelude module
    /// other than a runtime one, under `lazy_std`. A runtime module's symbols are linked by name, not
    /// reached by a call. A lazy module's other bodies keep their syntax, and the stage that needs one
    /// lowers it.
    pub(package) const fn bc_lazy(self: &Self, m: usize) bool {
        return self.lazy_std && (self.modules.at(m).prelude || self.prelude_dep(m)) && !(m < self.full_std_mask.len() && self.full_std_mask[m]) && !self.is_rt(
            m as i32,
        ) && m as i32 != self.rt_lanes;
    }

    /// Configure `lazy_std` and `full_std_mask` from `SC_PROVE_FULL_STD`: unset/empty keeps all
    /// prelude modules lazy; a comma-separated `std::...` list forces only those modules non-lazy;
    /// any other non-empty value (such as `1`) forces every prelude module non-lazy.
    pub(package) fn init_full_std(self: &mut Self) {
        self.full_std_mask.clear();
        let env = full_std_env();
        if env.len() == 0 {
            self.lazy_std = true;
            return;
        }
        if !full_std_is_list(&env) {
            self.lazy_std = false;
            return;
        }
        self.lazy_std = true;
        let n = self.modules.len();
        self.full_std_mask.resize_default(n);
        for m in 0..n {
            if full_std_matches(&env, &self.modules.at(m).path) {
                self.full_std_mask.set(m, true);
            }
        }
    }

    /// Whether `d` is a spec function or a lemma: ghost code, whose body no build runs.
    pub(package) const fn ghost_fn(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.module_ast_const(d.module);
        return a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_ghost();
    }

    /// Whether module `m` belongs to the standard library: a prelude file, or a module of `std::`.
    pub(package) const fn in_std(self: &Self, m: usize) bool {
        let pth = self.modules.at(m).path.as_str();
        return pth.starts_with("std::") || pth.starts_with("__std::");
    }

    /// File path of module `m` for runtime `assert` messages: strips `std_root` on `std` modules so
    /// binaries do not embed the host checkout path.
    pub(package) const fn assert_file(self: &Self, m: usize) str {
        let f = self.modules.at(m).file.as_str();
        let sr = self.std_root.as_str();
        if self.in_std(m) && sr.len() != 0 && f.len() > sr.len() && f.starts_with(sr) {
            let sep = f.byte_at(sr.len());
            if sep == b'/' || sep == b'\\' {
                return f.slice(sr.len() + 1, f.len());
            }
        }
        return f;
    }

    /// Whether module `m` is wasm's C library (`std::rt::libc` or `std::rt::libm`): its units compile
    /// alone, with `-fno-builtin` (the C tree's `__units_nobuiltin`, `driver::emit` `c_build_files`).
    pub(package) const fn is_libc(self: &Self, m: i32) bool {
        return m >= 0 && (m == self.rt_libc || m == self.rt_libm);
    }

    /// The number of lifetime parameters declaration `d` of module `m` declares (`a` is the
    /// reading module's tree, whose tables may not be in the module table yet).
    pub(package) fn decl_nlt(self: &Self, a: &Ast, m: ModuleId, d: NodeId) u32 {
        if d == NODE_NONE {
            return 0;
        }
        if m == a.module {
            return a.lifetimes_of(d).len;
        }
        return self.modules.at(m as usize).ast.get_ref().lifetimes_of(d).len;
    }

    /// Append the flags (`LTF_*`) of the lifetime positions of type `t` (read through `a`) in walk
    /// order: a reference, a slice and a borrowed `dyn` hold one ahead of what they point at; a
    /// struct, an enum, an instance and an interface `dyn` hold one per lifetime parameter of their
    /// declaration, ahead of their type arguments'; a raw pointer and an array hold their element's.
    /// A function type (or `dyn fn`) binds its own and holds one per lifetime it takes from outside
    /// it (`sig_outer`). `f` holds the flags inherited from above; `v` gives the variance of an
    /// aggregate's parameters (an interface's are invariant).
    pub(package) fn lt_walk<V: SlotVariance>(
        self: &Self,
        a: &Ast,
        t: TypeId,
        f: u8,
        out: &mut Vector<u8>,
        depth: u32,
        v: &mut V,
    ) {
        if t == TYPE_NONE || depth > 16 {
            return;
        }
        let y = *a.type_at(t);
        let k = y.kind;
        if k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
            out.push(f);
            let mut g = f | LTF_REF | LTF_BEHIND;
            if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                g = g | LTF_INV;
            }
            self.lt_walk(a, y.as_data.elem, g, out, depth + 1, v);
        } else if k == TypeKind::TYPE_POINTER {
            self.lt_walk(a, y.as_data.elem, f | LTF_INV | LTF_REF | LTF_BEHIND, out, depth + 1, v);
        } else if y.arr_like() {
            self.lt_walk(a, y.as_data.arr.elem, f, out, depth + 1, v);
        } else if k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM {
            for i in 0..self.decl_nlt(a, y.module, y.as_data.decl) {
                out.push(ltf_vary(f, v.slot_variance(y.module, y.as_data.decl, i)) | LTF_BEHIND);
            }
        } else if y.fn_sig() {
            self.lt_outer(a, &y, f, out, depth, v);
        } else if k == TypeKind::TYPE_DYN || k == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            let mut g = f;
            if k == TypeKind::TYPE_DYN {
                g = g | LTF_BEHIND;
                if y.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 {
                    out.push(f);
                    g = g | LTF_REF;
                }
                if it.decl == NODE_NONE {
                    let s = a.dyn_fn_sig(&y);
                    if s != TYPE_NONE {
                        self.lt_outer(a, a.type_at(s), g, out, depth, v);
                    }
                    return;
                }
                g = g | LTF_INV;
            }
            let nlt = self.decl_nlt(a, it.module, it.decl);
            for i in 0..nlt {
                out.push(ltf_vary(g, v.slot_variance(it.module, it.decl, i)) | LTF_BEHIND);
            }
            for i in 0..it.n {
                let w = ltf_vary(g, v.slot_variance(it.module, it.decl, nlt + i));
                self.lt_walk(a, it.args[i as usize], w, out, depth + 1, v);
            }
        }
    }

    // The positions of function-pointer type `y` (`lt_walk`, flags `f` from above): one per lifetime
    // it takes from outside it, which it holds.
    fn lt_outer<V: SlotVariance>(self: &Self, a: &Ast, y: &Ty, f: u8, out: &mut Vector<u8>, depth: u32, v: &mut V) {
        let mut vs = Vector::<u32>::new();
        self.sig_outer(a, y, &mut vs, depth + 1, v);
        for g in 0..vs.len() {
            out.push(ltf_vary(f, vs[g]) | LTF_BEHIND);
        }
    }

    /// The variance (`V_*`) of each lifetime function-pointer type `y` takes from outside it, in
    /// class order: how its positions of that class use it (`v` as in `lt_walk`).
    pub(package) fn sig_outer<V: SlotVariance>(
        self: &Self,
        a: &Ast,
        y: &Ty,
        out: &mut Vector<u32>,
        depth: u32,
        v: &mut V,
    ) {
        out.truncate(0);
        let lts = a.instance(y.as_data.fnp.sig).lts;
        if lts == 0 || lts == LTS_WIDE || depth > 16 {
            return;
        }
        let mut cls = Vector::<u8>::new();
        let mut fl = Vector::<u8>::new();
        let mut nres: u32 = 0;
        self.sig_classes_at(a, y, &mut cls, &mut fl, &mut nres, depth, v);
        for k in 0..cls.len() {
            if cls[k] < LC_OUTER {
                continue;
            }
            let g = (cls[k] - LC_OUTER) as usize;
            while out.len() <= g {
                out.push(V_BIVARIANT);
            }
            let mut d = pick(k as u32 < nres, V_COVARIANT, V_CONTRAVARIANT);
            if (fl[k] & LTF_INV) != 0 {
                d = V_INVARIANT;
            } else if (fl[k] & LTF_CONTRA) != 0 {
                d = d ^ V_INVARIANT;
            }
            out.set(g, out[g] | d);
        }
    }

    /// The number of lifetime positions of type `t` (`lt_walk`).
    pub(package) fn lt_count(self: &Self, a: &Ast, t: TypeId) u32 {
        let mut fl = Vector::<u8>::new();
        self.lt_walk(a, t, 0, &mut fl, 0, &mut Invariant {});
        return fl.len() as u32;
    }

    /// The lifetime class of each position of function-pointer type `y` (`LTS_*`), results first:
    /// its `lts`, or with none every position its own lifetime but elided results, which take the
    /// only input position's. `fl` gets each position's flags (`LTF_*`, relative to its slot; `v`
    /// gives the variance as in `lt_walk`) and `*nres` the result positions.
    pub(package) fn sig_classes<V: SlotVariance>(
        self: &Self,
        a: &Ast,
        y: &Ty,
        cls: &mut Vector<u8>,
        fl: &mut Vector<u8>,
        nres: &mut u32,
        v: &mut V,
    ) {
        self.sig_classes_at(a, y, cls, fl, nres, 0, v);
    }

    // `sig_classes` at walk depth `depth`.
    fn sig_classes_at<V: SlotVariance>(
        self: &Self,
        a: &Ast,
        y: &Ty,
        cls: &mut Vector<u8>,
        fl: &mut Vector<u8>,
        nres: &mut u32,
        depth: u32,
        v: &mut V,
    ) {
        cls.truncate(0);
        fl.truncate(0);
        let it = *a.instance(y.as_data.fnp.sig);
        for i in 0..it.module as u32 {
            self.lt_walk(a, a.sig_at(y, true, i), 0, fl, depth, v);
        }
        *nres = fl.len() as u32;
        for i in 0..it.decl {
            self.lt_walk(a, a.sig_at(y, false, i), 0, fl, depth, v);
        }
        let total = fl.len() as u32;
        for k in 0..total {
            if it.lts != 0 {
                cls.push(a.sig_lt_class(y, k));
            } else if *nres != 0 && total == *nres + 1 {
                cls.push(LC_GROUP);
            } else {
                cls.push(LC_FREE);
            }
        }
    }

    /// Whether the header of extern block `nid` of module `m` reaches only the C files that use its
    /// items (`driver::emit::cemit_extern_includes`): a header `super_rt.h` does not include, or any
    /// header of the runtime module, of a block with a function that needs no CPU feature. Its macros would rename the identifiers of
    /// other files, so the inliner splices no use of its items into another module (`ir::inline`).
    pub(package) fn extern_header_scoped(self: &Self, m: ModuleId, nid: NodeId) bool {
        let a = self.modules[m as usize].ast.get_ref();
        let eb = a.at_const(nid).as_data.extern_block;
        if eb.header == NODE_NONE {
            return false;
        }
        // A block whose functions all need CPU features is included where its functions are.
        let mut fns = false;
        let mut plain = false;
        for j in 0..eb.items.len {
            let f = a.list(eb.items)[j as usize];
            if a.at_const(f).kind == NodeKind::NODE_FUNCTION {
                fns = true;
                plain = plain || cf::is_empty(self.fn_features(m, f));
            }
        }
        if fns && !plain {
            return false;
        }
        // The runtime's bindings serve its own unit: their header checks (POSIX types and constants) stay
        // out of the forward header, which C code built at another feature level includes.
        if self.is_rt(m) {
            return true;
        }
        let hs = a.at_const(eb.header).span;
        let src = self.modules[m as usize].source.as_str();
        return !rth::rt_has_header(src.slice((hs.start + 1) as usize, (hs.end - 1) as usize));
    }

    /// Fill `xscoped` with the items of every extern block whose header is scoped
    /// (`extern_header_scoped`). The emission calls it before the inliner and the emitter read it.
    pub(package) fn scope_extern_items(self: &mut Self) {
        let mut set = Set::<u64>::new();
        for m in 0..self.modules.len() {
            if !self.modules[m].has_ast {
                continue;
            }
            let a = self.modules[m].ast.get_ref();
            let its = a.at_const(a.root).as_data.program.items;
            for i in 0..its.len {
                let b = a.list(its)[i as usize];
                if a.at_const(b).kind != NodeKind::NODE_EXTERN_BLOCK || !self.extern_header_scoped(m as ModuleId, b) {
                    continue;
                }
                let items = a.at_const(b).as_data.extern_block.items;
                for j in 0..items.len {
                    set.insert(m as u64 << 32 | a.list(items)[j as usize] as u64);
                }
            }
        }
        self.xscoped = set;
    }

    /// Whether item `d` is declared in an extern block whose header is scoped (`xscoped`).
    pub(package) fn extern_item_scoped(self: &Self, d: DefId) bool {
        return self.xscoped.contains(&(d.module as u64 << 32 | d.node as u64));
    }

    /// The CPU features function `f` of module `m` states (`@target_feature`, `@simd_impl`); empty for
    /// another.
    pub(package) fn fn_features(self: &Self, m: ModuleId, f: NodeId) cf::CpuFeatureSet {
        let a = self.modules[m as usize].ast.get_ref();
        let ks: [AttrKind; 2] = [AttrKind::ATTR_TARGET_FEATURE, AttrKind::ATTR_SIMD_IMPL];
        for k in ks {
            if a.attr_of(f, k) != null {
                let v = a.attr_value(f, k);
                if v.ok {
                    return cf::CpuFeatureSet { w: v.w };
                }
            }
        }
        return cf::CpuFeatureSet { w: [0, 0] };
    }

    /// Whether type `t` of `a` is a function value's type that `FnPtr` admits: a function pointer, or a
    /// named function's type; never a closure's.
    pub(package) const fn fn_value_type(self: &Self, a: &Ast, t: TypeId) bool {
        let y = a.type_at(t);
        return y.kind == TypeKind::TYPE_FUNCTION && (y.fn_sig() || self.module_ast_const(y.module).at_const(
            y.as_data.decl,
        ).kind == NodeKind::NODE_FUNCTION);
    }

    /// The effective features of function `f` of module `m` (NODE_NONE: none): the build's and those
    /// it states, closed under `implies`. On wasm32 features are per build: the build's alone.
    pub(package) fn fn_set(self: &Self, m: ModuleId, f: NodeId) cf::CpuFeatureSet {
        if f == NODE_NONE || !tgt::isa(self.arch).fn_features {
            return self.features;
        }
        return cf::close(cf::join(self.features, self.fn_features(m, f)));
    }

    /// Drop @platform-gated items that don't match the build target BEFORE resolution, so inactive code is
    /// parsed-but-never-resolved and two same-named platform variants collapse to the single active one.
    /// target: 0 windows, 1 macos, 2 linux; Attr.arg is the active-set mask (windows=bit0/macos=bit1/linux=bit2).
    /// It also prunes every module's build-constant sites.
    pub(package) fn platform_filter(self: &mut Self, target: i32) {
        let n = self.modules.len();
        let from = self.root_module as usize;
        // The prelude stage filtered its modules.
        if self.jobs == 1 || n <= from + 1 {
            for mi in from..n {
                self.platform_filter_module(mi, target);
            }
            return;
        }
        let nw = (self.jobs as usize).min(n - from);
        let next = atm::Atomic::<usize>::new(from);
        let ctx = PfCtx { p: self, next: &next, n: n, target: target };
        let ctx_addr = ((&ctx) as *const PfCtx) as usize;
        let wg = psy::WaitGroup::new();
        wg.add(nw as i32);
        for _ in 0..nw {
            let wgc = wg.clone();
            launch || {
                let c = unsafe &*(ctx_addr as *const PfCtx);
                let p = unsafe &mut *c.p;
                let nx = unsafe &*c.next;
                loop {
                    let mi = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                    if mi >= c.n {
                        break;
                    }
                    p.platform_filter_module(mi, c.target);
                }
                wgc.done();
            };
        }
        wg.wait_masked();
    }

    /// A package with this one's search roots and build settings and nothing loaded: the package the
    /// prelude stage checks in (`driver::emit::prelude_stage`).
    pub(package) fn settings_copy(self: &Self) Package {
        let mut q = Package::new();
        q.root_dir = self.root_dir.clone();
        q.alt_root = self.alt_root.clone();
        q.std_root = self.std_root.clone();
        q.arch = self.arch;
        q.features = self.features;
        q.simd_width = self.simd_width;
        q.simd_dispatch = self.simd_dispatch.clone();
        q.pic = self.pic;
        q.build_cfg = self.build_cfg;
        q.opt = self.opt;
        q.debug_info = self.debug_info;
        q.cg_on = self.cg_on;
        q.cg_off = self.cg_off;
        q.sysroot = self.sysroot.clone();
        q.test_build = self.test_build;
        q.profile = self.profile.clone();
        for i in 0..self.profiles.len() {
            q.profiles.push(self.profiles.at(i).clone());
        }
        q.bootstrap = self.bootstrap;
        return q;
    }

    /// The first stage of a driver build: the std prelude under `std_dir` and the build-constant
    /// module, before any user module (`load_user` appends them), so the prelude's module and item
    /// ids are the same in every build with these settings, and its analysis reads nothing else.
    pub(package) fn load_prelude_stage(self: &mut Self, std_dir: str, bootstrap_tags: bool, target: i32) {
        self.bootstrap = bootstrap_tags;
        if self.std_missing(std_dir) {
            return;
        }
        self.simd_levels_compute(target);
        if self.load_prelude_files(std_dir, target) {
            self.add_build_module(target);
        }
        self.seed_core();
        self.bind_types();
    }

    /// Start reading and parsing `root_file`'s module closure in tasks, for a package with this one's
    /// settings whose prelude is the one `q` loaded (`load_prelude_stage`), while `q` is checked. Nothing
    /// starts when loading is serial or the root names a loaded module.
    pub(package) fn spec_user(self: &Self, q: &Package, root_file: str, target: i32) Box<UserSpec> {
        if root_file.len() == 0 {
            return UserSpec::new();
        }
        let rp = stem_of(root_file);
        if unsafe G_LOAD_JOBS == 1 || self.overlay_files.len() != 0 || files_set() || q.find(&rp) >= 0 {
            return UserSpec::new();
        }
        let mut s = Box::<UserSpec>::new(
            UserSpec { v: self.settings_copy(), units: PUnits {}, wg: psy::WaitGroup::new() },
        );
        // The prelude's module table, which `find` and `std_shadowed` read.
        let v = &mut s.v;
        for i in 0..q.modules.len() {
            let m = q.modules.at(i);
            let _ = v.add_module(m.path.clone(), m.file.clone(), String::new(), m.src_id, m.mtime, Ast::new(0), false);
            v.modules[i].prelude = m.prelude;
        }
        v.root_module = q.modules.len() as u32;
        s.units.push(&rp, root_file, false);
        s.wg.add(1);
        let t = SpecTask { s: s.deref_mut(), target: target };
        let wgc = s.wg.clone();
        launch || {
            let us = unsafe &mut *t.s;
            us.v.par_discover(&mut us.units, us.v.bootstrap, t.target);
            wgc.done();
        };
        return s;
    }

    /// Take the user closure of `s` (`spec_user`), started against the prelude this package holds, for
    /// `load_user`. Waits for its tasks.
    pub(package) fn adopt_user(self: &mut Self, mut s: Box<UserSpec>) {
        s.join();
        if s.units.units.len() == 0 {
            return;
        }
        assert(
            self.modules.len() == s.v.modules.len(),
            "the package holds the prelude the user closure was read against",
        );
        self.dir_cache = replace(&mut s.v.dir_cache, DirCache {});
        self.spec = replace(&mut s.units, PUnits {});
    }

    /// The second stage: append `root_file`'s module closure after the prelude (from `adopt_user` when
    /// it took one), then the vector backend when a module names a vector. Every module joins the
    /// package type table as it loads; `index_append` indexes them once the platform filter has run.
    pub(package) fn load_user(self: &mut Self, root_file: str, std_dir: str, target: i32) {
        self.root_module = self.modules.len() as u32;
        let rp = stem_of(root_file);
        let rf = String::from_str(root_file);
        let m = self.find(&rp);
        if m >= 0 {
            eprint(
                "error: the root file '{}' names module '{}', which the std prelude loads from '{}': rename the root file\n",
                root_file,
                rp.as_str(),
                self.modules.at(m as usize).file.as_str(),
            );
            self.ok = false;
            return;
        }
        if self.spec.units.len() != 0 {
            let mut us = replace(&mut self.spec, PUnits {});
            self.root = self.par_replay(&mut us, 0, self.bootstrap, target);
        } else {
            self.root = self.load_module(&rp, &rf, self.bootstrap, target);
        }
        self.load_backend(std_dir, target, false);
    }

    /// Load `root_file` and, transitively, every module it imports, then append the std prelude
    /// under `std_dir` (empty skips it).
    pub(package) fn load_root(self: &mut Self, root_file: str, std_dir: str, bootstrap_tags: bool, target: i32) {
        self.bootstrap = bootstrap_tags;
        if self.std_missing(std_dir) {
            return;
        }
        let rp = stem_of(root_file);
        let rf = String::from_str(root_file);
        self.root = self.load_module(&rp, &rf, bootstrap_tags, target);
        self.load_prelude(std_dir, target, false);
        self.seed_core();
        self.bind_types();
    }

    /// Add the build-constant module `__std::build`, the prelude's last module: this compilation's
    /// settings as constants, spelled from `target`, `arch`, `features`, `test_build` and `profile`. ARCH and
    /// POINTER_WIDTH are absent when the instruction set is unknown.
    fn add_build_module(self: &mut Self, target: i32) {
        if self.build_module >= 0 || self.std_root.len() == 0 {
            return;
        }
        self.build_target = target;
        let mut src = String::from_str(
            "/// The target platform (`--target`).\npub const PLATFORM: Platform = Platform::",
        );
        src.push_str(bc_variants(BC_PLATFORM)[target as usize]);
        src.push_str(";\n/// True in a `--test` build.\npub const TEST: bool = ");
        src.push_str(
            if self.test_build {
                "true"
            } else {
                "false"
            },
        );
        src.push_str(
            ";\n/// The byte order of the target.\npub const ENDIAN: Endian = Endian::Little;\n/// The build profile (`--profile`).\npub const PROFILE: str<'static> = \"",
        );
        let prof = self.profile_name();
        for i in 0..prof.len() {
            if prof[i] == b'"' || prof[i] == b'\\' {
                src.push_byte(b'\\');
            }
            src.push_byte(prof[i]);
        }
        src.push_str("\";\n");
        let cfg: []str = [
            "/// The runtime tracks lock order (the profile's `lockdep`).\npub const LOCKDEP: bool = ",
            "/// Integer overflow traps; false where the profile wraps it.\npub const OVERFLOW_CHECKS: bool = ",
        ];
        for i in 0..cfg.len() {
            src.push_str(cfg[i]);
            src.push_str(pick(self.bc_value(BC_LOCKDEP + i as i32) != 0, "true;\n", "false;\n"));
        }
        src.format_into(
            "/// The CPU features the build enables: the platform's baseline, `target-features`, `--target-feature`\n/// and what they imply. Bit `i` of word `i / 64` is the `cpu::Feature` variant of discriminant `i`.\npub const TARGET_FEATURES: [u64; 2] = [{}, {}];\n",
            self.features.w[0],
            self.features.w[1],
        );
        if self.arch >= 0 {
            src.push_str("/// The target instruction set (`--arch`).\npub const ARCH: Arch = Arch::");
            src.push_str(bc_variants(BC_ARCH)[self.arch as usize]);
            src.push_str(";\n/// The width of a pointer in bits.\npub const POINTER_WIDTH: u32 = ");
            src.push_i64(self.bc_value(BC_POINTER_WIDTH));
            src.push_str(";\n");
        }
        let mut parsed = parse_source(&mut src, "", false, Vector::<tok::Token>::new());
        assert(parsed.ok, "the build-constant module parses");
        let sid = dutil::str_id(&src);
        let id = self.add_module(
            String::from_str("__std::build"),
            String::new(),
            src,
            sid,
            0,
            replace(&mut parsed.ast, Ast::new(0)),
            true,
        );
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        self.modules[id as usize].prelude = true;
        self.build_module = id;
    }

    /// Whether module `m` is a root: the module the package was loaded from, or a file a batch lint
    /// lists (each is a program of its own there).
    pub(package) const fn is_root_module(self: &Self, m: ModuleId) bool {
        return m as i32 == self.root || m as usize < self.lint_set.len() && self.lint_set[m as usize];
    }

    /// Whether function `f` of module `m` is the program entry: a root module's top-level `main`.
    /// Every other function named `main` is an ordinary function.
    pub(package) fn is_entry(self: &Self, m: ModuleId, f: NodeId) bool {
        if !self.is_root_module(m) {
            return false;
        }
        let a = self.modules[m as usize].ast.get_ref();
        let nm = a.at_const(a.ext_name(f)).as_data.name.text;
        if self.source_of(m as usize).slice(nm.start as usize, nm.end as usize) != "main" {
            return false;
        }
        let items = a.at_const(a.root).as_data.program.items;
        for j in 0..items.len {
            if a.list(items)[j as usize] == f {
                return true;
            }
        }
        return false;
    }

    /// Whether module `m` is std's `target.spc`, the declarer of the build-constant enums.
    pub(package) const fn is_target_module(self: &Self, m: ModuleId) bool {
        return m as usize < self.modules.len() && self.modules[m as usize].prelude && basename_of(
            &self.modules[m as usize].file,
        ) == "target.spc";
    }

    /// The build profile's name: `profile`, `debug` when the driver named none.
    pub(package) const fn profile_name<'a>(self: &'a Self) str<'a> {
        if self.profile.len() == 0 {
            return "debug";
        }
        return self.profile.as_str();
    }

    /// The value build constant `k` (not PROFILE) has in this compilation, -1 when unknown: a
    /// platform or instruction set as its variant index, TEST as 0 or 1.
    pub(package) const fn bc_value(self: &Self, k: i32) i64 {
        if k == BC_PLATFORM {
            return self.build_target;
        }
        if k == BC_ARCH {
            return self.arch;
        }
        if k == BC_TEST {
            return self.test_build as i64;
        }
        if k >= BC_LOCKDEP {
            // The overflow bit records a wrapping profile, so a package with no configuration checks.
            let bit = (self.build_cfg >> (k - BC_LOCKDEP) as u32 & 1u32) as i64;
            return pick(k == BC_OVERFLOW_CHECKS, 1 - bit, bit);
        }
        if k == BC_POINTER_WIDTH {
            return if self.arch < 0 {
                -1
            } else {
                tgt::isa(self.arch).ptr_bytes as i64 * 8
            };
        }
        return if k == BC_ENDIAN {
            switch tgt::target_of(self.build_target, self.arch) {
                Some(t) => t.big_endian as i64,
                None => 0,
            }
        } else {
            -1
        };
    }

    /// The index of this compilation's settings in a `@when` truth table: bit `when_var(k)` is the
    /// value of boolean build constant `k`.
    pub(package) const fn when_index(self: &Self) u32 {
        let mut w = self.bc_value(BC_TEST) as u32;
        for k in BC_LOCKDEP..BC_OVERFLOW_CHECKS + 1 {
            w = w | self.bc_value(k) as u32 << when_var(k);
        }
        return w;
    }

    /// The early prune of module `mi` (idempotent): every build-constant site the settings decide
    /// is replaced in place by its taken branch, an `if` by its taken block (an empty block when
    /// none is), a `switch` by the body of the first arm that matches. Sites are in parse order,
    /// so an `else if` is decided before the `if` that holds it. Each replaced site records its
    /// span and the identifiers of its removed text (`Ast.bc_cuts`, `Ast.bc_names`).
    pub(package) fn prune_build_sites(self: &mut Self, mi: usize) {
        let mut names = Vector::<u64>::new();
        let ns = self.modules[mi].ast.get_ref().bc_sites.len();
        for i in 0..ns {
            let a = self.modules[mi].ast.get_ref();
            let id = a.bc_sites[i];
            let n = *a.at_const(id);
            let mut take = NODE_NONE;
            if n.kind == NodeKind::NODE_IF {
                let v = self.bc_eval(mi, n.as_data.if_stmt.condition);
                if v < 0 {
                    continue;
                }
                take = pick(v == 1, n.as_data.if_stmt.then_branch, n.as_data.if_stmt.else_branch);
            } else if n.kind == NodeKind::NODE_MATCH {
                take = self.bc_arm_body(mi, n.as_data.match_expr.value, n.as_data.match_expr.arms);
                if take == NODE_NONE {
                    continue;
                }
            } else {
                continue;
            }
            // The removed text: the whole site, or the site around its taken branch.
            let mut ks = n.span.end;
            let mut ke = n.span.end;
            if take != NODE_NONE {
                ks = self.modules[mi].ast.get_ref().at_const(take).span.start;
                ke = self.modules[mi].ast.get_ref().at_const(take).span.end;
            }
            bc_scan_names(&self.modules[mi].source, n.span.start, ks, &mut names);
            bc_scan_names(&self.modules[mi].source, ke, n.span.end, &mut names);
            let ast = self.modules[mi].ast.get_mut();
            // The branches not taken, as written (an inner site decided first keeps its span in its cut).
            if n.kind == NodeKind::NODE_IF {
                for b in [n.as_data.if_stmt.then_branch, n.as_data.if_stmt.else_branch] {
                    if b != NODE_NONE && b != take {
                        ast.bc_dead.push(ast.written_span(b));
                    }
                }
            } else {
                let arms = n.as_data.match_expr.arms;
                for k in 0..arms.len {
                    let arm = ast.list(arms)[k as usize];
                    if ast.at_const(arm).as_data.match_arm.body != take {
                        ast.bc_dead.push(ast.at_const(arm).span);
                    }
                }
            }
            ast.bc_cuts.push(BcCut { node: id, span: n.span });
            if take == NODE_NONE {
                *ast.at(id) = Node {
                    kind: NODE_BLOCK,
                    span: n.span,
                    as_data: NodeAs { block: BlockData { statements: NodeList { start: 0, len: 0 } } },
                };
            } else if ast.at_const(take).kind == NodeKind::NODE_BLOCK || n.kind == NodeKind::NODE_IF {
                *ast.at(id) = *ast.at_const(take);
            } else {
                // An expression arm becomes the value of a one-statement block: the switch node
                // keeps its id, the arm's expression keeps its own.
                let tsp = ast.at_const(take).span;
                ast.sink_body = Ast::in_body(id);
                let es = ast.add(
                    Node {
                        kind: NODE_EXPRESSION_STATEMENT,
                        span: tsp,
                        as_data: NodeAs { single: SingleData { value: take } },
                    },
                );
                let mark = ast.mark();
                ast.push(es);
                let stmts = ast.commit(mark);
                ast.sink_body = false;
                *ast.at(id) = Node {
                    kind: NODE_BLOCK,
                    span: n.span,
                    as_data: NodeAs { block: BlockData { statements: stmts } },
                };
            }
        }
        if names.len() != 0 {
            let all = &mut self.modules[mi].ast.get_mut().bc_names;
            for k in 0..names.len() {
                all.push(names[k]);
            }
            all.sort();
            all.dedup();
        }
    }

    // A build-constant condition of module `mi`: 1 true, 0 false, -1 not decided here.
    fn bc_eval(self: &Self, mi: usize, id: NodeId) i32 {
        let n = *self.modules[mi].ast.get_ref().at_const(id);
        if n.kind == NodeKind::NODE_IDENTIFIER {
            let k = self.bc_const(mi, id);
            return if bc_is_bool(k) {
                self.bc_value(k) as i32
            } else {
                -1
            };
        }
        if n.kind == NodeKind::NODE_UNARY {
            let v = self.bc_eval(mi, n.as_data.unary.operand);
            return if v < 0 {
                -1
            } else {
                1 - v
            };
        }
        if n.kind != NodeKind::NODE_BINARY {
            return -1;
        }
        let b = n.as_binary();
        if b.op == tt::TokenType::AmpersandAmpersand || b.op == tt::TokenType::PipePipe {
            let l = self.bc_eval(mi, b.left);
            let r = self.bc_eval(mi, b.right);
            if l < 0 || r < 0 {
                return -1;
            }
            return if b.op == tt::TokenType::AmpersandAmpersand {
                l & r
            } else {
                l | r
            };
        }
        let mut e = self.bc_eq(mi, b.left, b.right);
        if e < 0 {
            e = self.bc_eq(mi, b.right, b.left);
        }
        if e < 0 {
            return -1;
        }
        return if b.op == tt::TokenType::EqualEqual {
            e
        } else {
            1 - e
        };
    }

    // `c == x` for build constant `c` of module `mi`: 1, 0, or -1 when not decided here.
    fn bc_eq(self: &Self, mi: usize, c: NodeId, x: NodeId) i32 {
        let k = self.bc_const(mi, c);
        if k < 0 || k == BC_PROFILE {
            return -1;
        }
        let cur = self.bc_value(k);
        if cur < 0 {
            return -1;
        }
        let a = self.modules[mi].ast.get_ref();
        let src = self.modules[mi].source.as_str();
        let xn = a.at_const(x);
        if bc_is_bool(k) || k == BC_POINTER_WIDTH {
            if xn.kind != NodeKind::NODE_LITERAL {
                return -1;
            }
            let t = xn.as_literal().token_type;
            let v = if t == tt::TokenType::True {
                1
            } else if t == tt::TokenType::False {
                0
            } else if k == BC_POINTER_WIDTH && t == tt::TokenType::IntegerLiteral {
                bc_decimal(src, xn.as_data.literal.raw)
            } else {
                -1
            };
            return if v < 0 {
                -1
            } else {
                (v == cur) as i32
            };
        }
        if xn.kind != NodeKind::NODE_MEMBER || !xn.as_member().path {
            return -1;
        }
        let sp = a.at_const(xn.as_data.member.member).as_data.name.text;
        return (bc_variant(k, src.slice(sp.start as usize, sp.end as usize)) as i64 == cur) as i32;
    }

    // The body of the first arm of a `switch` over build constant `value` (module `mi`) whose
    // pattern matches the setting; NODE_NONE when no arm does or the setting is unknown.
    fn bc_arm_body(self: &Self, mi: usize, value: NodeId, arms: NodeList) NodeId {
        let k = self.bc_const(mi, value);
        let cur = self.bc_value(k);
        if cur < 0 {
            return NODE_NONE;
        }
        let a = self.modules[mi].ast.get_ref();
        for i in 0..arms.len {
            let arm = a.at_const(a.list(arms)[i as usize]).as_data.match_arm;
            let pn = a.at_const(arm.pattern);
            if pn.kind == NodeKind::NODE_PATTERN_OR {
                for j in 0..pn.as_data.pattern.children.len {
                    if self.bc_arm_hit(mi, k, cur, a.list(pn.as_data.pattern.children)[j as usize]) {
                        return arm.body;
                    }
                }
            } else if self.bc_arm_hit(mi, k, cur, arm.pattern) {
                return arm.body;
            }
        }
        return NODE_NONE;
    }

    fn bc_arm_hit(self: &Self, mi: usize, k: i32, cur: i64, pat: NodeId) bool {
        let a = self.modules[mi].ast.get_ref();
        let pn = a.at_const(pat);
        if pn.kind == NodeKind::NODE_PATTERN_WILDCARD {
            return true;
        }
        let sp = a.at_const(pn.as_data.pattern.name).as_data.name.text;
        return bc_variant(k, self.modules[mi].source.as_str().slice(sp.start as usize, sp.end as usize)) as i64 == cur;
    }

    // The build constant (`BC_*`) identifier `id` of module `mi` names, -1 for any other node.
    fn bc_const(self: &Self, mi: usize, id: NodeId) i32 {
        let n = self.modules[mi].ast.get_ref().at_const(id);
        if n.kind != NodeKind::NODE_IDENTIFIER {
            return -1;
        }
        let sp = n.as_data.name.text;
        return bc_index(self.modules[mi].source.as_str().slice(sp.start as usize, sp.end as usize));
    }

    /// Filter one module's item list (idempotent): the LSP's incremental rebuild re-filters only the
    /// reparsed module.
    pub(package) fn platform_filter_module(self: &mut Self, mi: usize, target: i32) {
        if self.modules[mi].has_ast {
            self.prune_build_sites(mi);
        }
        let arch = self.arch; // the instruction-set axis rides on the package, so no caller has to thread it
        let when = self.when_index();
        let m = &mut self.modules[mi];
        let root = m.ast.get_mut().root;
        if m.ast.get_mut().at_const(root).kind != NodeKind::NODE_PROGRAM {
            return;
        }
        // The owners of a gate that fails, sorted for the per-item probe: O(A + I log A).
        let mut dropped = Vector::<NodeId>::new();
        for k in 0..m.ast.get_mut().attrs.len() {
            let at = m.ast.get_mut().attrs.at(k);
            if at.kind == AttrKind::ATTR_PLATFORM as u8 && (at.arg >> target as u32 & 1u32) == 0 {
                dropped.push(at.owner);
            }
            // `@arch` gates the same way on the instruction set. An unknown host arch (-1)
            // keeps every gated item: dropping them all would silently empty the program.
            if at.kind == AttrKind::ATTR_ARCH as u8 && arch >= 0 && (at.arg >> arch as u32 & 1u32) == 0 {
                dropped.push(at.owner);
            }
            if at.kind == AttrKind::ATTR_WHEN as u8 && (at.arg >> when & 1u32) == 0 {
                dropped.push(at.owner);
            }
        }
        if dropped.len() == 0 {
            m.ast.get_mut().settle_dead();
            return;
        }
        dropped.sort();
        let items = m.ast.get_mut().at_const(root).as_data.program.items;
        let mut w: u32 = 0;
        for j in 0..items.len {
            let id = m.ast.get_mut().list(items)[j as usize];
            if dropped.binary_search(&id).is_err() {
                m.ast.get_mut().children.set((items.start + w) as usize, id);
                w = w + 1;
                // A kept extend or extern block loses its gated members, as the program loses its gated
                // items (an interface member takes no attribute).
                let n = *m.ast.get_mut().at_const(id);
                let is_ext = n.kind == NodeKind::NODE_EXTEND;
                if is_ext || n.kind == NodeKind::NODE_EXTERN_BLOCK {
                    let its = if is_ext {
                        m.ast.get_mut().ext(id).extend_def.items
                    } else {
                        n.as_data.extern_block.items
                    };
                    let mut kept: u32 = 0;
                    for k in 0..its.len {
                        let mid = m.ast.get_mut().list(its)[k as usize];
                        if dropped.binary_search(&mid).is_err() {
                            m.ast.get_mut().children.set((its.start + kept) as usize, mid);
                            kept = kept + 1;
                        } else {
                            let _ = m.ast.get_mut().member_of.remove(&mid);
                            let msp = item_span(&m.source, m.ast.get_ref(), mid);
                            m.ast.get_mut().bc_dead.push(msp);
                        }
                    }
                    if is_ext {
                        m.ast.get_mut().ext_mut(id).extend_def.items.len = kept;
                    } else {
                        m.ast.get_mut().at(id).as_data.extern_block.items.len = kept;
                    }
                }
            } else {
                // A dropped container's members no longer have one.
                let n = *m.ast.get_mut().at_const(id);
                let sp = item_span(&m.source, m.ast.get_ref(), id);
                m.ast.get_mut().bc_dead.push(sp);
                if n.kind == NodeKind::NODE_EXTEND {
                    let its = m.ast.get_ref().ext(id).extend_def.items;
                    m.ast.get_mut().set_members(NODE_NONE, its);
                } else if n.kind == NodeKind::NODE_INTERFACE {
                    let its = m.ast.get_ref().ext(id).interface_def.items;
                    m.ast.get_mut().set_members(NODE_NONE, its);
                }
            }
        }
        m.ast.get_mut().at(root).as_data.program.items.len = w;
        if m.ast.get_ref().custom_attrs.len() != 0 {
            // Also include members/fields/variants of dropped containers so gated-out items leave no stray custom attrs.
            let n_drop0 = dropped.len();
            for di in 0..n_drop0 {
                let did = dropped[di];
                let dk = m.ast.get_ref().at_const(did).kind;
                if dk == NodeKind::NODE_STRUCT || dk == NodeKind::NODE_ENUM {
                    let ms = m.ast.get_ref().ext(did).aggregate.members;
                    for mi2 in 0..ms.len {
                        let mid2 = m.ast.get_ref().list(ms)[mi2 as usize];
                        dropped.push(mid2);
                        if m.ast.get_ref().at_const(mid2).kind == NodeKind::NODE_VARIANT {
                            let pl = m.ast.get_ref().at_const(mid2).as_variant().payload;
                            for pi2 in 0..pl.len {
                                let pid2 = m.ast.get_ref().list(pl)[pi2 as usize];
                                if m.ast.get_ref().at_const(pid2).kind == NodeKind::NODE_FIELD {
                                    dropped.push(pid2);
                                }
                            }
                        }
                    }
                } else if dk == NodeKind::NODE_EXTEND {
                    let its = m.ast.get_ref().ext(did).extend_def.items;
                    for mi2 in 0..its.len {
                        dropped.push(m.ast.get_ref().list(its)[mi2 as usize]);
                    }
                }
            }
            if dropped.len() != n_drop0 {
                dropped.sort();
            }
            let mut cw: usize = 0;
            let nca = m.ast.get_ref().custom_attrs.len();
            for k in 0..nca {
                let ca = *m.ast.get_ref().custom_attrs.at(k);
                let keep_ca = dropped.binary_search(&ca.owner).is_err();
                if keep_ca {
                    if cw != k {
                        m.ast.get_mut().custom_attrs.set(cw, ca);
                    }
                    cw += 1;
                }
            }
            m.ast.get_mut().custom_attrs.truncate(cw);
        }
        m.ast.get_mut().settle_dead();
    }

    /// Put every module under the package type table (package identity): each module's pool then
    /// holds only its provisional types, published in batches by `publish_types`.
    pub(package) fn bind_types(self: &mut Self) {
        if self.tt.deref().get_ref().len() == 0 {
            self.tt.deref_mut().get_mut().seed();
            self.tt_class.resize_default(self.tt.deref().get_ref().len());
        }
        let gp = self.tt.deref_mut().get_mut() as *mut TypePool;
        for i in 0..self.modules.len() {
            if self.modules[i].has_ast {
                self.modules[i].ast.get_mut().gt.p = gp;
                if self.modules[i].prelude && basename_of(&self.modules[i].file) == "simd.spc" {
                    self.tt.deref_mut().get_mut().simd = self.top_struct(i as ModuleId, "Simd", NodeKind::NODE_STRUCT);
                    self.tt.deref_mut().get_mut().mask = self.top_struct(i as ModuleId, "Mask", NodeKind::NODE_STRUCT);
                    self.tt.deref_mut().get_mut().simd_op = self.top_struct(i as ModuleId, "Op", NodeKind::NODE_ENUM);
                }
                if self.modules[i].prelude && basename_of(&self.modules[i].file) == "cpu.spc" {
                    self.tt.deref_mut().get_mut().cpu_feature = self.top_struct(
                        i as ModuleId,
                        "Feature",
                        NodeKind::NODE_ENUM,
                    );
                }
            }
        }
    }

    // The top-level struct or enum (`kind`) `name` of module `m`, or node NODE_NONE.
    fn top_struct(self: &Self, m: ModuleId, name: str, kind: NodeKind) DefId {
        let a = self.modules[m as usize].ast.get_ref();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let id = a.list(items)[i as usize];
            let n = a.at_const(id);
            if n.kind == kind {
                let sp = a.at_const(a.ext_name(id)).as_data.name.text;
                if self.modules[m as usize].source.as_str().slice(sp.start as usize, sp.end as usize) == name {
                    return DefId { module: m, node: id };
                }
            }
        }
        return DefId { module: m, node: NODE_NONE };
    }

    /// The final id of `t` as module `m` knew it before the last publication (final ids pass through).
    pub(package) const fn map_type(self: &Self, m: ModuleId, t: TypeId) TypeId {
        if (t & TYPE_PROV) == 0 || m as usize >= self.pub_map.len() {
            return t;
        }
        return self.pub_map.at(m as usize)[(t & TYPE_PROV_MASK) as usize];
    }

    /// A total order over two modules' const-expression forms by content (`module << 32 | pool
    /// index` each): the constant, the term count, the divisor, the types, then each term's
    /// parameter and coefficient.
    const fn clin_less(self: &Self, x: u64, y: u64) bool {
        let a = self.modules[(x >> 32) as usize].ast.get_ref().pool.const_lin_at((x & 0xFFFFFFFFu64) as usize);
        let b = self.modules[(y >> 32) as usize].ast.get_ref().pool.const_lin_at((y & 0xFFFFFFFFu64) as usize);
        if a.k != b.k {
            return a.k < b.k;
        }
        if a.n != b.n {
            return a.n < b.n;
        }
        if a.div != b.div {
            return a.div < b.div;
        }
        if a.ty != b.ty {
            return a.ty as u8 < b.ty as u8;
        }
        if a.to != b.to {
            return a.to as u8 < b.to as u8;
        }
        for i in 0..a.n {
            let pa = a.p[i as usize];
            let pb = b.p[i as usize];
            if pa.module != pb.module {
                return pa.module < pb.module;
            }
            if pa.node != pb.node {
                return pa.node < pb.node;
            }
            if a.c[i as usize] != b.c[i as usize] {
                return a.c[i as usize] < b.c[i as usize];
            }
        }
        return false;
    }

    /// Publish every provisional type of every module as one batch. The batch's distinct records
    /// (a record two modules both hold is one) get final ids appended after the ids of earlier
    /// batches, in a canonical order that depends on nothing but the set of records: first the
    /// records reachable from function signatures, then the rest, each class by structural depth
    /// (children before parents) and within a depth by the record's structural key. So the ids
    /// are the same under any worker count, and a body-only edit leaves every signature id in
    /// place. Then every module's tables are remapped (`Ast::publish_remap`) and its pool cleared;
    /// the maps stay in `pub_map` for the driver to remap the stores it owns (the constant engine,
    /// the kept lowerings).
    pub(package) fn publish_types(self: &mut Self) {
        let n = self.modules.len();
        self.ensure_index();
        self.pub_map.clear();
        // Pass 1: the batch table, records translated so a provisional child is a batch id (tagged).
        let mut batch = TypePool::new();
        let mut bmaps = Vector::<Vector<TypeId>>::new();
        let mut bimaps = Vector::<Vector<u32>>::new();
        // The const-expression forms of every module pool take their package index in one
        // canonical order (their content), not in the order the pools interned them: that order
        // follows the item schedule, and the index is the form's publication key.
        let mut cpre = Vector::<Vector<u32>>::new();
        {
            let mut refs = Vector::<u64>::new(); // module << 32 | pool index
            for m in 0..n {
                let mut cmap = Vector::<u32>::new();
                if self.modules[m].has_ast && self.modules[m].ast.get_ref().gt.p != null {
                    let a = self.modules[m].ast.get_ref();
                    for pi in 0..a.pool.nclin() {
                        cmap.push(0xFFFFFFFFu32);
                        refs.push(m as u64 << 32 | pi as u64);
                    }
                }
                cpre.push(cmap);
            }
            // Insertion sort by content: the forms of a batch are few.
            for i in 1..refs.len() {
                let v = refs[i];
                let mut j = i;
                while j > 0 && self.clin_less(v, refs[j - 1]) {
                    refs.set(j, refs[j - 1]);
                    j -= 1;
                }
                refs.set(j, v);
            }
            let g = self.tt.deref_mut().get_mut();
            for i in 0..refs.len() {
                let m = (refs[i] >> 32) as usize;
                let pi = (refs[i] & 0xFFFFFFFFu64) as usize;
                let ci = g.insert_clin(self.modules[m].ast.get_ref().pool.const_lin_at(pi));
                cpre.index_mut(m).set(pi, ci);
            }
        }
        {
            let g = self.tt.deref_mut().get_mut();
            for m in 0..n {
                let mut map = Vector::<TypeId>::new();
                let mut imap = Vector::<u32>::new();
                let mut cmap = replace(cpre.index_mut(m), Vector::<u32>::new());
                if self.modules[m].has_ast && self.modules[m].ast.get_ref().gt.p != null {
                    let a = self.modules[m].ast.get_mut();
                    let np = a.pool.len();
                    map.reserve(np);
                    for _ in 0..a.pool.ninst() {
                        imap.push(0xFFFFFFFFu32);
                    }
                    for i in 0..np {
                        let mut y = *a.pool.at(i);
                        let k = y.kind;
                        if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
                            y.as_data.elem = pub_child(&map, y.as_data.elem, i);
                        } else if y.arr_like() {
                            y.as_data.arr.elem = pub_child(&map, y.as_data.arr.elem, i);
                            if y.arr_sym() {
                                y.as_data.arr.len = pub_child(&map, y.as_data.arr.len, i);
                            }
                        } else if k == TypeKind::TYPE_FIELD_PROJECTION {
                            y.as_data.proj.owner = pub_child(&map, y.as_data.proj.owner, i);
                        } else if k == TypeKind::TYPE_PATTERN {
                            y.as_data.arr.elem = pub_child(&map, y.as_data.arr.elem, i);
                            y.as_data.arr.len = pub_child(&map, y.as_data.arr.len, i);
                        } else if y.rec() != NO_REC {
                            let ii = y.rec();
                            if (ii & TYPE_PROV) != 0 {
                                let pi = (ii & TYPE_PROV_MASK) as usize;
                                if imap[pi] == 0xFFFFFFFFu32 {
                                    let mut it = *a.pool.instance(pi);
                                    for q in 0..it.n {
                                        it.args[q as usize] = pub_child(&map, it.args[q as usize], i);
                                    }
                                    imap[pi] = batch.insert_inst(&it) | TYPE_PROV;
                                }
                                y.set_rec(imap[pi]);
                            }
                        } else if k == TypeKind::TYPE_CONST_EXPR {
                            let ci = y.as_data.inst;
                            if (ci & TYPE_PROV) != 0 {
                                let pi = (ci & TYPE_PROV_MASK) as usize;
                                if cmap[pi] == 0xFFFFFFFFu32 {
                                    cmap[pi] = g.insert_clin(a.pool.const_lin_at(pi));
                                }
                                y.as_data.inst = cmap[pi];
                            }
                        }
                        if y.has_pat() {
                            y.as_data.pat.slot = pub_child(&map, y.pat(), i);
                        }
                        map.push(batch.insert_ty(y) | TYPE_PROV);
                    }
                }
                bmaps.push(map);
                bimaps.push(imap);
            }
        }
        let nb = batch.len();
        // Depth: children precede parents in every pool, so batch ids of children are smaller and
        // one ascending pass settles it. Class: reachable from a function signature.
        let mut depth = Vector::<u32>::new();
        let mut sig = Vector::<bool>::new();
        for b in 0..nb {
            depth.push(pub_depth(&batch, &depth, b));
            sig.push(false);
        }
        {
            let mut stack = Vector::<u32>::new();
            for k in 0..self.idx().items.len() {
                let it = *self.idx().items.at(k);
                if it.kind != ItemKind::IK_FUNCTION as u8 && it.kind != ItemKind::IK_METHOD as u8 {
                    continue;
                }
                let a = self.module_ast_const(it.module);
                if !a.valid(it.node) || a.at_const(it.node).kind != NodeKind::NODE_FUNCTION || a.gt.p == null {
                    continue;
                }
                let fd = a.ext(it.node).function;
                for pi in 0..fd.params.len + fd.returns.len {
                    let nd = if pi < fd.params.len {
                        a.list(fd.params)[pi as usize]
                    } else {
                        a.list(fd.returns)[(pi - fd.params.len) as usize]
                    };
                    let t = a.type_of(nd);
                    if (t & TYPE_PROV) != 0 {
                        stack.push(bmaps.at(it.module as usize)[(t & TYPE_PROV_MASK) as usize] & TYPE_PROV_MASK);
                    }
                }
                while stack.len() > 0 {
                    let b = stack[stack.len() - 1] as usize;
                    let _ = stack.pop();
                    if sig[b] {
                        continue;
                    }
                    sig.set(b, true);
                    pub_children(&batch, b, &mut stack);
                }
            }
        }
        // Final ids: class, then depth, then the structural key; the key holds children as final
        // ids, so each (class, depth) group sorts after the groups it depends on are numbered.
        let mut fin = Vector::<TypeId>::new();
        for _ in 0..nb {
            fin.push(TYPE_NONE);
        }
        let mut ifin = Vector::<u32>::new();
        for _ in 0..batch.ninst() {
            ifin.push(0xFFFFFFFFu32);
        }
        let mut maxd: u32 = 0;
        for b in 0..nb {
            if depth[b] > maxd {
                maxd = depth[b];
            }
        }
        // Bucket by (class, depth) in one pass; each bucket is numbered in structural-key order.
        let ngroups = 2 * (maxd as usize + 1);
        let mut groups = Vector::<Vector<u32>>::new();
        groups.resize_default(ngroups);
        for b in 0..nb {
            let cls: usize = pick(sig[b], 0, 1);
            groups.index_mut(cls * (maxd as usize + 1) + depth[b] as usize).push(b as u32);
        }
        let mut keys = Vector::<PubKey>::new();
        {
            let g = self.tt.deref_mut().get_mut();
            for gi in 0..ngroups {
                let cls = gi / (maxd as usize + 1);
                let grp = groups.at(gi);
                keys.clear();
                for q in 0..grp.len() {
                    keys.push(pub_key(&batch, &fin, &mut ifin, g, grp[q] as usize));
                }
                keys.sort_by(pub_key_cmp);
                {
                    for q in 0..keys.len() {
                        let b = keys.at(q).idx as usize;
                        let y = keys.at(q).rec;
                        let id = g.insert_ty(y);
                        fin.set(b, id);
                        while self.tt_class.len() <= id as usize {
                            self.tt_class.push(3);
                        }
                        self.tt_class[id as usize] = if self.publications == 0 {
                            cls as u8
                        } else {
                            2
                        };
                    }
                }
            }
            if g.len() as u64 > TYPE_MAX as u64 {
                eprintln("fatal: the package holds more than {} types", TYPE_MAX);
                unsafe stdlib::exit(1);
            }
        }
        // Per-module maps to final ids, then the tables.
        for m in 0..n {
            let mut map = Vector::<TypeId>::new();
            let mut imap = Vector::<u32>::new();
            let bm = bmaps.at(m);
            for i in 0..bm.len() {
                map.push(fin[(bm[i] & TYPE_PROV_MASK) as usize]);
            }
            let bim = bimaps.at(m);
            for i in 0..bim.len() {
                let bi = bim[i];
                if bi == 0xFFFFFFFFu32 {
                    imap.push(bi);
                } else {
                    imap.push(ifin[(bi & TYPE_PROV_MASK) as usize]);
                }
            }
            if map.len() != 0 {
                self.modules[m].ast.get_mut().publish_remap(&map, &imap);
            }
            self.pub_map.push(map);
        }
        self.publications += 1;
    }

    /// The package type table as text, one line per record (`class kind qualifier module payload`,
    /// children as final ids; `I module decl n args` for an instance record): the identity every
    /// module shares, compared across worker counts and edits by the validation gates.
    pub(package) fn type_table_dump(self: &Self, out: &mut String) {
        let g = self.tt.deref().get_ref();
        for t in 0..g.len() {
            let y = g.at(t);
            let cls: u8 = if t < self.tt_class.len() {
                self.tt_class[t]
            } else {
                3
            };
            out.push_u64(t as u64);
            out.push_byte(b' ');
            out.push_u64(cls);
            out.push_byte(b' ');
            out.push_u64(y.kind as u64);
            out.push_byte(b' ');
            out.push_u64(y.qualifier);
            out.push_byte(b' ');
            out.push_u64(y.module);
            out.push_byte(b' ');
            let k = y.kind;
            if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
                out.push_u64(y.as_data.elem);
            } else if y.arr_like() {
                out.push_u64(y.as_data.arr.elem);
                out.push_byte(b' ');
                out.push_u64(y.as_data.arr.len);
            } else if k == TypeKind::TYPE_FIELD_PROJECTION {
                out.push_u64(y.as_data.proj.owner);
                out.push_byte(b' ');
                out.push_u64(y.as_data.proj.binder);
            } else if y.rec() != NO_REC {
                let it = g.instance(y.rec() as usize);
                out.push_str("I ");
                out.push_u64(it.module);
                out.push_byte(b' ');
                out.push_u64(it.decl);
                out.push_byte(b' ');
                out.push_u64(it.n);
                for q in 0..it.n {
                    out.push_byte(b' ');
                    out.push_u64(it.args[q as usize]);
                }
                if it.lts != 0 {
                    out.push_str(" L");
                    out.push_u64(it.lts);
                }
            } else if k == TypeKind::TYPE_CONST {
                out.push_i64(y.as_data.value);
            } else if k == TypeKind::TYPE_PATTERN {
                out.push_u64(y.as_data.arr.elem);
                out.push_byte(b' ');
                out.push_u64(y.as_data.arr.len);
            } else {
                out.push_u64(y.as_data.decl);
            }
            if y.has_pat() {
                out.push_str(" P");
                out.push_u64(y.pat());
            }
            out.push_byte(b'\n');
        }
    }

    /// Validation after a publication: no module table may still name a provisional id.
    pub(package) fn check_published(self: &Self) bool {
        for m in 0..self.modules.len() {
            if self.modules.at(m).has_ast && self.modules.at(m).ast.get_ref().has_provisional() {
                eprintln("type-validate: module {} still holds a provisional type id after publication", m);
                return false;
            }
        }
        return true;
    }

    /// An empty package for the host architecture; `load_module` fills it.
    pub(package) fn new() Package {
        return Package {
            index: UnsafeCell::<PkgIndex>::new(PkgIndex {}),
            clo_lists: UnsafeCell::<Vector<Vector<ModuleId>>>::new(Vector::<Vector<ModuleId>>::new()),
            clo_built: UnsafeCell::<Vector<bool>>::new(Vector::<bool>::new()),
            wl_got: UnsafeCell::<Vector<u32>>::new(Vector::<u32>::new()),
            wl_slot_tok: Vector::<atm::Atomic<usize>>::new(),
            wl_slot_mid: UnsafeCell::<Vector<i64>>::new(Vector::<i64>::new()),
            src_cache: UnsafeCell::<SourceCache>::new(
                SourceCache { mods: Vector::<u32>::new(), texts: Vector::<Box<String>>::new() },
            ),
            arch: if unsafe G_ARCH < 0 {
                unsafe shim::sc_host_arch()
            } else {
                unsafe G_ARCH
            },
            features: if unsafe G_ARCH < 0 {
                tgt::baseline(unsafe shim::sc_host_platform(), unsafe shim::sc_host_arch())
            } else {
                unsafe G_FEATURES
            },
            build_module: -1,
            rt_module: -1,
            rt_test: -1,
            rt_counts: -1,
            rt_branch_hints: -1,
            rt_sampler: -1,
            rt_libc: -1,
            rt_builtins: -1,
            rt_libm: -1,
            rt_lanes: -1,
            lazy_std: false,
            root: -1,
            tt: Box::<UnsafeCell<TypePool>>::new(UnsafeCell::<TypePool>::new(TypePool::new())),
            ok: true,
            jobs: 1, // serial unless a driver opts in: a bare Package must never launch tasks
        };
    }

    /// True when a loop in the body whose span is `osp` (module `m`) can run inside a coroutine
    /// and therefore needs a preemption safepoint at its backedges.
    pub(package) const fn co_on(self: &Self, m: ModuleId, osp: tok::Span) bool {
        if self.co_state != 1 {
            return true;
        }
        if m as usize >= self.co_spans.len() {
            return false;
        }
        let row = self.co_spans.at(m as usize);
        for i in 0..row.len() {
            let e = row[i];
            if (e >> 32) as u32 <= osp.start && osp.end <= (e & 0xFFFFFFFFu64) as u32 {
                return true;
            }
        }
        return false;
    }

    /// Is the std decl declared exactly at `sp` (module `m`) one whose ticks its instances decide
    /// (`co_inst`)?
    pub(package) const fn co_inst_on(self: &Self, m: ModuleId, sp: tok::Span) bool {
        if m as usize >= self.co_inst.len() {
            return false;
        }
        let row = self.co_inst.at(m as usize);
        let k = sp.start as u64 << 32 | sp.end as u64;
        for i in 0..row.len() {
            if row[i] == k {
                return true;
            }
        }
        return false;
    }

    /// The coroutine and cancellation reachability of the whole package from its current syntax: one
    /// scan per module (`co_scan`), then `reach_solve`. Every body must be live.
    pub(package) fn reach_compute(self: &mut Self) {
        let cx = self.reach_ctx();
        let mut scans = Vector::<ReachScan>::with_capacity(self.modules.len());
        for m in 0..self.modules.len() {
            scans.push(self.co_scan(m, &cx));
        }
        self.reach_solve(&scans);
    }

    /// The inputs every module's scan shares (`co_scan`).
    pub(package) fn reach_ctx(self: &Self) ReachCtx {
        let mut cx = ReachCtx {
            rt: false,
            ent: Vector::<u64>::new(),
            ent_p: Vector::<u32>::new(),
            acc: DefId { module: 0, node: NODE_NONE },
            req: NODE_NONE,
            tsh: NODE_NONE,
            task_mid: -1,
        };
        let rt = self.find("std::parallel::runtime");
        if rt < 0 {
            return cx;
        }
        cx.rt = true;
        self.co_entries(&mut cx.ent, &mut cx.ent_p);
        let acc = self.glob_lookup(rt as ModuleId, "cancel_accept", false);
        cx.acc = DefId { module: acc.mid, node: acc.node };
        cx.req = self.glob_lookup(rt as ModuleId, "request_cancel", false).node;
        cx.tsh = self.glob_lookup(rt as ModuleId, "try_shutdown", false).node;
        cx.task_mid = self.find("std::parallel::task");
        return cx;
    }

    // The kind of declaration `d`: a node of another module is in its module arena, which every
    // module keeps (a call or a name reaches another module's body arena never).
    fn decl_kind(self: &Self, m: usize, d: DefId) NodeKind {
        assert(d.module as usize == m || (d.node & NODE_BODY) == 0, "another module's body node is never named");
        return self.module_ast_const(d.module).at_const(d.node).kind;
    }

    /// Scan module `m` for the reachability (`ReachScan`): its bodies and checked tables must be live.
    /// One pass over its nodes builds the declaration table and keeps, in node order, the sites the
    /// records come from; a second pass over the sites writes the records.
    pub(package) fn co_scan(self: &Self, m: usize, cx: &ReachCtx) ReachScan {
        let mut s = ReachScan::new();
        if !cx.rt || !self.modules.at(m).has_ast {
            return s;
        }
        let a = self.module_ast_const(m as ModuleId);
        let src = self.modules.at(m).source.as_str();
        let pth = self.modules.at(m).path.as_str();
        let spar = runtime_path(pth);
        let in_std = pth.starts_with("std::") || pth.starts_with("__std::");
        let cancel = cx.acc.node != NODE_NONE;
        let nb9 = a.nodes.len();
        let nn9 = a.nnodes();
        s.nb = nb9 as u32;
        s.nn = nn9 as u32;
        let mut dm_span = Vector::<u64>::with_capacity(nn9 / 64 + 8);
        let mut dm_node = Vector::<u32>::with_capacity(nn9 / 64 + 8);
        let mut callee = Vector::<u64>::new(); // bit set over dense nodes: nodes in callee position
        callee.resize_default(nn9 / 64 + 1);
        // The nodes the records come from: calls, `for` loops, `?` conversions, and the nodes of
        // function type that can name a function as a value (outside std::parallel).
        let mut sites = Vector::<u32>::with_capacity(nn9 / 12 + 8);
        // Per site: 1 when it may name a function as a value, 2 for an operator `agg_op_name` names.
        let mut site_named = Vector::<u8>::with_capacity(nn9 / 12 + 8);
        for k in 0..nn9 {
            let ni = Ast::nth_id_n(nb9, k);
            let n = a.at_const(ni);
            let nk = n.kind;
            if nk == NodeKind::NODE_FUNCTION || nk == NodeKind::NODE_CLOSURE {
                dm_span.push(n.span.start as u64 << 32 | n.span.end as u64);
                dm_node.push(ni);
            } else if nk == NodeKind::NODE_FOR {
                sites.push(ni);
                site_named.push(0);
            } else if !spar && nk == NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Question {
                sites.push(ni);
                site_named.push(1);
            } else if nk == NodeKind::NODE_BINARY || nk == NodeKind::NODE_ASSIGNMENT {
                if agg_op_name(a, n).len() != 0 {
                    sites.push(ni);
                    site_named.push(2);
                }
            } else if nk != NodeKind::NODE_CALL {
                if !spar && (nk == NodeKind::NODE_IDENTIFIER || nk == NodeKind::NODE_MEMBER && n.as_member().path || nk == NodeKind::NODE_GENERIC_SPECIALIZATION) {
                    let nt = a.type_of(ni);
                    if nt != TYPE_NONE && a.type_at(nt).kind == TypeKind::TYPE_FUNCTION {
                        sites.push(ni);
                        site_named.push(1);
                    }
                }
            } else {
                sites.push(ni);
                site_named.push(0);
                // Mark the callee and the nodes it names through (turbofish, path segment).
                let mut c = n.as_data.call.callee;
                loop {
                    let ck = a.dense(c);
                    callee.set(ck / 64, callee[ck / 64] | 1u64 << (ck % 64) as u64);
                    let cn = a.at_const(c);
                    if cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                        c = cn.as_data.specialization.expression;
                    } else if cn.kind == NodeKind::NODE_MEMBER {
                        c = cn.as_data.member.member;
                    } else {
                        break;
                    }
                }
            }
        }
        if cancel {
            s.c_row = dm_span.clone();
        }
        // Sorted by start: the declarations inside one are the run that follows it while their
        // starts stay below its end.
        sort_spans(&mut dm_span, &mut dm_node);
        let mut open = CO_NONE; // the innermost declaration whose span is still open
        let nd = dm_span.len();
        s.d_span.reserve(nd);
        s.d_parent.reserve(nd);
        s.d_node.reserve(nd);
        s.d_clo.reserve(nd);
        s.d_need.reserve(nd);
        for x in 0..nd {
            let sp = dm_span[x];
            let st = (sp >> 32) as u32;
            while open != CO_NONE && (s.d_span[open as usize] & 0xFFFFFFFFu64) as u32 <= st {
                open = s.d_parent[open as usize];
            }
            s.d_span.push(sp);
            s.d_parent.push(open);
            s.d_node.push(dm_node[x]);
            let mut clo: u8 = 0;
            if a.at_const(dm_node[x]).kind == NodeKind::NODE_CLOSURE {
                clo = 1;
            }
            s.d_clo.push(clo);
            s.d_need.push(0);
            open = x as u32;
        }
        s.s_prop.push(0);
        let nsi = sites.len();
        s.r_decl.reserve(nsi);
        s.r_tgt.reserve(nsi);
        s.r_site.reserve(nsi);
        s.r_chk.reserve(nsi);
        if cancel {
            s.c_span.reserve(nsi);
            s.c_tgt.reserve(nsi);
        }
        let mut hint = CO_NONE; // the previous site's declaration
        for si in 0..sites.len() {
            let ni = sites[si];
            if site_named[si] == 1 {
                // Most of these sites are callees: test that before reading the node.
                let ck = a.dense(ni);
                if (callee[ck / 64] >> (ck % 64) as u64 & 1u64) != 0 {
                    continue;
                }
            }
            let n = a.at_const(ni);
            if site_named[si] == 2 {
                // A recorded operator method is a record of the operator loop below.
                if a.op_method.get(&ni).is_some() {
                    continue;
                }
                let d = s.decl_near(n.span, hint);
                hint = d;
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(CO_TGT_OP | fnv(agg_op_name(a, n)) & 0xFFFFFFFFu64);
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                continue;
            }
            let nk = n.kind;
            if nk == NodeKind::NODE_CALL {
                let d = s.decl_near(n.span, hint);
                hint = d;
                let cd = n.as_data.call;
                let mut t = pin_callee(a, ni, cd.callee);
                if cancel && t.node != NODE_NONE {
                    if !s.c_used && !pth.starts_with("std::") && (cx.task_mid >= 0 && t.module == cx.task_mid as ModuleId || t.module == cx.acc.module && (t.node == cx.req || t.node == cx.tsh)) {
                        s.c_used = true;
                    }
                    // A ctor, variant or type call runs no body.
                    if t.module == cx.acc.module && t.node == cx.acc.node || self.decl_kind(m, t) == NodeKind::NODE_FUNCTION {
                        s.c_span.push(n.span.start as u64 << 32 | n.span.end as u64);
                        s.c_tgt.push(def_key(t));
                    }
                }
                if t.node != NODE_NONE {
                    let tk = self.decl_kind(m, t);
                    if tk != NodeKind::NODE_FUNCTION && tk != NodeKind::NODE_CLOSURE {
                        if tk == NodeKind::NODE_STRUCT || tk == NodeKind::NODE_ENUM || tk == NodeKind::NODE_VARIANT || tk == NodeKind::NODE_TYPE_ALIAS {
                            // Ctor/variant/type call: no body to run.
                            continue;
                        }
                        // Pinned to the field or binding that holds the callee: a fn value.
                        t = DefId { module: 0, node: NODE_NONE };
                    }
                }
                if t.node == NODE_NONE {
                    if a.is_free_call(ni, src) {
                        // An explicit drop: every conformance `free` is marked with the seeds.
                        continue;
                    }
                    if d == CO_NONE {
                        continue;
                    }
                    let cn = named_node(a, cd.callee);
                    if a.at_const(cn).kind == NodeKind::NODE_IDENTIFIER && a.resolution_def(cn).node == NODE_NONE {
                        // A compiler intrinsic (`type_info`, `zeroed`, ..): a fn value is bound.
                        continue;
                    }
                    // A call to the declaration's own parameter: a need of a function, checked at its
                    // call sites. A closure's call sites are fn-value calls nothing pins.
                    let pr = a.resolution_def(cd.callee);
                    if s.d_clo[d as usize] == 0 && pr.node != NODE_NONE && pr.module == m as ModuleId && a.at_const(
                        pr.node,
                    ).kind == NodeKind::NODE_PARAMETER {
                        let pi = param_index(a, s.d_node[d as usize], pr.node);
                        if pi >= 0 && pi < 64 {
                            s.d_need.set(d as usize, s.d_need[d as usize] | 1u64 << pi as u64);
                            continue;
                        }
                    }
                    if spar {
                        continue;
                    }
                    s.r_decl.push(d);
                    s.r_tgt.push(CO_TGT_ESC);
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                    continue;
                }
                // Every entry API lives in std::parallel.
                let tpar = self.modules.at(t.module as usize).path.as_str().starts_with("std::parallel");
                if !spar && tpar {
                    let tk = def_key(t);
                    for e in 0..cx.ent.len() {
                        if cx.ent[e] != tk {
                            continue;
                        }
                        let arg = site_arg(a, ni, cx.ent_p[e]);
                        let an = if arg != NODE_NONE {
                            named_node(a, arg)
                        } else {
                            NODE_NONE
                        };
                        if an != NODE_NONE && a.at_const(an).kind == NodeKind::NODE_CLOSURE {
                            s.seeds.push(def_key(DefId { module: m as ModuleId, node: an }));
                        } else if an != NODE_NONE && named_decl(a, an).node != NODE_NONE {
                            s.seeds.push(def_key(named_decl(a, an)));
                        } else {
                            // An entry the tracker cannot pin: any fn value may run.
                            s.seeds.push(CO_TGT_ESC);
                        }
                    }
                }
                if d != CO_NONE {
                    self.co_site(&mut s, a, m, ni, d, spar, in_std, tpar);
                    s.r_decl.push(d);
                    s.r_tgt.push(def_key(t));
                    s.r_site.push(s.s_bad.len() as u32 - 1);
                    s.r_chk.push(1);
                }
                continue;
            }
            let mut t = DefId { module: 0, node: NODE_NONE };
            if nk == NodeKind::NODE_FOR {
                // The loop's `next`, when it iterates an iterator.
                switch a.call_info_of(ni) {
                    Some(v) => {
                        t = DefId { module: (v >> 40) as ModuleId, node: (v >> 8 & 0xFFFFFFFFu64) as NodeId };
                        if cancel {
                            s.c_span.push(n.span.start as u64 << 32 | n.span.end as u64);
                            s.c_tgt.push(def_key(t));
                        }
                    },
                    _ => {},
                }
            } else {
                // A function named as a value (not called here) has a function type; a `?`
                // conversion names one too. Not in callee position (tested above): a function, not
                // the declaration's own name.
                let r = a.resolution_def(ni);
                if r.node != NODE_NONE && self.decl_kind(m, r) == NodeKind::NODE_FUNCTION && !(r.module == m as ModuleId && a.ext_name(
                    r.node,
                ) == ni) {
                    t = r;
                    s.esc.push(def_key(r));
                }
            }
            if t.node == NODE_NONE {
                continue;
            }
            let d = s.decl_near(n.span, hint);
            hint = d;
            if d != CO_NONE {
                s.r_decl.push(d);
                s.r_tgt.push(def_key(t));
                s.r_site.push(CO_NONE);
                s.r_chk.push(0);
            }
        }
        // An operator node calls the method the checker chose, in node order.
        if a.op_method.len() != 0 {
            let mut opn = Vector::<u32>::new();
            let mut ki = a.op_method.keys();
            loop {
                switch ki.next() {
                    Some(k) => {
                        opn.push(*k);
                    },
                    _ => {
                        break;
                    },
                }
            }
            opn.sort();
            for i in 0..opn.len() {
                let v = *a.op_method.get(&opn[i]).unwrap();
                let osp = a.at_const(opn[i]).span;
                let d = s.decl_at(osp);
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(v);
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                if cancel {
                    s.c_span.push(osp.start as u64 << 32 | osp.end as u64);
                    s.c_tgt.push(v);
                }
            }
        }
        // A user `Deref` hop calls its method from the node that dereferences.
        for i in 0..a.deref_uses.len() {
            let du = a.deref_uses.at(i);
            let dsp = a.at_const(du.node).span;
            let d = s.decl_at(dsp);
            for k in 0..du.n {
                let dm = du.method[k as usize];
                if dm.node == NODE_NONE {
                    continue;
                }
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(def_key(dm));
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                if cancel {
                    s.c_span.push(dsp.start as u64 << 32 | dsp.end as u64);
                    s.c_tgt.push(def_key(dm));
                }
            }
        }
        // `SeqIndex` slice patterns call `len`, `index`, and `index_range`.
        for i in 0..a.seq_pats.len() {
            let spu = a.seq_pats.at(i);
            let ssp = a.at_const(spu.node).span;
            let d = s.decl_at(ssp);
            let mds: [DefId; 3] = [spu.len_md, spu.index_md, spu.range_md];
            for k in 0..3 {
                let dm = mds[k];
                if dm.node == NODE_NONE {
                    continue;
                }
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(def_key(dm));
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                if cancel {
                    s.c_span.push(ssp.start as u64 << 32 | ssp.end as u64);
                    s.c_tgt.push(def_key(dm));
                }
            }
        }
        // `MatchView` patterns call `view`.
        for i in 0..a.match_views.len() {
            let mvu = a.match_views.at(i);
            let msp = a.at_const(mvu.node).span;
            let d = s.decl_at(msp);
            if mvu.view_md.node != NODE_NONE {
                if d != CO_NONE {
                    s.r_decl.push(d);
                    s.r_tgt.push(def_key(mvu.view_md));
                    s.r_site.push(CO_NONE);
                    s.r_chk.push(0);
                }
                if cancel {
                    s.c_span.push(msp.start as u64 << 32 | msp.end as u64);
                    s.c_tgt.push(def_key(mvu.view_md));
                }
            }
        }
        return s;
    }

    // The facts the solve reads of call site `ni` in declaration `d` of module `m` (`ReachScan.s_*`):
    // which parameters' arguments a need check rejects, which of the caller's parameters it passes
    // for them, whether a call into std::parallel (`tpar`) passes a fn value the tracker cannot pin
    // (and hands a caller's parameter on: a need of the caller), and whether it dispatches through a
    // `dyn` receiver (read for std code only). An argument passes a check when it is a closure (on
    // with `d`), a named function (marked by its own record) or a parameter of function `d` (a need
    // of `d` by the fixpoint). A site inside std::parallel is its own dispatch: every check passes.
    fn co_site(
        self: &Self,
        s: &mut ReachScan,
        a: &Ast,
        m: usize,
        ni: NodeId,
        d: u32,
        spar: bool,
        in_std: bool,
        tpar: bool,
    ) {
        let clo = s.d_clo[d as usize] != 0;
        let dn = s.d_node[d as usize];
        let mut bad: u64 = 0;
        let mut par: u8 = 0;
        let nargs = a.at_const(ni).as_data.call.args.len;
        for p in 0..64u32 {
            if p > nargs {
                break; // past the receiver and every argument
            }
            let arg = site_arg(a, ni, p);
            if arg == NODE_NONE {
                continue;
            }
            let an = named_node(a, arg);
            if !clo {
                let pr = a.resolution_def(an);
                if pr.node != NODE_NONE && pr.module == m as ModuleId && a.at_const(pr.node).kind == NodeKind::NODE_PARAMETER {
                    let q = param_index(a, dn, pr.node);
                    if q >= 0 && q < 64 {
                        s.prop.push((p << 8 | q as u32) as u16);
                    }
                }
            }
            if !spar && !self.co_arg_ok(a, m, an, clo, dn) {
                bad = bad | 1u64 << p as u64;
            }
        }
        if !spar && tpar {
            let args = a.at_const(ni).as_data.call.args;
            for j in 0..args.len {
                let arg = a.list(args)[j as usize];
                if !fn_valued(a, arg) {
                    continue;
                }
                let an = named_node(a, arg);
                if !self.co_arg_ok(a, m, an, clo, dn) {
                    par = par | CO_PAR_BAD;
                }
                // A fn value handed to std::parallel may run on a coroutine later: a parameter of
                // the caller handed on is a need of the caller.
                let pr = a.resolution_def(an);
                if !clo && pr.node != NODE_NONE && pr.module == m as ModuleId && a.at_const(pr.node).kind == NodeKind::NODE_PARAMETER {
                    let q = param_index(a, dn, pr.node);
                    if q >= 0 && q < 64 {
                        s.d_need.set(d as usize, s.d_need[d as usize] | 1u64 << q as u64);
                    }
                }
            }
        }
        if in_std && dyn_receiver(a, ni) {
            par = par | CO_DYN;
        }
        s.s_bad.push(bad);
        s.s_par.push(par);
        s.s_prop.push(s.prop.len() as u32);
    }

    // Does argument `an` (its named node) of a call in declaration `dn` (a closure when `clo`) pass a
    // need check: a closure, a named function, or a parameter of function `dn`?
    fn co_arg_ok(self: &Self, a: &Ast, m: usize, an: NodeId, clo: bool, dn: NodeId) bool {
        if a.at_const(an).kind == NodeKind::NODE_CLOSURE {
            return true;
        }
        let r = named_decl(a, an);
        if r.node == NODE_NONE {
            return false;
        }
        let rk = self.decl_kind(m, r);
        if rk == NodeKind::NODE_FUNCTION {
            return true;
        }
        return rk == NodeKind::NODE_PARAMETER && r.module == m as ModuleId && !clo && param_index(a, dn, r.node) >= 0;
    }

    /// Solve the coroutine and cancellation reachability over one scan per module (`co_scan`):
    /// co_spans, co_inst and co_fnv, then cancel_marks, cancel_fnv and cancel_used.
    ///
    /// co_spans holds the functions and closures a coroutine can execute. Seeds are the entry
    /// arguments of the coroutine entry APIs (`CO_ENTRY_*`; `launch` desugars to `runtime::submit`);
    /// the closure marks, from every marked decl, everything declared inside it and every decl it
    /// reaches, std included:
    ///   - a pinned call reaches its callee; a call to an interface method reaches the method and
    ///     every conformance method of the same name (a bound or `dyn` dispatch, class-hierarchy
    ///     style);
    ///   - an implicit call reaches its method: a `for` loop's `next`, an operator method, a
    ///     user `Deref` hop, and every `free` of a conformance (a drop runs anywhere); an operator
    ///     on an aggregate or type parameter that emission dispatches (`agg_op_name`) reaches the
    ///     interface methods of that name, and through them their conformances;
    ///   - a function named as a value reaches it;
    ///   - a call to the decl's own parameter makes that parameter a NEED of a function: each call
    ///     site of the function must pass a closure, a named function, or a parameter of its own
    ///     function (which becomes a need in turn); a function entered any other way, or any other
    ///     call to a fn value, reaches every fn value of the package (every closure, every function
    ///     named as a value outside std::parallel).
    /// std::parallel runs fn values only through its own dispatch: coroutine entries (seeded at
    /// their public APIs), jobs and pool threads, and its own commit and hook functions; its calls
    /// to fn values and its functions named as values add nothing. A call into it from outside
    /// passes each argument that can hold a fn value under the need rule (`co_site`), so a fn
    /// value it stores and runs later is reached.
    /// std decls join co_spans only when their bodies can run user code (a std loop is otherwise
    /// bounded by its inputs), and never in std::parallel; those that run it only through bound
    /// dispatch also join co_inst, whose ticks each instance decides at emission.
    ///
    /// cancel_marks holds the decl spans of every function and closure whose body can reach
    /// `runtime::cancel_accept`. Seeded at direct calls to the acceptance leaf, then closed upward:
    /// a call to a marked callee (a `for` loop's `next` included) marks the decls enclosing the call
    /// site, and a marked conformance method marks the interface methods of its name, whose call
    /// sites a bound or `dyn` dispatch pins. A call to a fn value nothing pins marks nothing: when
    /// some fn value of `co_fnv` is marked (`cancel_fnv`), every such call carries its own check.
    pub(package) fn reach_solve(self: &mut Self, scans: &Vector<ReachScan>) {
        let nm = self.modules.len();
        assert(scans.len() == nm, "one reachability scan per module");
        self.co_state = 1;
        self.co_spans.truncate(0);
        self.co_spans.resize_default(nm);
        self.co_fnv.truncate(0);
        self.co_inst.truncate(0);
        self.cancel_state = 1;
        self.cancel_fnv = false;
        self.cancel_fnv_mask = 0;
        self.cancel_used = false;
        self.cancel_marks.truncate(0);
        self.cancel_marks.resize_default(nm);
        let rt = self.find("std::parallel::runtime");
        if rt < 0 {
            // No coroutine runtime loaded: nothing can launch or accept a cancellation.
            return;
        }
        let mut g = CoGraph {};
        for m in 0..nm {
            let pth = self.modules.at(m).path.as_str();
            let mut sm: u8 = 0;
            if runtime_path(pth) {
                sm = 2;
            } else if pth.starts_with("std::") || pth.starts_with("__std::") {
                sm = 1;
            }
            g.stdm.push(sm);
        }
        // One slot per node of every scanned module.
        let mut total: usize = 0;
        let mut total_decls: usize = 0;
        let mut total_recs: usize = 0;
        g.ix_start.reserve(nm + 1);
        g.nb.reserve(nm);
        for m in 0..nm {
            g.ix_start.push(total);
            g.nb.push(scans.at(m).nb as usize);
            total += scans.at(m).nn as usize;
            total_decls += scans.at(m).d_span.len();
            total_recs += scans.at(m).r_decl.len();
        }
        g.ix_start.push(total);
        g.ix.resize_default(total);
        g.start.reserve(nm + 1);
        g.span.reserve(total_decls);
        g.parent.reserve(total_decls);
        g.lim.reserve(total_decls);
        g.dmod.reserve(total_decls);
        g.node.reserve(total_decls);
        g.closure.reserve(total_decls);
        g.need.reserve(total_decls);
        for m in 0..nm {
            let sc = scans.at(m);
            let base = g.span.len() as u32;
            g.start.push(base);
            let ix0 = g.ix_start[m];
            for x in 0..sc.d_span.len() {
                g.span.push(sc.d_span[x]);
                let pa = sc.d_parent[x];
                g.parent.push(
                    if pa == CO_NONE {
                        CO_NONE
                    } else {
                        base + pa
                    },
                );
                g.lim.push(base + sc.d_span.len() as u32);
                g.dmod.push(m as u32);
                let dn = sc.d_node[x];
                g.node.push(dn);
                g.closure.push(sc.d_clo[x]);
                g.need.push(sc.d_need[x]);
                let k = if (dn & NODE_BODY) != 0 {
                    sc.nb as usize + (dn & NODE_BODY_MASK) as usize
                } else {
                    dn as usize
                };
                g.ix.set(ix0 + k, base + x as u32 + 1);
            }
        }
        g.start.push(g.span.len() as u32);
        let nd = g.span.len();
        g.on.resize_default(nd);
        g.marked.resize_default(nd);
        g.in_esc.resize_default(nd);
        g.ureach.resize_default(nd);
        g.spans.resize_default(nm);
        g.inst.resize_default(nm);
        for d in 0..nd {
            if g.closure[d] != 0 {
                g.add_esc(d as u32);
            }
        }
        // The interface and conformance methods, by name: an operator dispatched at emission reaches
        // the interface methods of its method's name.
        let mut ifm = Vector::<u64>::new(); // name hash << 32 | index into `defs`
        let mut imp = Vector::<u64>::new();
        let mut defs = Vector::<u64>::new(); // module << 32 | node
        self.co_dispatch(&mut ifm, &mut imp, &mut defs);
        // `ifm` sorted: the methods of one name are one run, in `ifm` order (the index ascends).
        let mut ifs = ifm.clone();
        ifs.sort();
        // Pre-count dispatch (CHA) edges so record tables allocate once without geometric doubling.
        let mut cha_n: usize = 0;
        for i in 0..ifm.len() {
            let h = ifm[i] >> 32;
            let mut l: usize = 0;
            let mut hi = imp.len();
            while l < hi {
                let mid = (l + hi) / 2;
                if imp[mid] >> 32 < h {
                    l = mid + 1;
                } else {
                    hi = mid;
                }
            }
            while l < imp.len() && imp[l] >> 32 == h {
                cha_n += 1;
                l += 1;
            }
        }
        // Records, attached to their innermost decl: the target decl (or CO_ESC), the call site whose
        // arguments a need of the target checks (module << 32 | its index in that module's scan;
        // CO_NO_SITE: none), and whether the entry is checked (a call site, or a conformance reached
        // through its interface method's call sites).
        let rec_cap = total_recs + cha_n;
        let mut r_decl = Vector::<u32>::with_capacity(rec_cap);
        let mut r_tgt = Vector::<u32>::with_capacity(rec_cap);
        let mut r_site = Vector::<u64>::with_capacity(rec_cap);
        let mut r_chk = Vector::<u8>::with_capacity(rec_cap);
        let mut seeds = Vector::<u32>::new();
        let mut seed_esc = false;
        for m in 0..nm {
            let sc = scans.at(m);
            let base = g.start[m];
            for i in 0..sc.r_decl.len() {
                let d = base + sc.r_decl[i];
                let tk = sc.r_tgt[i];
                if tk == CO_TGT_ESC {
                    r_decl.push(d);
                    r_tgt.push(CO_ESC);
                    r_site.push(CO_NO_SITE);
                    r_chk.push(0);
                    continue;
                }
                if (tk & CO_TGT_OP) != 0 {
                    let h = tk & 0xFFFFFFFFu64;
                    // The first entry of the name's run.
                    let mut lo: usize = 0;
                    let mut hi = ifs.len();
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        if ifs[mid] >> 32 < h {
                            lo = mid + 1;
                        } else {
                            hi = mid;
                        }
                    }
                    for j in lo..ifs.len() {
                        if ifs[j] >> 32 != h {
                            break;
                        }
                        let dm = defs[(ifs[j] & 0xFFFFFFFFu64) as usize];
                        let md = g.decl_of((dm >> 32) as ModuleId, (dm & 0xFFFFFFFFu64) as NodeId);
                        if md != CO_NONE {
                            r_decl.push(d);
                            r_tgt.push(md);
                            r_site.push(CO_NO_SITE);
                            r_chk.push(0);
                        }
                    }
                    continue;
                }
                let td = g.decl_of((tk >> 32) as ModuleId, (tk & 0xFFFFFFFFu64) as NodeId);
                if td == CO_NONE {
                    continue;
                }
                r_decl.push(d);
                r_tgt.push(td);
                r_site.push(
                    if sc.r_site[i] == CO_NONE {
                        CO_NO_SITE
                    } else {
                        m as u64 << 32 | sc.r_site[i] as u64
                    },
                );
                r_chk.push(sc.r_chk[i]);
            }
            for i in 0..sc.seeds.len() {
                let k = sc.seeds[i];
                let sd = if k == CO_TGT_ESC {
                    CO_NONE
                } else {
                    g.decl_of((k >> 32) as ModuleId, (k & 0xFFFFFFFFu64) as NodeId)
                };
                if sd != CO_NONE {
                    seeds.push(sd);
                } else {
                    // An entry the tracker cannot pin: any fn value may run.
                    seed_esc = true;
                }
            }
            for i in 0..sc.esc.len() {
                let k = sc.esc[i];
                let rd = g.decl_of((k >> 32) as ModuleId, (k & 0xFFFFFFFFu64) as NodeId);
                if rd != CO_NONE {
                    g.add_esc(rd);
                }
            }
        }
        // Dispatch: an interface method reaches every conformance method of its name, a checked
        // entry (the method's call sites check the conformance's needs, merged below).
        let free_h = fnv("free") & 0xFFFFFFFFu64;
        let mut frees = Vector::<u32>::new();
        for i in 0..imp.len() {
            if imp[i] >> 32 == free_h {
                let df = defs[(imp[i] & 0xFFFFFFFFu64) as usize];
                let fd = g.decl_of((df >> 32) as ModuleId, (df & 0xFFFFFFFFu64) as NodeId);
                if fd != CO_NONE {
                    frees.push(fd);
                }
            }
        }
        let cha0 = r_decl.len();
        for i in 0..ifm.len() {
            let h = ifm[i] >> 32; // the name hash
            // The first conformance of this name: the sorted run starts at the lower bound.
            let mut l: usize = 0;
            let mut hi = imp.len();
            while l < hi {
                let mid = (l + hi) / 2;
                if imp[mid] >> 32 < h {
                    l = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let dm = defs[(ifm[i] & 0xFFFFFFFFu64) as usize];
            let md = g.decl_of((dm >> 32) as ModuleId, (dm & 0xFFFFFFFFu64) as NodeId);
            while l < imp.len() && imp[l] >> 32 == h {
                let di = defs[(imp[l] & 0xFFFFFFFFu64) as usize];
                let id = g.decl_of((di >> 32) as ModuleId, (di & 0xFFFFFFFFu64) as NodeId);
                if md != CO_NONE && id != CO_NONE {
                    r_decl.push(md);
                    r_tgt.push(id);
                    r_site.push(CO_NO_SITE);
                    r_chk.push(1);
                }
                l += 1;
            }
        }
        // Records by target (counting sort): a need and a user-reach level flow from a record's
        // target to its decl.
        let nr = r_decl.len();
        let mut t_start = Vector::<u32>::new();
        t_start.resize_default(nd + 1);
        for i in 0..nr {
            let t = r_tgt[i];
            if t != CO_ESC {
                t_start.set(t as usize + 1, t_start[t as usize + 1] + 1);
            }
        }
        for d in 0..nd {
            t_start.set(d + 1, t_start[d + 1] + t_start[d]);
        }
        let mut t_ix = Vector::<u32>::new();
        t_ix.resize_default(t_start[nd] as usize);
        let mut cur = Vector::<u32>::with_capacity(nd);
        for d in 0..nd {
            cur.push(t_start[d]);
        }
        for i in 0..nr {
            let t = r_tgt[i];
            if t != CO_ESC {
                t_ix.set(cur[t as usize] as usize, i as u32);
                cur.set(t as usize, cur[t as usize] + 1);
            }
        }
        // Needs, by a worklist over decls: a site that passes its own function's parameter for a need
        // makes that parameter a need; an interface method's call sites check its conformances'
        // needs. A decl enters the list once, then again only when it gains a bit.
        let mut wq = Vector::<u32>::new();
        let mut inq = Vector::<u8>::new();
        inq.resize_default(nd);
        for d in 0..nd {
            if g.need[d] != 0 {
                wq.push(d as u32);
                inq.set(d, 1);
            }
        }
        let mut wi: usize = 0;
        while wi < wq.len() {
            assert(wq.len() <= nd * 65, "a decl re-enters the need list only when it gains a bit");
            let t = wq[wi] as usize;
            wi += 1;
            inq.set(t, 0);
            for k in t_start[t]..t_start[t + 1] {
                let i = t_ix[k as usize] as usize;
                let d = r_decl[i] as usize;
                let old = g.need[d];
                if i >= cha0 {
                    g.need.set(d, old | g.need[t]);
                } else if r_site[i] != CO_NO_SITE && g.closure[d] == 0 {
                    let sc = scans.at((r_site[i] >> 32) as usize);
                    let si = (r_site[i] & 0xFFFFFFFFu64) as usize;
                    for j in sc.s_prop[si]..sc.s_prop[si + 1] {
                        let pq = sc.prop[j as usize];
                        if (g.need[t] >> (pq >> 8) as u64 & 1u64) != 0 {
                            g.need.set(d, g.need[d] | 1u64 << (pq & 0xFFu16) as u64);
                        }
                    }
                }
                if g.need[d] != old && inq[d] == 0 {
                    wq.push(d as u32);
                    inq.set(d, 1);
                }
            }
        }
        // A std body can run user code when it calls a fn value or a `dyn` method (always), dispatches
        // through a bound (only in instances binding a type whose methods can be user code), or calls
        // such a std body; any other std loop is bounded by its inputs and gets no tick.
        let mut iface = Vector::<u8>::new();
        iface.resize_default(nd);
        for i in 0..ifm.len() {
            let dm = defs[(ifm[i] & 0xFFFFFFFFu64) as usize];
            let md = g.decl_of((dm >> 32) as ModuleId, (dm & 0xFFFFFFFFu64) as NodeId);
            if md != CO_NONE {
                iface.set(md as usize, 1);
            }
        }
        let mut r_std = Vector::<u8>::new(); // per record below `cha0`: its decl is std code
        r_std.resize_default(cha0);
        for i in 0..cha0 {
            let d = r_decl[i];
            if g.stdm[g.module_of(d)] == 0 {
                continue;
            }
            r_std.set(i, 1);
            let t = r_tgt[i];
            let mut u: u8 = 0;
            if t == CO_ESC {
                u = 2;
            } else if iface[t as usize] != 0 {
                u = 1;
                if r_site[i] != CO_NO_SITE && (scans.at((r_site[i] >> 32) as usize).s_par[(r_site[i] & 0xFFFFFFFFu64) as usize] & CO_DYN) != 0 {
                    u = 2;
                }
            }
            if u > g.ureach[d as usize] {
                g.ureach.set(d as usize, u);
            }
        }
        for d in 0..nd {
            if g.need[d] != 0 {
                g.ureach.set(d, 2);
            }
        }
        // The levels, by a worklist over decls: a decl enters the list once, then again only when its
        // level rises.
        wq.truncate(0);
        wi = 0;
        for d in 0..nd {
            if g.ureach[d] != 0 {
                wq.push(d as u32);
                inq.set(d, 1);
            }
        }
        while wi < wq.len() {
            assert(wq.len() <= nd * 3, "a decl re-enters the user-reach list only when its level rises");
            let t = wq[wi] as usize;
            wi += 1;
            inq.set(t, 0);
            for k in t_start[t]..t_start[t + 1] {
                let i = t_ix[k as usize] as usize;
                let d = r_decl[i] as usize;
                if i < cha0 && r_std[i] != 0 && g.ureach[t] > g.ureach[d] {
                    g.ureach.set(d, g.ureach[t]);
                    if inq[d] == 0 {
                        wq.push(d as u32);
                        inq.set(d, 1);
                    }
                }
            }
        }
        // Records by decl (counting sort).
        let mut r_start = Vector::<u32>::new();
        r_start.resize_default(nd + 1);
        for i in 0..nr {
            let d = r_decl[i] as usize;
            r_start.set(d + 1, r_start[d + 1] + 1);
        }
        for d in 0..nd {
            r_start.set(d + 1, r_start[d + 1] + r_start[d]);
        }
        // Reuse `t_ix` buffer for `r_ix` (`t_ix` is unused past the need/ureach worklists).
        let mut r_ix = t_ix;
        r_ix.truncate(0);
        r_ix.resize_default(nr);
        cur.truncate(0);
        for d in 0..nd {
            cur.push(r_start[d]);
        }
        for i in 0..nr {
            let d = r_decl[i] as usize;
            r_ix.set(cur[d] as usize, i as u32);
            cur.set(d, cur[d] + 1);
        }
        // The closure: a marked decl turns itself and every decl inside it on; an on decl fires its
        // records once. Every decl turns on at most once.
        if seeds.len() != 0 || seed_esc {
            for i in 0..frees.len() {
                g.mark(frees[i]);
            }
        }
        for si in 0..seeds.len() {
            if g.need[seeds[si] as usize] != 0 {
                g.escape(); // an entry's parameters come from no checked site
            }
            g.mark(seeds[si]);
        }
        if seed_esc {
            g.escape();
        }
        let mut qi: usize = 0;
        while qi < g.queue.len() {
            let d = g.queue[qi] as usize;
            qi += 1;
            // Everything declared inside `d` runs inside its span: the run of the module's
            // decls after `d` whose starts fall below its end (spans nest).
            let dend = (g.span[d] & 0xFFFFFFFFu64) as u32;
            let mut k = d + 1;
            while k < g.lim[d] as usize && (g.span[k] >> 32) as u32 < dend {
                if g.on[k] == 0 {
                    g.on.set(k, 1);
                    g.queue.push(k as u32);
                }
                k += 1;
            }
            for ri in r_start[d]..r_start[d + 1] {
                let i = r_ix[ri as usize] as usize;
                let t = r_tgt[i];
                if t == CO_ESC {
                    g.escape();
                    continue;
                }
                let site = r_site[i];
                let sp = if site != CO_NO_SITE {
                    scans.at((site >> 32) as usize).s_par[(site & 0xFFFFFFFFu64) as usize]
                } else {
                    0u8
                };
                if g.need[t as usize] != 0 && !g.escaped {
                    if r_chk[i] == 0 {
                        g.escape(); // entered other than through a call site that checks its needs
                    } else if site != CO_NO_SITE && (scans.at((site >> 32) as usize).s_bad[(site & 0xFFFFFFFFu64) as usize] & g.need[t as usize]) != 0 {
                        g.escape();
                    }
                }
                if !g.escaped && site != CO_NO_SITE && g.stdm[g.module_of(t)] == 2 && (sp & CO_PAR_BAD) != 0 {
                    // A fn value std::parallel stores and runs later that the tracker cannot pin.
                    g.escape();
                }
                g.mark(t);
            }
        }
        // The fn values, for the cancellation analysis below. A closure written as a coroutine entry
        // is consumed by its spawn call: nothing calls it as a fn value.
        let mut seeded = Vector::<u8>::new();
        seeded.resize_default(nd);
        for si in 0..seeds.len() {
            seeded.set(seeds[si] as usize, 1);
        }
        let mut fnv = Vector::<u32>::new(); // the decls of `co_fnv`
        for i in 0..g.esc.len() {
            let e = g.esc[i];
            if g.closure[e as usize] == 0 || seeded[e as usize] == 0 {
                self.co_fnv.push(g.module_of(e) as u64 << 32 | g.node[e as usize] as u64);
                fnv.push(e);
            }
        }
        self.co_spans = replace(&mut g.spans, Vector::<Vector<u64>>::new());
        self.co_inst = replace(&mut g.inst, Vector::<Vector<u64>>::new());
        // Cancellation.
        let acc = self.glob_lookup(rt as ModuleId, "cancel_accept", false);
        if acc.node == NODE_NONE {
            return;
        }
        // The call records of every module, then the dispatch ones: a conformance method that reaches
        // acceptance marks each interface method of its name, as a call from that method's own span.
        let mut c_cap: usize = cha_n;
        for m in 0..nm {
            c_cap += scans.at(m).c_span.len();
        }
        let mut rec_m = Vector::<u32>::with_capacity(c_cap);
        let mut rec_span = Vector::<u64>::with_capacity(c_cap);
        let mut rec_t = Vector::<u64>::with_capacity(c_cap);
        for m in 0..nm {
            let sc = scans.at(m);
            self.cancel_used = self.cancel_used || sc.c_used;
            for i in 0..sc.c_span.len() {
                rec_m.push(m as u32);
                rec_span.push(sc.c_span[i]);
                rec_t.push(sc.c_tgt[i]);
            }
        }
        for i in 0..ifm.len() {
            let h = ifm[i] >> 32; // the name hash
            let dm = defs[(ifm[i] & 0xFFFFFFFFu64) as usize];
            let msp = self.module_ast_const((dm >> 32) as ModuleId).at_const((dm & 0xFFFFFFFFu64) as NodeId).span;
            let mut l: usize = 0;
            let mut hi = imp.len();
            while l < hi {
                let mid = (l + hi) / 2;
                if imp[mid] >> 32 < h {
                    l = mid + 1;
                } else {
                    hi = mid;
                }
            }
            while l < imp.len() && imp[l] >> 32 == h {
                rec_m.push((dm >> 32) as u32);
                rec_span.push(msp.start as u64 << 32 | msp.end as u64);
                rec_t.push(defs[(imp[l] & 0xFFFFFFFFu64) as usize]);
                l += 1;
            }
        }
        // Fixpoint over the call records. A record fires at most once: firing marks its enclosing
        // decls, and only a fresh mark can make another record's target newly reach acceptance. A
        // target is a decl, read at its span (a target that is no decl never reaches acceptance).
        let mut fired = Vector::<u8>::new();
        fired.resize_default(rec_m.len());
        let acck = acc.mid as u64 << 32 | acc.node as u64;
        let mut changed = true;
        while changed {
            changed = false;
            for i in 0..rec_m.len() {
                if fired[i] != 0 {
                    continue;
                }
                let tk = rec_t[i];
                if tk != acck {
                    let tm = (tk >> 32) as ModuleId;
                    let td = g.decl_of(tm, (tk & 0xFFFFFFFFu64) as NodeId);
                    if td == CO_NONE || !self.cancel_marks.at(tm as usize).contains(&g.span[td as usize]) {
                        continue;
                    }
                }
                fired.set(i, 1);
                let m = rec_m[i] as usize;
                let cs = (rec_span[i] >> 32) as u32;
                let ce = (rec_span[i] & 0xFFFFFFFFu64) as u32;
                let row = &scans.at(m).c_row;
                for di in 0..row.len() {
                    let e = *row.at(di);
                    if (e >> 32) as u32 <= cs && ce <= (e & 0xFFFFFFFFu64) as u32 {
                        if !self.cancel_marks.at(m).contains(&e) {
                            self.cancel_marks.index_mut(m).insert(e);
                            changed = true;
                        }
                    }
                }
            }
        }
        for i in 0..fnv.len() {
            let e = fnv[i] as usize;
            let em = g.module_of(e as u32);
            if self.cancel_marks.at(em).contains(&g.span[e]) {
                self.cancel_fnv = true;
                let ea = self.module_ast_const(em as ModuleId);
                let en = g.node[e];
                let nk = ea.at_const(en).kind;
                if nk == NodeKind::NODE_FUNCTION {
                    let fd = ea.ext(en).function;
                    if fd.is_variadic() || fd.params.len >= 31 {
                        self.cancel_fnv_mask = ~0u64;
                    } else {
                        let ar = fd.params.len as u64;
                        if fd.returns.len == 0 {
                            self.cancel_fnv_mask |= 1u64 << ar;
                        } else if fd.returns.len > 1 {
                            self.cancel_fnv_mask |= 1u64 << 32 + ar;
                        } else {
                            let rty = ea.type_of(ea.list(fd.returns)[0]);
                            if rty == Ast::builtin(BuiltinType::BT_VOID) {
                                self.cancel_fnv_mask |= 1u64 << ar;
                            } else if rty != TYPE_NONE && rty != TYPE_ERROR {
                                let rk = ea.type_at(rty).kind;
                                if rk != TypeKind::TYPE_GENERIC && rk != TypeKind::TYPE_ASSOC && rk != TypeKind::TYPE_FIELD_PROJECTION {
                                    self.cancel_fnv_mask |= 1u64 << 32 + ar;
                                } else {
                                    self.cancel_fnv_mask |= 1u64 << ar | 1u64 << 32 + ar;
                                }
                            } else {
                                self.cancel_fnv_mask |= 1u64 << ar | 1u64 << 32 + ar;
                            }
                        }
                    }
                } else if nk == NodeKind::NODE_CLOSURE {
                    let ar = ea.ext(en).closure.params.len as u64;
                    if ar >= 31 {
                        self.cancel_fnv_mask = ~0u64;
                    } else {
                        self.cancel_fnv_mask |= 1u64 << ar | 1u64 << 32 + ar;
                    }
                } else {
                    self.cancel_fnv_mask = ~0u64;
                }
            }
        }
    }

    // Resolve the coroutine entry APIs (`CO_ENTRY_*`) that are loaded: (module << 32 | node) and the
    // entry parameter index of each.
    fn co_entries(self: &Self, out: &mut Vector<u64>, par: &mut Vector<u32>) {
        for e in 0..CO_ENTRY_N {
            let mi = self.find(CO_ENTRY_MOD[e]);
            if mi < 0 {
                continue;
            }
            let mid = mi as ModuleId;
            if CO_ENTRY_TYPE[e].len() == 0 {
                let h = self.glob_lookup(mid, CO_ENTRY_FN[e], false);
                if h.node != NODE_NONE && h.mid == mid {
                    out.push(mid as u64 << 32 | h.node as u64);
                    par.push(CO_ENTRY_PARAM[e]);
                }
                continue;
            }
            let ty = self.glob_lookup(mid, CO_ENTRY_TYPE[e], true);
            if ty.node == NODE_NONE || ty.mid != mid {
                continue;
            }
            let a = self.module_ast_const(mid);
            let src = self.source_of(mid as usize);
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let it = a.list(items)[i as usize];
                let n = a.at_const(it);
                if n.kind != NodeKind::NODE_EXTEND || a.ext(it).extend_def.interface_type != NODE_NONE {
                    continue;
                }
                let tr = a.resolution_def(a.ext(it).extend_def.target_type);
                if tr.node != ty.node || tr.module != mid {
                    continue;
                }
                let ms = a.ext(it).extend_def.items;
                for j in 0..ms.len {
                    let f = a.list(ms)[j as usize];
                    if a.at_const(f).kind == NodeKind::NODE_FUNCTION && fn_name(a, src, f) == CO_ENTRY_FN[e] {
                        out.push(mid as u64 << 32 | f as u64);
                        par.push(CO_ENTRY_PARAM[e]);
                    }
                }
            }
        }
    }

    // Collect the interface methods (`ifm`) and the conformance methods (`imp`, sorted) of every
    // module as (name hash << 32 | index into `defs`, which holds module << 32 | node), the hash cut
    // to 32 bits: a collision only adds an edge.
    fn co_dispatch(self: &Self, ifm: &mut Vector<u64>, imp: &mut Vector<u64>, defs: &mut Vector<u64>) {
        for m in 0..self.modules.len() {
            let a = self.module_ast_const(m as ModuleId);
            let src = self.source_of(m);
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let n = a.at_const(a.list(items)[i as usize]);
                let mut ms = NodeList {};
                let mut conf = false;
                if n.kind == NodeKind::NODE_INTERFACE {
                    ms = a.ext(a.list(items)[i as usize]).interface_def.items;
                } else if n.kind == NodeKind::NODE_EXTEND && a.ext(a.list(items)[i as usize]).extend_def.interface_type != NODE_NONE {
                    ms = a.ext(a.list(items)[i as usize]).extend_def.items;
                    conf = true;
                } else {
                    continue;
                }
                for j in 0..ms.len {
                    let f = a.list(ms)[j as usize];
                    if a.at_const(f).kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let e = (fnv(fn_name(a, src, f)) & 0xFFFFFFFFu64) << 32 | defs.len() as u64;
                    defs.push(m as u64 << 32 | f as u64);
                    if conf {
                        imp.push(e);
                    } else {
                        ifm.push(e);
                    }
                }
            }
        }
        imp.sort();
    }

    /// Can the function or closure declared exactly at `sp` reach the runtime's cancellation
    /// acceptance? False whenever the pass has not run (no coroutine runtime loaded): no
    /// cancellation checks. Exact-span membership: the queried span is always a decl's own span.
    pub(package) fn cancel_on(self: &Self, m: ModuleId, sp: tok::Span) bool {
        if self.cancel_state != 1 {
            return false;
        }
        if m as usize >= self.cancel_marks.len() {
            return false;
        }
        return self.cancel_marks.at(m as usize).contains(&(sp.start as u64 << 32 | sp.end as u64));
    }

    /// Read-only view of module `mid`'s Ast for consumers outside the package (the Core IR lowerer). Asts
    /// live IN PLACE in the module table for their whole life: a stage mutates its module's Ast through a
    /// raw pointer into this slot, never by moving it out, so this read is always the live tree.
    pub(package) const fn module_ast_const(self: &Self, mid: ModuleId) &Ast {
        if self.wl_on {
            self.wl_take_ast(mid, self.modules[mid as usize].ast.get());
        }
        return self.modules[mid as usize].ast.get_ref();
    }

    /// `module_ast_const` for a change: the tree lives in a cell (`Module.ast`), which the parallel stages
    /// change under the module's write lock.
    pub(package) const fn module_ast_ptr(self: &Self, mid: ModuleId) *mut Ast {
        let ap = self.modules[mid as usize].ast.get();
        if self.wl_on {
            self.wl_take_ast(mid, ap);
        }
        return ap;
    }

    /// Module `mid`'s syntax and resolutions without its write lock (`module_ast_const`): what a scan
    /// over every module reads before it picks a candidate; both are frozen in a parallel stage.
    @always_inline
    pub(package) const fn module_syntax(self: &Self, mid: ModuleId) &Ast
        panics if mid as int >= self.modules.view().len()
    {
        return self.modules[mid as usize].ast.get_ref();
    }

    pub(package) fn wl_init(self: &mut Self, nworkers: usize) {
        self.wl_got.get_mut().clear();
        let nw = nworkers.max(1);
        self.wl_slot_tok.clear();
        self.wl_slot_tok.reserve(nw);
        for _ in 0..nw {
            self.wl_slot_tok.push(atm::Atomic::<usize>::new(0));
        }
        self.wl_slot_mid.get_mut().assign_fill(nw, -1);
        self.wl_on = true;
    }

    pub(package) fn wl_set_slot(self: &Self, wid: usize, mid: i64) {
        if wid >= self.wl_slot_tok.len() {
            return;
        }
        unsafe (*self.wl_slot_mid.get()).set(wid, mid);
        if mid >= 0 {
            self.wl_slot_tok.at(wid).store(Ast::itok(), atm::MemoryOrder::Relaxed);
        }
    }

    // Take module `mid`'s write lock when the running task holds the engine lock and not yet the
    // module's lock.
    fn wl_take_ast(self: &Self, mid: ModuleId, ap: *mut Ast) {
        let eng = unsafe atomic::load_usize(self.wl_eng.get(), 0);
        if eng == 0 || eng != Ast::itok() {
            return;
        }
        let a = unsafe &mut *ap;
        if a.wl_held() {
            return;
        }
        a.wl_wait();
        let got = unsafe &mut *self.wl_got.get();
        got.push(mid);
    }

    /// Before the running task waits for the engine lock: release the module write lock it holds
    /// as a checker, and return that module (-1 for none). A holder of a write lock never waits
    /// for the engine lock, so the engine's wait for a write lock ends.
    pub(package) fn wl_eng_begin(self: &Self) i64 {
        let tok = Ast::itok();
        for k in 0..self.wl_slot_tok.len() {
            if self.wl_slot_tok.at(k).load(atm::MemoryOrder::Relaxed) == tok {
                let m = unsafe (*self.wl_slot_mid.get())[k];
                if m >= 0 {
                    unsafe (*self.modules[m as usize].ast.get()).wl_leave();
                }
                return m;
            }
        }
        return -1;
    }

    /// The running task now holds the engine lock: the modules it reads from here on are locked.
    pub(package) fn wl_eng_hold(self: &Self) {
        unsafe atomic::store_usize(self.wl_eng.get(), Ast::itok(), 0);
    }

    /// Before the engine lock's release: drop every write lock the engine took.
    pub(package) fn wl_eng_end(self: &Self) {
        unsafe atomic::store_usize(self.wl_eng.get(), 0, 0);
        let got = unsafe &mut *self.wl_got.get();
        for i in 0..got.len() {
            let mid = got[i] as usize;
            unsafe (*self.modules[mid].ast.get()).wl_leave();
        }
        got.clear();
    }

    /// Whether interface method `f`'s first parameter is of type `Self` (behind references or
    /// pointers): its argument then names the implementor.
    pub(package) const fn self_typed_param0(self: &Self, f: DefId) bool {
        let a = self.module_ast_const(f.module);
        let ps = a.ext(f.node).function.params;
        if ps.len == 0 {
            return false;
        }
        let p0 = a.at_const(a.list(ps)[0]);
        if p0.kind != NodeKind::NODE_PARAMETER || p0.as_data.parameter.ty == NODE_NONE {
            return false;
        }
        let mut t = a.type_of(p0.as_data.parameter.ty);
        for _ in 0..8 {
            if t == TYPE_NONE {
                return false;
            }
            let y = *a.type_at(t);
            if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
                return y.kind == TypeKind::TYPE_GENERIC && a.at_const(y.as_data.decl).kind == NodeKind::NODE_INTERFACE;
            }
            t = y.as_data.elem;
        }
        return false;
    }

    /// Whether function `f`'s first parameter is `self` (a method, not an associated function).
    pub(package) fn self_first(self: &Self, f: DefId) bool {
        let a = self.module_ast_const(f.module);
        let ps = a.ext(f.node).function.params;
        if ps.len == 0 {
            return false;
        }
        let nm = a.at_const(a.at_const(a.list(ps)[0]).as_data.parameter.name).as_data.name.text;
        return self.source_of(f.module as usize).slice(nm.start as usize, nm.end as usize) == "self";
    }

    /// Source text of module `m`, lazily re-reading from disk into `src_cache` when closed-module
    /// compaction released `Module.source`.
    pub(package) fn source_of<'a>(self: &'a Self, m: usize) str<'a> {
        if m >= self.src_released.len() || !self.src_released[m] {
            return self.modules.at(m).source.as_str();
        }
        let c = unsafe &mut *self.src_cache.get();
        for i in 0..c.mods.len() {
            if c.mods[i] as usize == m {
                let s = c.texts.at(i).deref().as_str();
                return unsafe str::from_raw(s.ptr(), s.len());
            }
        }
        let mm = self.modules.at(m);
        let mut mt: i64 = 0;
        let mut id: u64 = 0;
        switch read_module(&mm.path, &mm.file, &mut mt, &mut id) {
            Some(txt) => {
                if id == mm.src_id {
                    c.mods.push(m as u32);
                    c.texts.push(Box::<String>::new(txt));
                    let s = c.texts.at(c.texts.len() - 1).deref().as_str();
                    return unsafe str::from_raw(s.ptr(), s.len());
                }
            },
            None => {},
        }
        return "";
    }

    /// Clear transient lazily-loaded closed-module source texts between LSP requests.
    pub(package) fn clear_src_cache(self: &mut Self) {
        let c = unsafe &mut *self.src_cache.get();
        if c.mods.len() != 0 {
            c.mods = Vector::<u32>::new();
            c.texts = Vector::<Box<String>>::new();
        }
    }

    /// True when module `m`'s analyzed original source equals `text`, without reading disk when
    /// `m`'s source text is released.
    pub(package) const fn orig_source_matches(self: &Self, m: usize, text: str) bool {
        if m < self.src_released.len() && self.src_released[m] {
            return dutil::str_id(text) == self.modules.at(m).src_id;
        }
        return text == self.modules.at(m).orig_source();
    }

    /// Drop `Module.source` for closed disk-backed module `m` so idle LSP memory does not retain
    /// full source text of every closed file; `source_of` / `hydrate_source` reloads on demand.
    pub(package) fn release_source(self: &mut Self, m: usize) {
        if m >= self.modules.len() || files_set() {
            return;
        }
        let mm = &mut self.modules[m];
        if mm.mtime == 0 || mm.file.len() == 0 || mm.implicit_index || mm.orig_src_len != 0xFFFFFFFF || mm.source.len() == 0 || mm.path.as_str().starts_with(
            "__std::",
        ) {
            return;
        }
        if mm.src_id == 0 {
            mm.src_id = dutil::str_id(&mm.source);
        }
        mm.source = String::new();
        if self.src_released.len() < self.modules.len() {
            self.src_released.resize_default(self.modules.len());
        }
        self.src_released.set(m, true);
    }

    /// Reload released source text of module `m` back into `Module.source` (padded for lexing).
    /// Returns false if the disk file changed or became unreadable.
    pub(package) fn hydrate_source(self: &mut Self, m: usize) bool {
        if m >= self.src_released.len() || !self.src_released[m] {
            return true;
        }
        let mm = &mut self.modules[m];
        let mut mt: i64 = 0;
        let mut id: u64 = 0;
        switch read_module(&mm.path, &mm.file, &mut mt, &mut id) {
            Some(txt) => {
                if id != mm.src_id {
                    return false;
                }
                mm.source = txt;
                self.src_released.set(m, false);
                return true;
            },
            None => {
                return false;
            },
        }
    }

    /// Restore released source text of module `m` from an already-loaded in-memory buffer `text`.
    pub(package) fn hydrate_source_from(self: &mut Self, m: usize, text: str) {
        if m >= self.src_released.len() || !self.src_released[m] {
            return;
        }
        let mut s = String::with_capacity(text.len() + lexer::SOURCE_PAD);
        s.push_str(text);
        s.pad_nul(lexer::SOURCE_PAD);
        if dutil::str_id(&s) != self.modules[m].src_id {
            self.modules[m].mtime = 0;
        }
        self.modules[m].source = s;
        self.src_released.set(m, false);
    }

    /// Hydrate `m`, its transitive import closure, and the prelude so TypeChecker/Resolver/Lowerer
    /// can read `Module.source` directly. Returns false if any released file changed on disk.
    pub(package) fn hydrate_closure_sources(self: &mut Self, m: usize) bool {
        if self.src_released.len() == 0 {
            return true;
        }
        if !self.hydrate_source(m) {
            return false;
        }
        for i in 0..self.modules.len() {
            if self.modules[i].prelude && i < self.src_released.len() && self.src_released[i] {
                if !self.hydrate_source(i) {
                    return false;
                }
            }
        }
        let clo = unsafe &*self.module_closure(m as ModuleId);
        let nclo = clo.len();
        let mut mods = Vector::<ModuleId>::with_capacity(nclo);
        for j in 0..nclo {
            mods.push(clo[j]);
        }
        for j in 0..mods.len() {
            let q = mods[j] as usize;
            if q < self.src_released.len() && self.src_released[q] {
                if !self.hydrate_source(q) {
                    return false;
                }
            }
        }
        return true;
    }

    /// Hydrate every released module source in the package. Returns false if any changed on disk.
    pub(package) fn hydrate_all_sources(self: &mut Self) bool {
        let nr = self.src_released.len().min(self.modules.len());
        for i in 0..nr {
            if self.src_released[i] && !self.hydrate_source(i) {
                return false;
            }
        }
        return true;
    }

    /// Approximate owned bytes across the package's retained analyses (the LSP budget's accounting
    /// unit): per-module sources + arenas.
    pub(package) const fn retained_bytes(self: &Self) usize {
        let mut b: usize = 0;
        for i in 0..self.modules.len() {
            let m = self.modules.at(i);
            b += m.source.capacity() + m.ast.get_ref().retained_bytes();
        }
        for i in 0..self.def_refs.len() {
            b += self.def_refs.at(i).capacity() * 16;
        }
        for i in 0..self.item_edges.len() {
            b += self.item_edges.at(i).capacity() * 16;
        }
        for i in 0..self.reach_scans.len() {
            b += self.reach_scans.at(i).retained_bytes();
        }
        return b + self.recur.retained_bytes() + self.prove_cache.retained_bytes();
    }

    /// The index record of declaration node `node` in module `m`, or ITEM_NONE when the node is
    /// not a top-level or associated declaration (`by_node` binary search over the module).
    pub(package) const fn item_of(self: &Self, m: ModuleId, node: NodeId) ItemId {
        if (node & NODE_BODY) != 0 || !self.sched.built || m as usize + 1 >= self.idx().mod_items.len() {
            return ITEM_NONE;
        }
        let mut lo = self.idx().mod_items[m as usize] as usize;
        let mut hi = self.idx().mod_items[m as usize + 1] as usize;
        let ptr = self.sched.by_node_key.as_slice();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let kv = ptr[mid];
            let n = (kv >> 32) as NodeId;
            if n < node {
                lo = mid + 1;
            } else if n > node {
                hi = mid;
            } else {
                return kv as ItemId;
            }
        }
        return ITEM_NONE;
    }

    /// The readiness state of item `it` (acquire: the item's published writes are visible).
    pub(package) fn item_state_at(self: &Self, it: ItemId) u8 {
        return unsafe atomic::load_u8(&self.sched.state[it as usize], 1);
    }

    /// Shift `ItemMeta.start` for items in module `m` at or past `ws` by `delta` (LSP body-only edit).
    pub(package) fn shift_mod_item_starts(self: &mut Self, m: usize, ws: u32, delta: i64) {
        if delta == 0 {
            return;
        }
        let idx = self.index.get_mut();
        if m + 1 >= idx.mod_items.len() {
            return;
        }
        let i0 = idx.mod_items[m] as usize;
        let i1 = idx.mod_items[m + 1] as usize;
        for it in i0..i1 {
            let im = idx.items.index_mut(it);
            if im.start >= ws {
                im.start = (im.start as i64 + delta) as u32;
            }
        }
    }

    /// The readiness state of declaration `node` of module `m`; IS_PARSED for a node with no
    /// record (an unindexed declaration is never checked as an item).
    pub(package) fn item_state(self: &Self, m: ModuleId, node: NodeId) u8 {
        let it = self.item_of(m, node);
        if it == ITEM_NONE {
            return IS_PARSED;
        }
        return self.item_state_at(it);
    }

    /// Move item `it` to state `st` (release: every write before the call is published with the
    /// state). Monotone: a lower state is a programmer error.
    pub(package) fn set_item_state(self: &mut Self, it: ItemId, st: u8) {
        let cur = self.item_state_at(it);
        assert(st >= cur, "item readiness states only move up");
        unsafe atomic::store_u8(self.sched.state.index_mut(it as usize), st, 2);
    }

    /// Record the result-attributability verdict of function `node` of module `m` (`ItemSched.ret_attr`).
    pub(package) fn set_item_ret_attr(self: &mut Self, m: ModuleId, node: NodeId, v: bool) {
        let it = self.item_of(m, node);
        if it == ITEM_NONE {
            return;
        }
        unsafe atomic::store_u8(
            self.sched.ret_attr.index_mut(it as usize),
            if v {
                1u8
            } else {
                0u8
            },
            2,
        );
    }

    /// The recorded verdict of function `node` of module `m`: 1 or 0, 2 while unrecorded, -1 when
    /// it is not an item.
    pub(package) fn item_ret_attr(self: &Self, m: ModuleId, node: NodeId) i32 {
        let it = self.item_of(m, node);
        if it == ITEM_NONE {
            return 0 - 1;
        }
        return unsafe atomic::load_u8(&self.sched.ret_attr[it as usize], 1);
    }

    /// Move item `it` and, for an extend, its member records (the records following it that name
    /// it as owner: a member is checked with its extend) to state `st`.
    pub(package) fn set_item_state_deep(self: &mut Self, it: ItemId, st: u8) {
        self.set_item_state(it, st);
        let n = self.idx().items.len();
        for k in it as usize + 1..n {
            if self.idx().items.at(k).owner != it {
                break;
            }
            self.set_item_state(k as ItemId, st);
        }
    }

    /// Move every item of module `m` to `st` when it is below (a module-wide transition).
    pub(package) fn set_module_states(self: &mut Self, m: usize, st: u8) {
        if !self.sched.built {
            return;
        }
        for it in self.idx().mod_items[m] as usize..self.idx().mod_items[m + 1] as usize {
            if self.item_state_at(it as ItemId) < st {
                self.set_item_state(it as ItemId, st);
            }
        }
    }

    /// The coordinator's re-analysis reset (the language server checks a module again): every
    /// item of module `m` returns to Resolved. Not a monotone transition; no reader runs meanwhile.
    pub(package) const fn reset_module_states(self: &mut Self, m: usize) {
        if !self.sched.built {
            return;
        }
        for it in self.idx().mod_items[m] as usize..self.idx().mod_items[m + 1] as usize {
            self.sched.state.set(it, IS_RESOLVED);
        }
    }

    /// Whether early body release (during/after `borrowck` and before `checks`) is safe package-wide:
    /// skip only if a non-`std` module holds generic `static_assert` functions (`Ast.assert_fns`),
    /// whose `graph_inst_asserts` evaluation may lower arbitrary cross-module callees from syntax.
    /// `std/` generic `static_assert`s (`std/simd*`) check only `sizeof`/`alignof`/`type_info`, so
    /// keeping those `std/` modules themselves suffices.
    pub(package) const fn can_release_bodies_early(self: &Self) bool {
        for i in 0..self.modules.len() {
            if self.modules[i].has_ast && !self.bc_lazy(i) && !self.in_std(i) && self.modules[i].ast.get_ref().assert_fns.len() != 0 {
                return false;
            }
        }
        return true;
    }

    /// Whether module `i`'s body arena has no reader left after its `borrowck` job completes:
    /// skips lazy modules, modules with `assert_fns`, and modules with bodyless contract shells
    /// (`Prover::lower_shells`).
    pub(package) fn module_can_release_early(self: &Self, i: usize) bool {
        if !self.modules[i].has_ast || self.bc_lazy(i) {
            return false;
        }
        let a = self.modules[i].ast.get_ref();
        if a.b.released || a.assert_fns.len() != 0 {
            return false;
        }
        for j in 0..a.contracts.len() {
            let o = a.contracts.at(j).owner;
            if (o & NODE_BODY) == 0 && a.at_const(o).kind == NodeKind::NODE_FUNCTION && a.ext(o).function.body == NODE_NONE {
                return false;
            }
        }
        return true;
    }

    /// Free releasable module body arenas and body facts before `checks` (`prove_cached`), skipping
    /// modules whose body syntax still has a reader before `cemit_package`'s full `release_bodies()`.
    pub(package) fn release_bodies_early(self: &mut Self) {
        if !self.can_release_bodies_early() {
            return;
        }
        for i in 0..self.modules.len() {
            if !self.modules[i].has_ast || self.bc_lazy(i) {
                continue;
            }
            if self.modules[i].ast.get_ref().b.released {
                if !self.modules[i].ast.get_ref().call_info_rel.on {
                    self.modules[i].ast.get_mut().release_body_facts();
                }
                continue;
            }
            if !self.module_can_release_early(i) {
                continue;
            }
            self.modules[i].ast.get_mut().release_bodies();
            if !self.modules[i].ast.get_ref().call_info_rel.on {
                self.modules[i].ast.get_mut().release_body_facts();
            }
        }
    }

    /// Free every module's body arena: the checked release point of releasable body syntax, once
    /// the last consumer of it (the instance graph's static_assert check) has run. Every retained record a later stage
    /// reads (kept Core IR, closure and asm facts) was copied out before. A lazy module (`bc_lazy`) keeps
    /// its arena: emission lowers the bodies of it no earlier stage lowered.
    pub(package) fn release_bodies(self: &mut Self) {
        for i in 0..self.modules.len() {
            if self.modules[i].has_ast && !self.bc_lazy(i) && !self.modules[i].ast.get_ref().b.released {
                self.modules[i].ast.get_mut().release_bodies();
                if !self.modules[i].ast.get_ref().call_info_rel.on {
                    self.modules[i].ast.get_mut().release_body_facts();
                }
            }
        }
    }

    /// Free every module's syntax and source text, and the index and item schedule built over them, once no
    /// stage of the build reads them (`driver::emit::syntax_done`): a later read of a node aborts on bounds,
    /// and so does a later `ensure_index`, which would build the index again from the syntax.
    pub(package) fn release_syntax(self: &mut Self) {
        for i in 0..self.modules.len() {
            if self.modules[i].has_ast {
                self.modules[i].ast.get_mut().release_all();
            }
            self.modules[i].source = String::new();
        }
        self.sched = ItemSched {};
        let _ = replace(self.index.get_mut(), PkgIndex {});
        self.syntax_released = true;
    }

    /// The enum declaring member `vd` (NODE_NONE when `vd` is no enum member) and `vd`'s position
    /// in it (-1 when none), from the package index.
    pub(package) const fn variant_enum(self: &Self, vd: DefId, pos: &mut i64) NodeId {
        if let Some(v) = self.idx().variants.get(&skey_mix(0, vd.module as u64 << 32 | vd.node as u64)) {
            *pos = (*v & 0xFFFFFFFFu64) as i64;
            return (*v >> 32) as NodeId;
        }
        *pos = -1;
        return NODE_NONE;
    }

    /// Find a module by its `::`-joined path; returns its ModuleId, or -1 if absent.
    pub(package) fn find(self: &Self, path: str) i32 {
        let mut m = switch self.mod_index.get(&fnv(path)) {
            Some(h) => *h,
            None => SYM_NONE,
        };
        while m != SYM_NONE {
            if self.modules[m as usize].path.as_str() == path {
                return m as i32;
            }
            m = self.mod_chain[m as usize];
        }
        // `std::<name>` names the prelude module of top-level std file `<name>.spc`.
        if path.starts_with("std::") && path.slice(5, path.len()).find("::") < 0 {
            return self.find(format("__std::{}", path.slice(5, path.len())).as_str());
        }
        return -1;
    }

    /// The module that module path `path` names in module `from`: `find(path)`, except that a module of a
    /// vendored package names its package's own modules by their paths at home, as the loader resolved
    /// its imports (`vendor_import`): `vendor::<name>::<path>`, then `vendor::<name>::src::<path>`.
    pub(package) fn find_in(self: &Self, from: ModuleId, path: str) i32 {
        if from as usize >= self.modules.len() || self.modules[from as usize].pkg < PKG_VENDOR || path == "std" || path.starts_with(
            "std::",
        ) {
            return self.find(path);
        }
        let name = self.vendors[(self.modules[from as usize].pkg - PKG_VENDOR) as usize].as_str();
        for pre in ["", "src::"] {
            let mut vp = String::with_capacity(path.len() + name.len() + 16);
            vp.push_str("vendor::");
            vp.push_str(name);
            vp.push_str("::");
            vp.push_str(pre);
            vp.push_str(path);
            let m = self.find(&vp);
            if m >= 0 {
                return m;
            }
        }
        return self.find(path);
    }

    /// Append in-memory source `src` as module "main" (file "<harness>"), last, to a package from
    /// `prelude_package_arch`, as `package_from_source_arch` appends it. A source that does not parse
    /// clears `ok`.
    pub(package) fn add_source_module(self: &mut Self, src: str, target: i32) {
        let mut source = String::from_str(src);
        let mut parsed = parse_source(&mut source, "<harness>", false, Vector::<tok::Token>::new());
        let ok = parsed.ok;
        let sid = dutil::str_id(&source);
        let id = self.add_module(
            String::from_str("main"),
            String::from_str("<harness>"),
            source,
            sid,
            0,
            replace(&mut parsed.ast, Ast::new(0)),
            ok,
        ) as usize;
        self.root = id as i32;
        if ok {
            self.modules[id].ast.get_mut().module = id as ModuleId;
        } else {
            self.ok = false;
        }
        self.platform_filter_module(id, target);
    }

    // Add a module slot (taking ownership of `path`/`file`/`source`/`ast`; `src_id` and `mtime` as
    // `Module` records them) and return its id.
    fn add_module(
        self: &mut Self,
        path: String,
        file: String,
        source: String,
        src_id: u64,
        mtime: i64,
        ast: Ast,
        has_ast: bool,
    ) i32 {
        let id = self.modules.len() as i32;
        let h = fnv(&path);
        self.mod_chain.push(
            switch self.mod_index.get(&h) {
                Some(v) => *v,
                None => SYM_NONE,
            },
        );
        self.mod_index.insert(h, id as u32);
        let gen = has_ast && ast.has_gen_syntax;
        let (pkg, scope) = self.module_place(&path, &file);
        self.modules.push(
            Module {
                path: path,
                file: file,
                source: source,
                orig_src_len: 0xFFFFFFFF,
                src_id: src_id,
                mtime: mtime,
                ast: UnsafeCell::<Ast>::new(ast),
                has_ast: has_ast,
                prelude: false,
                pkg: pkg,
                scope: scope,
                implicit_index: file.as_str().ends_with("/"),
            },
        );
        if gen {
            self.has_gen_syntax = true;
        }
        // A module loaded after `bind_types` (an import resolved on demand) joins the package
        // identity at once: every module of a bound package interns into the one table.
        if has_ast && self.tt.deref().get_ref().len() != 0 {
            self.modules[id as usize].ast.get_mut().gt.p = self.tt.deref_mut().get_mut();
        }
        return id;
    }

    // The package and the `pub(module)` scope of module `path`, read from `file` (`Module.pkg`, `Module.scope`).
    // The prelude's `__std::` paths are std's.
    fn module_place(self: &mut Self, path: str, file: str) (u16, String) {
        let p = if path.starts_with("__std::") {
            path.slice(2, path.len())
        } else {
            path
        };
        let mut pkg = PKG_PROJECT;
        if p.starts_with("std::") {
            pkg = PKG_STD;
        } else if p.starts_with("vendor::") {
            let rest = p.slice(8, p.len());
            let f = rest.find("::");
            let name = rest.slice(
                0,
                if f < 0 {
                    rest.len()
                } else {
                    f as usize
                },
            );
            let mut k: usize = 0;
            while k < self.vendors.len() && self.vendors[k].as_str() != name {
                k += 1;
            }
            if k == self.vendors.len() {
                self.vendors.push(String::from_str(name));
                let (vb, _) = vendor_root(path, file);
                self.vendor_std.push(vendor_std_internals(&vb));
            }
            pkg = PKG_VENDOR + k as u16;
        } else if !self.std_root.is_empty() && file.starts_with(&self.std_root) && file.slice(
            self.std_root.len(),
            file.len(),
        ).starts_with("/ffi/") {
            pkg = PKG_FFI;
        }
        // `p` minus its last segment; a directory index (`a/b/b.spc` for `a::b`, or an implicit one) is its
        // directory's module, so its scope is `p` itself.
        let mut tail = String::with_capacity(p.len() + 16);
        let mut cut: usize = 0;
        let mut last: usize = 0;
        let mut i: usize = 0;
        while i < p.len() {
            if p.byte_at(i) == b':' {
                cut = i;
                last = i + 2;
                tail.push_byte(b'/');
                i += 2;
            } else {
                tail.push_byte(p.byte_at(i));
                i += 1;
            }
        }
        tail.push_byte(b'/');
        tail.push_str(p.slice(last, p.len()));
        tail.push_str(".spc");
        if file.ends_with("/") || file.ends_with(&tail) && file.len() > tail.len() && file.byte_at(
            file.len() - tail.len() - 1,
        ) == b'/' {
            return (pkg, String::from_str(p));
        }
        return (pkg, String::from_str(p.slice(0, cut)));
    }

    /// Whether module `from` (`FROM_ANY`: the compiler itself) sees an item of module `owner` declared with
    /// visibility `vis` (`VIS_*`, `VIS_MODULE` or wider). A module outside the package (the standalone test
    /// Ast) is a project file at the root.
    pub(package) const fn vis_ok(self: &Self, from: u32, owner: ModuleId, vis: u8) bool {
        if vis == VIS_PUB || vis == VIS_PUB_READ || from == owner as u32 || from == FROM_ANY {
            return true;
        }
        let o = self.modules.at(owner as usize);
        let fm = from as usize < self.modules.len();
        let fpkg = if fm {
            self.modules[from as usize].pkg
        } else {
            PKG_PROJECT
        };
        if vis == VIS_PACKAGE {
            return fpkg == o.pkg || o.pkg == PKG_STD && (fpkg == PKG_PROJECT && self.std_internals || fpkg >= PKG_VENDOR && self.vendor_std[(fpkg - PKG_VENDOR) as usize]);
        }
        if vis < VIS_MODULE || fpkg != o.pkg {
            return false;
        }
        let d = o.scope.as_str();
        if d.is_empty() {
            return true;
        }
        let fp = if fm {
            self.modules[from as usize].path.as_str()
        } else {
            ""
        };
        let f = if fp.starts_with("__std::") {
            fp.slice(2, fp.len())
        } else {
            fp
        };
        return f.starts_with(d) && (f.len() == d.len() || f.slice(d.len(), f.len()).starts_with("::"));
    }

    /// Whether every module that sees an item of module `im` with visibility `iv` also sees an item of
    /// module `tm` with visibility `tv` (`VIS_*`; an item without a modifier is its file's).
    pub(package) const fn vis_covers(self: &Self, im: ModuleId, iv: u8, tm: ModuleId, tv: u8) bool {
        if tv == VIS_PUB || im == tm && (tv >= iv || iv < VIS_MODULE) {
            return true;
        }
        let a = self.modules.at(im as usize);
        let b = self.modules.at(tm as usize);
        if iv == VIS_PUB || tv < VIS_MODULE || a.pkg != b.pkg {
            return false;
        }
        if tv == VIS_PACKAGE {
            return true;
        }
        let d = b.scope.as_str();
        if iv == VIS_PACKAGE || d.is_empty() {
            return d.is_empty();
        }
        let x = if iv == VIS_MODULE {
            a.scope.as_str()
        } else if a.path.as_str().starts_with("__std::") {
            a.path.as_str().slice(2, a.path.len())
        } else {
            a.path.as_str()
        };
        return x.starts_with(d) && (x.len() == d.len() || x.slice(d.len(), x.len()).starts_with("::"));
    }

    // Overlay slot naming the same file as `path`: load paths are root-relative, overlay keys canonical
    // absolute, so `path` is realpath'd when possible (raw compare stays as the fallback for files not on
    // disk). -1 = none.
    fn overlay_index(self: &Self, path: str) i32 {
        if self.overlay_files.len() == 0 {
            return -1;
        }
        let real = real_path_of(path);
        let key = if real.len() != 0 {
            real.as_str()
        } else {
            path
        };
        for i in 0..self.overlay_files.len() {
            let f = self.overlay_files.at(i).as_str();
            if f == key || f == path {
                return i as i32;
            }
        }
        return -1;
    }

    // When a project file (under the root, then the alt root) names import path `parts` of `a` while the
    // prelude stage loaded module `m` for that path from another file (the import would get the std
    // module), append the error to `log`.
    fn std_shadowed(self: &Self, dc: &mut DirCache, a: &Ast, src: str, parts: NodeList, m: usize, log: &mut String) {
        let mut f = module_file_path(&self.root_dir, a, src, parts);
        if !dc.exists(&f) {
            f = module_index_path(&self.root_dir, a, src, parts);
            if !dc.exists(&f) {
                if self.alt_root.is_empty() {
                    return;
                }
                f = module_file_path(&self.alt_root, a, src, parts);
                if !dc.exists(&f) {
                    return;
                }
            }
        }
        let sf = self.modules.at(m).file.clone();
        if dutil::same_file(&f, &sf) {
            return;
        }
        let path = self.modules.at(m).path.as_str();
        log.format_into(
            "error: '{}' names module '{}', which the std prelude loads from '{}': rename the project file\n",
            f.as_str(),
            path,
            sf.as_str(),
        );
    }

    // Module `id`'s imports as a frame for the serial loader's stack. Collected before any import loads:
    // loading pushes to self.modules, which may realloc and move this module's by-value Ast.
    fn import_frame(self: &mut Self, id: i32, target: i32) LoadFrame {
        let mut dc = replace(&mut self.dir_cache, DirCache {});
        let mut f = LoadFrame {
            owner: id,
            paths: Vector::<String>::new(),
            files: Vector::<String>::new(),
            offs: Vector::<u32>::new(),
            next: 0,
        };
        let ap = self.modules.at(id as usize).ast.get_ref() as *const Ast;
        let src = self.modules.at(id as usize).source.as_str();
        let mp = self.modules.at(id as usize).path.as_str();
        let mf = self.modules.at(id as usize).file.as_str();
        let mut log = String::new();
        self.collect_imports(
            mp,
            mf,
            unsafe &*ap,
            src,
            &mut dc,
            &PUnits {},
            target,
            &mut f.paths,
            &mut f.files,
            &mut f.offs,
            &mut log,
        );
        self.dir_cache = dc;
        self.print_log(id, &log);
        return f;
    }

    // Report the import errors `log` of module `id` as it gets its id, one `error: ` line each; any clears
    // `ok`.
    fn print_log(self: &mut Self, id: i32, log: &String) {
        if log.len() != 0 {
            load_error(log);
            for line in log.as_str().lines() {
                let msg = if line.starts_with("error: ") {
                    line.slice(7, line.len())
                } else {
                    line
                };
                self.load_errors.push(LoadError { module: id, off: IMPORT_OFF_NONE, msg: String::from_str(msg) });
            }
            self.ok = false;
        }
    }

    // Every module `a` imports that is not loaded yet, as (module path, file path) pairs, plus the
    // dependencies a sugar keyword pulls in (`launch` -> the runtime, `select` -> the selector, `@blocking`
    // -> the pool). Skipping a loaded import saves resolve_import_file its filesystem probes: a hot std/ffi
    // module imported by many others would otherwise be probed once per importer; an import a unit of
    // `queued` resolved already takes that unit's file. A path can still repeat; load_module returns the
    // existing id for a loaded path. The errors of the imports go to `log`.
    //
    // `a`/`src` come in as raw views because the caller holds them inside `self.modules` and cannot lend them
    // across a `&mut self` call. `dc` is the package's dir cache, which the caller takes out of `self` for
    // the call.
    fn collect_imports(
        self: &Self,
        from_path: str,
        from_file: str,
        a: &Ast,
        src: str,
        dc: &mut DirCache,
        queued: &PUnits,
        target: i32,
        child_paths: &mut Vector<String>,
        child_files: &mut Vector<String>,
        child_offs: &mut Vector<u32>,
        log: &mut String,
    ) {
        let root_dir = self.root_dir.as_str();
        let alt_root = self.alt_root.as_str();
        let std_root = self.std_root.as_str();
        let (vbase, vprefix) = vendor_root(from_path, from_file);
        let items = a.at_const(a.root).as_data.program.items;
        let ids = a.list(items);
        for i in 0..items.len {
            let n = a.at_const(ids[i as usize]);
            if n.kind == NodeKind::NODE_IMPORT {
                // `@platform`-gated OUT for this target: the module is not loaded at all, so its file
                // need not exist here and nothing in it has to compile for a platform it disclaims.
                // An owner carries each attribute kind at most once, so one indexed lookup per gate.
                let id = ids[i as usize];
                let pl_out = switch a.attr_ref(id, AttrKind::ATTR_PLATFORM) {
                    Some(at) => (at.arg >> target as u32 & 1u32) == 0,
                    None => false,
                };
                let ar_out = self.arch >= 0 && (switch a.attr_ref(id, AttrKind::ATTR_ARCH) {
                    Some(at) => (at.arg >> self.arch as u32 & 1u32) == 0,
                    None => false,
                });
                let wh_out = switch a.attr_ref(id, AttrKind::ATTR_WHEN) {
                    Some(at) => (at.arg >> self.when_index() & 1u32) == 0,
                    None => false,
                };
                if pl_out || ar_out || wh_out {
                    continue;
                }
                let parts = n.as_data.import_decl.path;
                let mut cp = join_parts(a, src, parts, "::");
                let mut vfile = String::new();
                if !vbase.is_empty() {
                    let mut vp = String::new();
                    if vendor_import(dc, &vbase, &vprefix, a, src, parts, &mut vp, &mut vfile) {
                        cp = vp;
                    }
                }
                // A top-level std file is a prelude module: its import names the module the prelude
                // loads it as, also while the prelude loads (a prelude file importing another), so the
                // file loads once.
                let mut pfile = String::new();
                if vfile.is_empty() && parts.len == 2 && cp.starts_with("std::") && !std_root.is_empty() {
                    let f = module_file_path(std_root, a, src, parts);
                    if dc.exists(&f) {
                        cp = format("__std::{}", cp.as_str().slice(5, cp.len()));
                        pfile = f;
                    }
                }
                let found = self.find(&cp);
                if found >= 0 {
                    if found as u32 < self.root_module && vfile.is_empty() {
                        self.std_shadowed(dc, a, src, parts, found as usize, log);
                    }
                    continue;
                }
                let u = queued.find(&cp);
                if !vfile.is_empty() {
                    child_files.push(vfile);
                } else if !pfile.is_empty() {
                    child_files.push(pfile);
                } else if u < queued.units.len() && queued.units.at(u).resolved {
                    child_files.push(queued.units.at(u).file.clone());
                } else {
                    child_files.push(resolve_import_file(dc, root_dir, alt_root, std_root, a, src, parts));
                }
                child_paths.push(cp);
                child_offs.push(n.span.start);
            }
        }
        // Sugar-keyword dependency: the `launch` statement lowers to std::parallel::runtime::submit, so
        // pull that module in (transitively) ONLY when the keyword is used: a program that
        // never launches never loads the runtime. load_module returns the existing id for a loaded path, so a
        // duplicate push is harmless.
        if std_root.len() != 0 {
            if (a.sugar_marks & SUGAR_LAUNCH) != 0 {
                let mut rf = String::from_str(std_root);
                rf.push_str("/std/parallel/runtime.spc");
                child_paths.push(String::from_str("std::parallel::runtime"));
                child_files.push(rf);
                child_offs.push(IMPORT_OFF_NONE);
            }
            // Same for `select`, which lowers to std::parallel::selector's `sugar_*` shims.
            if (a.sugar_marks & SUGAR_SELECT) != 0 {
                let mut sf = String::from_str(std_root);
                sf.push_str("/std/parallel/selector.spc");
                child_paths.push(String::from_str("std::parallel::selector"));
                child_files.push(sf);
                child_offs.push(IMPORT_OFF_NONE);
            }
            // Same for `parallel for`, which lowers to std::parallel::data's `range`
            // (and std::parallel::disjoint's shims for provably disjoint buffer writes).
            if (a.sugar_marks & SUGAR_PARFOR) != 0 {
                let mut df = String::from_str(std_root);
                df.push_str("/std/parallel/data.spc");
                child_paths.push(String::from_str("std::parallel::data"));
                child_files.push(df);
                child_offs.push(IMPORT_OFF_NONE);
                let mut djf = String::from_str(std_root);
                djf.push_str("/std/parallel/disjoint.spc");
                child_paths.push(String::from_str("std::parallel::disjoint"));
                child_files.push(djf);
                child_offs.push(IMPORT_OFF_NONE);
            }
            // Same bargain for `@blocking`: a call to one of those functions is emitted as a wrapper
            // that hands the work to the blocking pool, so that module has to be linked in, but only
            // for a program that declares one.
            let mut has_blocking = false;
            for ai in 0..a.attrs.len() {
                if a.attrs[ai].kind == AttrKind::ATTR_BLOCKING as u8 {
                    has_blocking = true;
                    break;
                }
            }
            if has_blocking {
                let mut bf = String::from_str(std_root);
                bf.push_str("/std/parallel/blocking.spc");
                child_paths.push(String::from_str("std::parallel::blocking"));
                child_files.push(bf);
                child_offs.push(IMPORT_OFF_NONE);
            }
        }
    }

    /// Load `file_path` as module `mod_path` with its whole import closure (parallel when load jobs
    /// are set). Returns the module's id, or -1 when the root is unreadable.
    pub(package) fn load_module(self: &mut Self, mod_path: str, file_path: str, bootstrap_tags: bool, target: i32) i32 {
        if unsafe G_LOAD_JOBS != 1 && !files_set() {
            return self.load_module_par(mod_path, file_path, bootstrap_tags, target);
        }
        return self.load_module_serial(mod_path, file_path, -1, IMPORT_OFF_NONE, bootstrap_tags, target);
    }

    // Speculative wave-parallel subtree load: parse tasks fan out per wave; the coordinator
    // resolves each finished unit's imports (dir-cache memo stays serial) and enqueues unseen
    // files; a serial DFS replay then assigns module ids exactly as the recursive loader would.
    // A unit that failed to read or parse falls back to the serial loader at replay, so its
    // diagnostics print with the serial wording, position and order.
    fn load_module_par(self: &mut Self, mod_path: str, file_path: str, bootstrap_tags: bool, target: i32) i32 {
        let existing = self.find(mod_path);
        if existing >= 0 {
            return existing;
        }
        let mut us = PUnits {};
        us.push(mod_path, file_path, false);
        self.par_discover(&mut us, bootstrap_tags, target);
        return self.par_replay(&mut us, 0, bootstrap_tags, target);
    }

    /// Load every file of `files` into `self` in deterministic order, reusing already-loaded modules
    /// (including prelude modules) by physical file identity. When parallel load jobs are set, all
    /// unseen batch files and their transitive imports parse in one parallel wave before serial DFS
    /// replay assigns the exact same module ids as calling `load_module` per file.
    pub(package) fn load_modules_batch(self: &mut Self, files: &Vector<String>, root: str, alt: str, target: i32) Vector<
        i32
    > {
        let mut by_base = Map::<String, Vector<usize>>::new();
        for m in 0..self.modules.len() {
            if self.modules[m].has_ast {
                let k = String::from_str(basename_of(&self.modules[m].file));
                if let Some(v) = by_base.get_mut(&k) {
                    v.push(m);
                } else {
                    let mut v = Vector::<usize>::new();
                    v.push(m);
                    by_base.insert(k, v);
                }
            }
        }
        let std_real = real_path_of(&self.std_root);
        let n = files.len();
        let mut mids = Vector::<i32>::with_capacity(n);
        let par = unsafe G_LOAD_JOBS != 1 && !files_set() && n > 1;
        if par {
            let mut us = PUnits {};
            let mut unit_idx = Vector::<usize>::with_capacity(n);
            for k in 0..n {
                let fc = files.at(k).as_str();
                let bk = String::from_str(basename_of(fc));
                let mut found: i32 = -1;
                if let Some(v) = by_base.get(&bk) {
                    for j in 0..v.len() {
                        let m = v[j];
                        if self.modules[m].has_ast && dutil::same_file(fc, &self.modules[m].file) {
                            found = m as i32;
                            break;
                        }
                    }
                }
                if found >= 0 {
                    unit_idx.push(usize::MAX);
                } else {
                    let (mp, mf) = batch_module(fc, root, alt, &self.std_root, &std_real);
                    let ex = us.find(&mp);
                    if ex < us.units.len() {
                        unit_idx.push(ex);
                    } else {
                        unit_idx.push(us.units.len());
                        us.push(&mp, &mf, false);
                    }
                }
            }
            if us.units.len() != 0 {
                self.par_discover(&mut us, false, target);
            }
            for k in 0..n {
                let fc = files.at(k).as_str();
                let bk = String::from_str(basename_of(fc));
                let mut mid: i32 = -1;
                if let Some(v) = by_base.get(&bk) {
                    for j in 0..v.len() {
                        let m = v[j];
                        if self.modules[m].has_ast && dutil::same_file(fc, &self.modules[m].file) {
                            mid = m as i32;
                            break;
                        }
                    }
                }
                if mid < 0 {
                    let ui = unit_idx[k];
                    if ui != usize::MAX {
                        let prev = self.modules.len();
                        mid = self.par_replay(&mut us, ui, false, target);
                        for m in prev..self.modules.len() {
                            if self.modules[m].has_ast {
                                let mk = String::from_str(basename_of(&self.modules[m].file));
                                if let Some(v) = by_base.get_mut(&mk) {
                                    v.push(m);
                                } else {
                                    let mut v = Vector::<usize>::new();
                                    v.push(m);
                                    by_base.insert(mk, v);
                                }
                            }
                        }
                    }
                }
                mids.push(mid);
            }
            return mids;
        }
        for k in 0..n {
            let fc = files.at(k).as_str();
            let bk = String::from_str(basename_of(fc));
            let mut mid: i32 = -1;
            if let Some(v) = by_base.get(&bk) {
                for j in 0..v.len() {
                    let m = v[j];
                    if self.modules[m].has_ast && dutil::same_file(fc, &self.modules[m].file) {
                        mid = m as i32;
                        break;
                    }
                }
            }
            if mid < 0 {
                let prev = self.modules.len();
                let (mp, mf) = batch_module(fc, root, alt, &self.std_root, &std_real);
                mid = self.load_module(&mp, &mf, false, target);
                for m in prev..self.modules.len() {
                    if self.modules[m].has_ast {
                        let mk = String::from_str(basename_of(&self.modules[m].file));
                        if let Some(v) = by_base.get_mut(&mk) {
                            v.push(m);
                        } else {
                            let mut v = Vector::<usize>::new();
                            v.push(m);
                            by_base.insert(mk, v);
                        }
                    }
                }
            }
            mids.push(mid);
        }
        return mids;
    }

    // Parse the units of `us` and, transitively, the imports they name that are neither loaded nor
    // queued, as units of their own: a unit's imports start parsing as soon as it is parsed. The dir
    // cache is sorted at the end, so its order does not depend on the order the tasks finish in. The
    // replay's serial loads use the dir cache again: it is out of `self` until then.
    fn par_discover(self: &mut Self, us: &mut PUnits, bootstrap_tags: bool, target: i32) {
        let mut dc = replace(&mut self.dir_cache, DirCache {});
        let done = PDone { m: psy::Mutex::<Vector<u32>>::new(Vector::<u32>::new()), cv: psy::Condvar::new() };
        let wg = psy::WaitGroup::new();
        let mut started: usize = 0; // the units before it are parsing or parsed
        let mut busy: usize = 0; // the tasks not reported yet
        let max_busy = (unsafe G_LOAD_JOBS).max(1) as usize * 2;
        let mut tok_pool = Vector::<Box<Vector<tok::Token>>>::with_capacity(max_busy);
        let mut free_slots = Vector::<usize>::with_capacity(max_busy);
        for s in 0..max_busy {
            tok_pool.push(Box::<Vector<tok::Token>>::new(Vector::<tok::Token>::new()));
            free_slots.push(s);
        }
        let mut unit_slot = Vector::<usize>::new();
        let mut ready = Vector::<u32>::new(); // the units parsed and not yet resolved
        // Each pass starts the units queued since the last one, or takes at least one finished unit:
        // every unit starts and finishes once.
        loop {
            if busy == 0 && us.units.len() - started == 1 {
                // A lone unit (the root of a load, mostly) parses inline: a task could overlap with
                // nothing and would start the worker pool for it.
                let mut t = us.task(started, bootstrap_tags, &done, tok_pool.index_mut(0).deref_mut());
                if self.overlay_files.len() != 0 {
                    let ovi = self.overlay_index(&us.units.at(started).file);
                    if ovi >= 0 {
                        let ot = self.overlay_texts.at(ovi as usize);
                        t.ov_ptr = ot.as_str().ptr();
                        t.ov_len = ot.len();
                        t.has_ov = true;
                    }
                }
                par_parse_one(t);
                unit_slot.push(usize::MAX);
                ready.push(started as u32);
                started += 1;
            }
            while started < us.units.len() && busy < max_busy {
                let sid = free_slots.pop().unwrap();
                let mut t = us.task(started, bootstrap_tags, &done, tok_pool.index_mut(sid).deref_mut());
                if self.overlay_files.len() != 0 {
                    let ovi = self.overlay_index(&us.units.at(started).file);
                    if ovi >= 0 {
                        let ot = self.overlay_texts.at(ovi as usize);
                        t.ov_ptr = ot.as_str().ptr();
                        t.ov_len = ot.len();
                        t.has_ov = true;
                    }
                }
                unit_slot.push(sid);
                wg.add(1);
                let wgc = wg.clone();
                launch || {
                    par_parse_task(t);
                    wgc.done();
                };
                busy += 1;
                started += 1;
            }
            if ready.len() == 0 {
                if busy == 0 {
                    break;
                }
                let mut g = done.m.lock();
                while g.get().len() == 0 {
                    done.cv.wait_masked(&g);
                }
                ready = replace(g.get_mut(), ready);
                busy -= ready.len();
            }
            for r in 0..ready.len() {
                let k = ready[r] as usize;
                let sid = unit_slot[k];
                if sid != usize::MAX {
                    free_slots.push(sid);
                    unit_slot.set(k, usize::MAX);
                }
                if !us.units.at(k).ok {
                    continue;
                }
                let ap = (&us.units.at(k).ast) as *const Ast;
                let sp2 = us.units.at(k).source.as_str();
                let up = us.units.at(k).path.as_str();
                let uf = us.units.at(k).file.as_str();
                let mut all_paths = Vector::<String>::new();
                let mut all_files = Vector::<String>::new();
                let mut all_offs = Vector::<u32>::new();
                let mut log = String::new();
                self.collect_imports(
                    up,
                    uf,
                    unsafe &*ap,
                    sp2,
                    &mut dc,
                    us,
                    target,
                    &mut all_paths,
                    &mut all_files,
                    &mut all_offs,
                    &mut log,
                );
                us.units.index_mut(k).log = log;
                for c in 0..all_paths.len() {
                    let cp = all_paths[c].as_str();
                    if self.find(cp) >= 0 {
                        continue;
                    }
                    let seen = us.find(cp) < us.units.len();
                    us.units.index_mut(k).child_paths.push(String::from_str(cp));
                    us.units.index_mut(k).child_files.push(String::from_str(&all_files[c]));
                    us.units.index_mut(k).child_offs.push(all_offs[c]);
                    if !seen {
                        us.push(cp, &all_files[c], true);
                    }
                }
            }
            ready.clear();
        }
        // A task touches `done` until its report: it may not outlive this frame.
        wg.wait_masked();
        dc.sort();
        self.dir_cache = dc;
    }

    // DFS in recorded import order over the parsed units from unit `r`: the id-assignment replay. Consumes
    // each unit's source/ast on first visit (later visits of the same path are find() hits).
    fn par_replay(self: &mut Self, us: &mut PUnits, r: usize, bootstrap_tags: bool, target: i32) i32 {
        let mut expand = false;
        let root = self.par_visit(us, r, -1, IMPORT_OFF_NONE, bootstrap_tags, target, &mut expand);
        // (unit << 32 | next import) pairs: an explicit stack, bounded by the unit count, so a long import
        // chain cannot exhaust the call stack.
        // `ids`: the module id of each stack entry's unit, the importer a child's read failure names.
        let mut stack = Vector::<u64>::new();
        let mut ids = Vector::<i32>::new();
        if expand {
            stack.push(r as u64 << 32);
            ids.push(root);
        }
        while stack.len() != 0 {
            let top = stack.len() - 1;
            let ui = (stack[top] >> 32) as usize;
            let c = (stack[top] & 0xFFFFFFFFu64) as usize;
            if c == us.units.at(ui).child_paths.len() {
                let _ = stack.pop();
                let _ = ids.pop();
                continue;
            }
            stack.set(top, stack[top] + 1);
            let cp = us.units.at(ui).child_paths.at(c).as_str();
            // A visited unit gave its path away, so a loaded import is found here, not among the units.
            if self.find(cp) >= 0 {
                continue;
            }
            // The discovery gave every recorded import its own unit.
            let ci = us.find(cp);
            assert(ci < us.units.len());
            let off = us.units.at(ui).child_offs[c];
            let id = self.par_visit(us, ci, ids[top], off, bootstrap_tags, target, &mut expand);
            if expand {
                stack.push(ci as u64 << 32);
                ids.push(id);
            }
        }
        return root;
    }

    // Give unit `ui` its module id: a loaded path keeps its id, a unit that failed to read or parse goes
    // through the serial loader (which prints its diagnostics, at the import `from` writes at `off`, and
    // loads its imports), and a parsed unit is added and prints its import errors. `expand` reports the
    // last case: its imports are the replay's to visit.
    fn par_visit(
        self: &mut Self,
        us: &mut PUnits,
        ui: usize,
        from: i32,
        off: u32,
        bootstrap_tags: bool,
        target: i32,
        expand: &mut bool,
    ) i32 {
        *expand = false;
        let ex = self.find(&us.units.at(ui).path);
        if ex >= 0 {
            return ex;
        }
        if !us.units.at(ui).ok {
            let pth = String::from_str(&us.units.at(ui).path);
            let fl = String::from_str(&us.units.at(ui).file);
            return self.load_module_serial(&pth, &fl, from, off, bootstrap_tags, target);
        }
        let u = us.units.index_mut(ui).deref_mut();
        let id = self.add_module(
            replace(&mut u.path, String::new()),
            replace(&mut u.file, String::new()),
            replace(&mut u.source, String::new()),
            u.src_id,
            u.mtime,
            replace(&mut u.ast, Ast::new(0)),
            true,
        );
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        let log = replace(&mut us.units.index_mut(ui).log, String::new());
        self.print_log(id, &log);
        *expand = true;
        return id;
    }

    // Load `mod_path` and its import closure depth-first. A module gets its id before its imports, which
    // load in declaration order; a module already loaded (an import cycle) keeps its id: modules are
    // parsed whole before any resolution, so mutual imports need no special handling. The stack is
    // explicit, bounded by the module count, so a long import chain cannot exhaust the call stack. `from`
    // and `off` name the import that asks for `mod_path` (-1: none), for a read failure's location.
    fn load_module_serial(
        self: &mut Self,
        mod_path: str,
        file_path: str,
        from: i32,
        off: u32,
        bootstrap_tags: bool,
        target: i32,
    ) i32 {
        let existing = self.find(mod_path);
        if existing >= 0 {
            return existing;
        }
        let root = self.parse_module(mod_path, file_path, from, off, bootstrap_tags);
        if root < 0 || !self.modules[root as usize].has_ast {
            return root;
        }
        let mut stack = Vector::<LoadFrame>::new();
        stack.push(self.import_frame(root, target));
        while stack.len() != 0 {
            if poll_stop() {
                // An API request stopped the analysis: its package is dropped.
                return root;
            }
            let top = stack.len() - 1;
            let k = stack.at(top).next;
            if k == stack.at(top).paths.len() {
                let _ = stack.pop();
                continue;
            }
            stack.index_mut(top).next = k + 1;
            let cp = replace(stack.index_mut(top).paths.index_mut(k), String::new());
            let cf = replace(stack.index_mut(top).files.index_mut(k), String::new());
            let from = stack.at(top).owner;
            let off = stack.at(top).offs[k];
            if self.find(&cp) >= 0 {
                continue;
            }
            if unsafe G_LOAD_JOBS != 1 && self.overlay_files.len() == 0 && !files_set() {
                // A unit the parallel replay handed back (it failed to parse): its imports return to the
                // parallel loader, as load_module routes them.
                let _ = self.load_module_par(&cp, &cf, bootstrap_tags, target);
                continue;
            }
            let id = self.parse_module(&cp, &cf, from, off, bootstrap_tags);
            if id >= 0 && self.modules[id as usize].has_ast {
                stack.push(self.import_frame(id, target));
            }
        }
        return root;
    }

    // Read, parse and add one module (not its imports). -1 when the file cannot be read, reported at the
    // import module `from` writes at `off` (`file:line: `, or `file: ` for a keyword's dependency; none
    // when `from` is -1); a module that fails to parse is added without an Ast. Either failure clears `ok`.
    fn parse_module(self: &mut Self, mod_path: str, file_path: str, from: i32, off: u32, bootstrap_tags: bool) i32 {
        let mut source = String::new();
        let mut mt: i64 = 0;
        let mut sid: u64 = 0;
        let ovi = self.overlay_index(file_path);
        if ovi >= 0 {
            // Clone + pad exactly like read_file (the lexer relies on the read-ahead NUL sentinel).
            let t = self.overlay_texts.at(ovi as usize);
            let mut s = String::with_capacity(t.len() + lexer::SOURCE_PAD);
            s.push_str(t.as_str());
            s.pad_nul(lexer::SOURCE_PAD);
            sid = dutil::str_id(&s);
            source = s;
        } else {
            switch read_module(mod_path, file_path, &mut mt, &mut sid) {
                Some(s) => {
                    source = s;
                },
                None => {
                    let mut msg = String::new();
                    if from >= 0 {
                        let m = self.modules.at(from as usize);
                        msg.push_string(&m.file);
                        if off != IMPORT_OFF_NONE {
                            msg.format_into(":{}", errs::line_of(&m.source, off));
                        }
                        msg.push_str(": ");
                    }
                    msg.format_into("error: cannot open module '{}' ({})\n", mod_path, file_path);
                    load_error(&msg);
                    self.load_errors.push(
                        LoadError {
                            module: from,
                            off: off,
                            msg: format("cannot open module '{}' ({})", mod_path, file_path),
                        },
                    );
                    self.ok = false;
                    return -1;
                },
            }
        }

        let mut tsc = replace(&mut self.tok_scratch, Vector::<tok::Token>::new());
        tsc.clear();
        let mut parsed = parse_source(&mut source, file_path, bootstrap_tags, tsc);
        self.tok_scratch = replace(&mut parsed.tokens, Vector::<tok::Token>::new());
        let ok = parsed.ok;
        let id = self.add_module(
            String::from_str(mod_path),
            String::from_str(file_path),
            source,
            sid,
            mt,
            replace(&mut parsed.ast, Ast::new(0)),
            ok,
        );
        if !ok {
            self.ok = false;
            return id;
        }
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        return id;
    }

    /// Inject one synthetic decl per builtin into the core prelude module, so builtins are nominal types
    /// that `extend i32 { .. }` can target. The decls live in the node pool only. Run after loading, before
    /// resolve.
    ///
    /// Identified by FILE, not by module path: the prelude normally loads it as `__std::core`, but an
    /// explicit `import std::core` loads the same file first under the user's own path and `load_prelude`
    /// then only flags it. Matching the path alone left the builtins un-seeded there, so every
    /// `extend i8 as Ord` in that very file failed its `Eq` superinterface.
    pub(package) fn seed_core(self: &mut Self) {
        self.core_seeded = false;
        for i in 0..self.modules.len() {
            let is_core = self.modules[i].has_ast && self.modules[i].prelude && basename_of(&self.modules[i].file) == "core.spc";
            if is_core {
                for b in 0..BT_COUNT_N {
                    let id = self.modules[i].ast.get_mut().add_ext(
                        NodeKind::NODE_STRUCT,
                        tok::Span::empty(),
                        NodeExt { aggregate: AggregateData { name: NODE_NONE, vis: VIS_PUB } },
                    );
                    self.builtin_decls[b] = id;
                }
                self.core_module = i as ModuleId;
                self.core_seeded = true;
                return;
            }
        }
    }

    /// The synthetic decl node anchoring builtin `b` in the core module, or NODE_NONE if builtins weren't seeded.
    pub(package) const fn builtin_decl(self: &Self, b: BuiltinType) NodeId {
        if self.core_seeded && b as usize < BT_COUNT_N {
            return self.builtin_decls[b as usize];
        }
        return NODE_NONE;
    }

    /// If (module, node) names a builtin's synthetic core decl, its BuiltinType; else -1.
    pub(package) const fn builtin_of_decl(self: &Self, module: ModuleId, node: NodeId) i32 {
        if !self.core_seeded || module != self.core_module || node == NODE_NONE {
            return -1;
        }
        for b in 0..BT_COUNT_N {
            if self.builtin_decls[b] == node {
                return b as i32;
            }
        }
        return -1;
    }

    /// Whether concrete type `t` (pool `dm`) conforms to interface `iface` with arguments `wa[0..wn]`
    /// (pool `dm`), as the backend tells apart conformances whose interface arguments all fit (`i32 as
    /// Count<T>` with `T: Num` against `i32 as Count<W<T>>`): a conformance by target, then a generic
    /// one, whose arguments match and whose parameters' bounds hold (`ext_bounds_concrete`). The
    /// marker interfaces (`Copy`, `Send`, `Sync`, `Free`, `FnPtr`), a type parameter and a nesting past
    /// the bound answer true: the checker proved the program's bounds, this only chooses.
    pub(package) fn conf_holds(self: &Self, dm: ModuleId, t: TypeId, iface: DefId, wa: []TypeId, depth: u32) bool {
        if depth > 8 || t == TYPE_NONE || iface.node == NODE_NONE {
            return true;
        }
        let ia = self.module_ast_const(iface.module);
        let inn = ia.at_const(iface.node);
        if inn.kind != NodeKind::NODE_INTERFACE {
            return true;
        }
        for marker in ["Copy", "Send", "Sync", "Free", "FnPtr"] {
            if self.is_prelude_item(iface, marker) {
                return true;
            }
        }
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let y = *da.type_at(t);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if da.targs_of(t, &mut it) {} else if y.kind == TypeKind::TYPE_BUILTIN {
            it.module = self.core_module;
            it.decl = self.builtin_decl(y.builtin());
        }
        if it.decl == NODE_NONE {
            // A type parameter, `dyn`, a reference, a pointer, an array: conformances the checker
            // derives beyond the written ones.
            return true;
        }
        let want = da.intern_dyn(iface.module, iface.node, wa, TypeQualifier::TYPE_QUAL_NONE as u8);
        // The extends conforming to `iface` in package order: the index once the package metadata
        // is built (`ensure_sigs`), else a scan.
        let mut scan = Vector::<u64>::new();
        let mut lo: usize = 0;
        let mut hi: usize = 0;
        if self.idx().sigs_built {
            switch self.idx().conf_of.get(&skey_mix(0, iface.module as u64 << 32 | iface.node as u64)) {
                Some(v) => {
                    lo = (*v >> 32) as usize;
                    hi = (*v & 0xFFFFFFFFu64) as usize;
                },
                None => {},
            }
        } else {
            for m in 0..self.modules.len() {
                for k in self.idx().mod_exts[m] as usize..self.idx().mod_exts[m + 1] as usize {
                    let row = m as u64 << 32 | self.idx().exts[k] as u64;
                    let d = self.ext_iface(row);
                    if d.module == iface.module && d.node == iface.node {
                        scan.push(row);
                    }
                }
            }
            hi = scan.len();
        }
        let rows = if self.idx().sigs_built {
            &self.idx().confs
        } else {
            &scan
        };
        for pass in 0..2 {
            for x in lo..hi {
                let em = (rows[x] >> 32) as ModuleId;
                let ext = rows[x] as NodeId;
                let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
                let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
                let mut ln: u32 = 0;
                if self.ext_match_concrete(em, ext, pass, dm, t, &it, want, depth, &mut lp, &mut la, &mut ln) {
                    return true;
                }
            }
        }
        return false;
    }

    // Does extend `ext` (module `em`) match concrete type `t` (instance `it`), pass (`pass == 1`
    // for blanket, `0` for targeted), interface `want` (pool `dm`), and satisfy its bounds? On
    // success fills `lp[0..*ln]` -> `la[0..*ln]`.
    fn ext_match_concrete(
        self: &Self,
        em: ModuleId,
        ext: NodeId,
        pass: i32,
        dm: ModuleId,
        t: TypeId,
        it: &TyInstance,
        want: TypeId,
        depth: u32,
        lp: &mut [DefId; 8],
        la: &mut [TypeId; 8],
        ln: &mut u32,
    ) bool {
        let ea = self.module_ast_const(em);
        let ed = ea.ext_extend(ext);
        if ed.generics.len > 8 {
            return false;
        }
        let bp = ext_blanket(ea, ea.type_of(ed.target_type), ea, em, ext);
        if bp >= 0 != (pass == 1) {
            return false;
        }
        let tg = ea.resolution_def(ed.target_type);
        let dt = ea.type_of(ed.interface_type);
        if bp < 0 && (tg.module != it.module || tg.node != it.decl) || dt == TYPE_NONE {
            return false;
        }
        if bp >= 0 {
            *ln = ed.generics.len;
            for g in 0..*ln {
                lp[g as usize] = DefId { module: em, node: ea.list(ed.generics)[g as usize] };
                la[g as usize] = TYPE_NONE;
            }
            la[bp as usize] = t;
        } else if !self.ext_solve(em, ext, dm, it, lp, la, ln) {
            return false;
        }
        let mut open = false;
        for g in 0..*ln {
            open = open || la[g as usize] == TYPE_NONE;
        }
        if open && !self.lunify(em, dt, dm, want, ed.generics, la, 0) {
            return false;
        }
        let mut g = TYPE_NONE;
        if !self.ground_local(em, dt, dm, lp, la, *ln, &mut g, depth + 1) || g != want {
            return false;
        }
        return self.ext_bounds_concrete(em, ext, lp, la, *ln, dm, depth + 1);
    }

    /// Whether the bounds of extend `ext`'s parameters (module `em`) hold for their values `la[0..ln]`
    /// (pool `dm`; TYPE_NONE: unbound, not checked), as `conf_holds` decides a bound.
    pub(package) fn ext_bounds_concrete(
        self: &Self,
        em: ModuleId,
        ext: NodeId,
        lp: &[DefId; 8],
        la: &[TypeId; 8],
        ln: u32,
        dm: ModuleId,
        depth: u32,
    ) bool {
        let ea = self.module_ast_const(em);
        let gens = ea.ext(ext).extend_def.generics;
        let da = self.module_ast_const(dm);
        let mut g: u32 = 0;
        while g < gens.len && g < ln {
            let v = la[g as usize];
            let gp = ea.list(gens)[g as usize];
            g += 1;
            if v == TYPE_NONE || ea.ext_gparam(gp).is_const {
                continue;
            }
            let bs = ea.ext(gp).generic_param.bounds;
            for b in 0..bs.len {
                let bid = ea.list(bs)[b as usize];
                let bi = ea.resolution_def(bid);
                if bi.node == NODE_NONE {
                    continue;
                }
                // The bound's interface arguments under the extend's values (its recorded `dyn I<..>`).
                let mut wa = TyInstance {};
                let bt = ea.type_of(bid);
                if bt != TYPE_NONE && ea.type_at(bt).kind == TypeKind::TYPE_DYN {
                    let mut gb = TYPE_NONE;
                    if !self.ground_local(em, bt, dm, lp, la, ln, &mut gb, depth + 1) || da.type_at(gb).kind != TypeKind::TYPE_DYN {
                        continue;
                    }
                    wa = *da.instance(da.type_at(gb).rec());
                } else if ea.at_const(bid).kind != NodeKind::NODE_TYPE_PATH || ea.at_const(bid).as_data.type_path.args.len != 0 {
                    continue;
                }
                if !self.conf_holds(dm, v, bi, wa.args[0..wa.n as usize], depth + 1) {
                    return false;
                }
            }
        }
        return true;
    }

    /// The type associated type `ai` (an interface's `type Name;`, arguments concrete types of pool
    /// `dm`: the projected type, then the interface's arguments) names: the `type Name = ..` of the
    /// conformance of `ai.args[0]` whose interface arguments are these (as the checker recorded them
    /// on its interface path), grounded under the parameters its target solves, into `out` (pool
    /// `dm`). False when no conformance applies. Emission (`Mangler::ground`) and compile-time
    /// evaluation resolve `T::Output` through it; the instance graph mirrors it on final ids.
    pub(package) fn assoc_norm(self: &Self, dm: ModuleId, ai: &TyInstance, out: &mut TypeId, depth: u32) bool {
        if depth > 16 {
            return false;
        }
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let y = *da.type_at(ai.args[0]);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if da.targs_of(ai.args[0], &mut it) {} else if y.kind == TypeKind::TYPE_BUILTIN {
            it.module = self.core_module;
            it.decl = self.builtin_decl(y.builtin());
        }
        let ia = self.module_ast_const(ai.module);
        let iface = iface_of_member(ia, ai.decl);
        if it.decl == NODE_NONE || iface == NODE_NONE {
            return false;
        }
        let want = da.intern_dyn(ai.module, iface, ai.args[1..ai.n as usize], TypeQualifier::TYPE_QUAL_NONE as u8);
        let an = ia.at_const(ia.at_const(ai.decl).as_data.type_alias.name).as_data.name.text;
        let aname = self.source_of(ai.module as usize).slice(an.start as usize, an.end as usize);
        // The conformances by target first, then the generic ones (`T as I`), as every other
        // conformance lookup orders them: a generic one applies only where no own one does.
        for pass in 0..2 {
            for xm in 0..self.modules.len() {
                if !self.modules.at(xm).has_ast {
                    continue;
                }
                let em = xm as ModuleId;
                let ea = self.module_ast_const(em);
                let items = ea.at_const(ea.root).as_data.program.items;
                for i in 0..items.len {
                    let ext = ea.list(items)[i as usize];
                    if ea.at_const(ext).kind != NodeKind::NODE_EXTEND {
                        continue;
                    }
                    let ed = ea.ext_extend(ext);
                    if ed.interface_type == NODE_NONE {
                        continue;
                    }
                    let ir = ea.resolution_def(ed.interface_type);
                    if ir.module != ai.module || ir.node != iface {
                        continue;
                    }
                    let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
                    let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
                    let mut ln: u32 = 0;
                    if !self.ext_match_concrete(
                        em,
                        ext,
                        pass,
                        dm,
                        ai.args[0],
                        &it,
                        want,
                        depth,
                        &mut lp,
                        &mut la,
                        &mut ln,
                    ) {
                        continue;
                    }
                    for j in 0..ed.items.len {
                        let hid = ea.list(ed.items)[j as usize];
                        let hn = ea.at_const(hid);
                        if hn.kind != NodeKind::NODE_TYPE_ALIAS || hn.as_data.type_alias.ty == NODE_NONE {
                            continue;
                        }
                        let hs = ea.at_const(hn.as_data.type_alias.name).as_data.name.text;
                        if self.source_of(xm).slice(hs.start as usize, hs.end as usize) != aname {
                            continue;
                        }
                        let at = ea.type_of(hn.as_data.type_alias.ty);
                        return at != TYPE_NONE && self.ground_local(em, at, dm, &lp, &la, ln, out, depth + 1);
                    }
                    return false;
                }
            }
        }
        return false;
    }

    // The values extend `ext` (module `em`) gives its parameters for instance `it` of its target
    // (arguments concrete types of pool `dm`), as the bindings `lp[i]` -> `la[i]` (pool `dm`), `ln` of
    // them. False when the extend does not apply to the instance.
    pub(package) fn ext_solve(
        self: &Self,
        em: ModuleId,
        ext: NodeId,
        dm: ModuleId,
        it: &TyInstance,
        lp: &mut [DefId; 8],
        la: &mut [TypeId; 8],
        ln: &mut u32,
    ) bool {
        let ea = self.module_ast_const(em);
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let gens = ea.ext(ext).extend_def.generics;
        if gens.len > 8 {
            return false;
        }
        *ln = gens.len;
        for i in 0..gens.len {
            lp[i as usize] = DefId { module: em, node: ea.list(gens)[i as usize] };
            la[i as usize] = TYPE_NONE;
        }
        let pat = ea.type_of(ea.ext(ext).extend_def.target_type);
        let free = ext_free_params(ea, pat, ea, em, ext);
        if ext_is_identity(ea, pat, ea, em, ext) {
            for i in 0..gens.len {
                if (free >> i as u64 & 1u64) != 0 {
                    continue;
                }
                if i >= it.n as u32 {
                    return false;
                }
                la[i as usize] = it.args[i as usize];
            }
            return true;
        }
        let mut pi = TyInstance {};
        let _ = ea.targs_of(pat, &mut pi);
        let np = ext_arity(ea, ext, pi.n);
        if np > it.n {
            return false;
        }
        for j in 0..np {
            let pj = pi.args[j as usize];
            let aj = it.args[j as usize];
            let x = xarg_of(ea, pj, ea, em, gens);
            if x.kind == XA_FIXED {
                if da.reintern(ea, pj) != aj {
                    return false;
                }
                continue;
            }
            let mut v = TYPE_NONE;
            if x.kind == XA_PARAM {
                v = aj;
            } else if x.kind == XA_FORM {
                let ay = *da.type_at(aj);
                let bt = self.const_param_bt(em, ea.list(gens)[x.par as usize]);
                let mut q = i128::zero();
                if ay.kind != TypeKind::TYPE_CONST || !xarg_solve(
                    &x,
                    ay.cval(),
                    bt,
                    lay::target_for(self.arch).ptr == 4,
                    &mut q,
                ) {
                    return false;
                }
                v = da.const_value(cval_bits(q), bt);
            } else {
                return false;
            }
            let prev = la[x.par as usize];
            if prev != TYPE_NONE && prev != v {
                return false;
            }
            la[x.par as usize] = v;
        }
        for i in 0..gens.len {
            if la[i as usize] == TYPE_NONE && (free >> i as u64 & 1u64) == 0 {
                return false;
            }
        }
        return true;
    }

    // Bind each parameter `gens` (module `em`) left TYPE_NONE in `la` that pattern type `pt` (module
    // `em`) names so that it equals type `at` (pool `dm`): a parameter takes the type (or must equal
    // its value), an instance, `dyn`, vector, mask, array, slice, reference or pointer matches part by
    // part, and a type naming no parameter must be the same. False when they cannot match.
    fn lunify(
        self: &Self,
        em: ModuleId,
        pt: TypeId,
        dm: ModuleId,
        at: TypeId,
        gens: NodeList,
        la: &mut [TypeId; 8],
        depth: u32,
    ) bool {
        if depth > 8 || pt == TYPE_NONE || at == TYPE_NONE {
            return false;
        }
        let ea = self.module_ast_const(em);
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let py = *ea.type_at(pt);
        if py.kind == TypeKind::TYPE_GENERIC && py.module == em {
            for i in 0..gens.len {
                if ea.list(gens)[i as usize] == py.as_data.decl {
                    if la[i as usize] == TYPE_NONE {
                        la[i as usize] = at;
                    }
                    return la[i as usize] == at;
                }
            }
        }
        if ea.type_concrete(pt) {
            return da.reintern(ea, pt) == at;
        }
        let ay = *da.type_at(at);
        if py.kind != ay.kind {
            return false;
        }
        if py.kind == TypeKind::TYPE_INSTANCE || py.kind == TypeKind::TYPE_DYN {
            let pi = *ea.instance(py.as_data.inst);
            let ai = *da.instance(ay.as_data.inst);
            if pi.module != ai.module || pi.decl != ai.decl || pi.n != ai.n {
                return false;
            }
            for k in 0..pi.n {
                if !self.lunify(em, pi.args[k as usize], dm, ai.args[k as usize], gens, la, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if py.arr_like() {
            if py.kind != TypeKind::TYPE_MASK && !self.lunify(
                em,
                py.as_data.arr.elem,
                dm,
                ay.as_data.arr.elem,
                gens,
                la,
                depth + 1,
            ) {
                return false;
            }
            if py.is_vec() || py.arr_sym() && ay.arr_sym() {
                return self.lunify(em, py.as_data.arr.len, dm, ay.as_data.arr.len, gens, la, depth + 1);
            }
            if py.arr_sym() && !ay.arr_sym() {
                // A concrete array holds its length as a count: a length parameter takes it as a
                // constant of the parameter's type.
                let ly = *ea.type_at(py.as_data.arr.len);
                if ly.kind == TypeKind::TYPE_GENERIC && ly.module == em {
                    let ct = da.const_value(ay.as_data.arr.len, self.const_param_bt(em, ly.as_data.decl));
                    return self.lunify(em, py.as_data.arr.len, dm, ct, gens, la, depth + 1);
                }
                return true;
            }
            return py.arr_sym() || py.as_data.arr.len == ay.as_data.arr.len;
        }
        if py.kind == TypeKind::TYPE_REFERENCE || py.kind == TypeKind::TYPE_POINTER || py.kind == TypeKind::TYPE_SLICE {
            return self.lunify(em, py.as_data.elem, dm, ay.as_data.elem, gens, la, depth + 1);
        }
        return false;
    }

    /// `(pm, t)` with the parameters `lp[i]` bound to `la[i]` (`ln` of them, concrete types of pool
    /// `dm`), as a concrete type interned into pool `dm`; an associated type grounds through its
    /// conformance (`assoc_norm`). False when another parameter remains.
    pub(package) fn ground_local(
        self: &Self,
        pm: ModuleId,
        t: TypeId,
        dm: ModuleId,
        lp: &[DefId; 8],
        la: &[TypeId; 8],
        ln: u32,
        out: &mut TypeId,
        depth: u32,
    ) bool {
        if depth > 16 || t == TYPE_NONE {
            return false;
        }
        let pa = self.module_ast_const(pm);
        let da = unsafe &mut *self.module_ast_ptr(dm);
        let y = *pa.type_at(t);
        if pa.type_concrete(t) {
            *out = da.reintern(pa, t);
            return true;
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in 0..ln {
                if lp[i as usize].module == y.module && lp[i as usize].node == y.as_data.decl {
                    *out = la[i as usize];
                    return true;
                }
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let l = *pa.const_lin_at(y.as_data.inst);
            let mut dl = ConstLin::new(l.ty);
            dl.to = l.to;
            let ptr32 = lay::target_for(self.arch).ptr == 4;
            let mut v = i128::zero();
            if !lin_subst_form(da, &l, &lp[0], &la[0], ln as i32, &mut dl, ptr32, 0) || !dl.is_concrete() || !dl.finish(
                dl.k,
                ptr32,
                &mut v,
            ) {
                return false;
            }
            *out = da.const_value(cval_bits(v), dl.to);
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.arr_like() {
            let mut e = TYPE_NONE;
            if !self.ground_local(pm, y.as_data.elem, dm, lp, la, ln, &mut e, depth + 1) {
                return false;
            }
            if y.arr_sym() {
                let mut lt = TYPE_NONE;
                if !self.ground_local(pm, y.as_data.arr.len, dm, lp, la, ln, &mut lt, depth + 1) {
                    return false;
                }
                *out = da.intern_array(y.kind, e, lt);
                return true;
            }
            let mut nt = y;
            nt.as_data.elem = e;
            *out = da.intern_type(nt);
            return true;
        }
        if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_ASSOC || y.kind == TypeKind::TYPE_DYN || y.fn_sig() || y.fn_inst() {
            let mut it = *pa.instance(y.rec());
            if y.kind == TypeKind::TYPE_DYN && it.decl == NODE_NONE {
                return false;
            }
            for i in 0..it.n {
                let mut g = TYPE_NONE;
                if !self.ground_local(pm, it.args[i as usize], dm, lp, la, ln, &mut g, depth + 1) {
                    return false;
                }
                it.args[i as usize] = g;
            }
            if y.kind == TypeKind::TYPE_ASSOC {
                return self.assoc_norm(dm, &it, out, depth + 1);
            }
            *out = if y.fn_sig() {
                da.intern_sig_rec(&it, y.qualifier)
            } else if y.fn_inst() {
                da.intern_closure_inst(y.module, y.as_data.fnp.decl, it.decl, it.args[0..it.n as usize])
            } else if y.kind == TypeKind::TYPE_DYN {
                da.intern_dyn(it.module, it.decl, it.args[0..it.n as usize], y.qualifier)
            } else {
                da.intern_instance(it.module, it.decl, it.args[0..it.n as usize])
            };
            return true;
        }
        return false;
    }

    /// The integer type of const generic parameter `gp` of module `m`, from its declared type: the
    /// builtin it names (through type aliases), i32 for an enum (a value is its discriminant), and
    /// BT_COUNT for any other type.
    pub(package) fn const_param_bt(self: &Self, m: ModuleId, gp: NodeId) BuiltinType {
        let mut tm = m;
        let mut a = self.module_ast_const(m);
        let mut tn = a.ext(gp).generic_param.const_type;
        let mut hops: u32 = 0;
        while tn != NODE_NONE && hops < 8 {
            let d = a.resolution_def(tn);
            if d.node == NODE_NONE {
                // A builtin type name resolves to nothing: it is known by its spelling.
                let n = a.at_const(tn);
                let sp = if n.kind == NodeKind::NODE_TYPE_PATH && a.at_const(tn).as_data.type_path.parts.len == 1 {
                    a.at_const(a.list(a.at_const(tn).as_data.type_path.parts)[0]).as_data.name.text
                } else if n.kind == NodeKind::NODE_IDENTIFIER {
                    n.as_data.name.text
                } else {
                    break;
                };
                let b = bt_of_name(&self.modules[tm as usize].source, sp);
                if b >= 0 {
                    return b as BuiltinType;
                }
                break;
            }
            let b = self.builtin_of_decl(d.module, d.node);
            if b >= 0 {
                return b as BuiltinType;
            }
            tm = d.module;
            a = self.module_ast_const(d.module);
            let dn = a.at_const(d.node);
            if dn.kind == NodeKind::NODE_ENUM {
                return BT_I32;
            }
            if dn.kind != NodeKind::NODE_TYPE_ALIAS {
                break;
            }
            tn = dn.as_data.type_alias.ty;
            hops += 1;
        }
        return BT_COUNT;
    }

    /// The enum type node `tn` of module `m` names, through type aliases; node NODE_NONE for any
    /// other type.
    pub(package) fn type_enum(self: &Self, m: ModuleId, tn: NodeId) DefId {
        let mut a = self.module_ast_const(m);
        let mut t = tn;
        let mut hops: u32 = 0;
        while t != NODE_NONE && hops < 8 {
            let d = a.resolution_def(t);
            if d.node == NODE_NONE {
                break;
            }
            a = self.module_ast_const(d.module);
            let dn = a.at_const(d.node);
            if dn.kind == NodeKind::NODE_ENUM {
                return d;
            }
            if dn.kind != NodeKind::NODE_TYPE_ALIAS {
                break;
            }
            t = dn.as_data.type_alias.ty;
            hops += 1;
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    /// Record a method DefId as referenced, for demand-driven instance-method emission.
    pub(package) fn mark_method_used(self: &mut Self, d: DefId) {
        if d.node == NODE_NONE {
            return;
        }
        let m = d.module as usize;
        while self.method_used.len() <= m {
            self.method_used.push(Vector::<bool>::new());
        }
        assert((d.node & NODE_BODY) == 0, "a method declaration is module syntax");
        if self.method_used[m].len() <= d.node as usize {
            // Size once to the module's node count so later marks are pure set()s.
            let mut n = self.module_ast_const(d.module).nodes.len();
            if n <= d.node as usize {
                n = d.node as usize + 1;
            }
            let inner = &mut self.method_used[m];
            inner.reserve(n - inner.len());
            while inner.len() < n {
                inner.push(false);
            }
        }
        self.method_used[m].set(d.node as usize, true);
    }

    /// True when method `d` was marked used (demanded) by any module.
    pub(package) const fn method_used_get(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE {
            return false;
        }
        let m = d.module as usize;
        if m >= self.method_used.len() {
            return false;
        }
        let inner = self.method_used.at(m);
        if d.node as usize >= inner.len() {
            return false;
        }
        return inner[d.node as usize];
    }

    // Cross-module name lookup.

    fn index_modules_and_sccs(self: &Self, idx: &mut PkgIndex, from: usize, n: usize) {
        for m in from..n {
            idx.mod_items.push(idx.items.len() as u32);
            idx.name_maps.push(Map::<u64, u32>::new());
            idx.mod_imports.push(idx.imports.len() as u32);
            idx.mod_globs.push(idx.globs.len() as u32);
            idx.mod_exts.push(idx.exts.len() as u32);
            if self.modules[m].has_ast {
                self.index_module(idx, m as ModuleId);
            }
        }
        idx.mod_items.push(idx.items.len() as u32);
        idx.mod_imports.push(idx.imports.len() as u32);
        idx.mod_globs.push(idx.globs.len() as u32);
        idx.mod_exts.push(idx.exts.len() as u32);
        idx.built_mods = n as u32;
        // Strongly connected components of the import graph (mutually importing modules share one),
        // numbered in completion order.
        let mut tgt = Vector::<u32>::with_capacity(idx.imports.len());
        for e in 0..idx.imports.len() {
            tgt.push(idx.imports[e]);
        }
        idx.scc_of.clear();
        let _ = gitems::condense(n, &idx.mod_imports, &tgt, &mut idx.scc_of);
    }

    fn fill_sugar_items(self: &Self) {
        let mods: []str = SI_MODULES;
        let names: []str = SI_NAMES;
        for si in 0..SI_COUNT_N {
            let mut hit = LookupHit { node: NODE_NONE, mid: 0 };
            let m = self.find(mods[si]);
            if m >= 0 {
                hit = self.glob_lookup(m as ModuleId, names[si], false);
            }
            unsafe (*self.index.get()).sugar_items.push(hit);
        }
    }

    /// (Re)build the package declaration index: symbols, items, name maps, import adjacency, and
    /// SCCs, in deterministic module and source order. Called through ensure_index
    /// on first lookup after loading; a module appended later (the LSP's batch load) triggers a full
    /// rebuild. Declaration names, spans, and imports are parse-final, so the result stays valid for
    /// the whole pipeline.
    pub(package) fn build_index(self: &Self) {
        let n = self.modules.len();
        let mut idx = PkgIndex {};
        self.index_modules_and_sccs(&mut idx, 0, n);
        self.index_pl_deps(&mut idx);
        // The prelude name map: every public top-level name of every prelude module, keyed by
        // (symbol, namespace), the first prelude module in module order winning (the order a walk
        // over the modules would answer in). prelude_lookup answers from it alone.
        for m in 0..n {
            if !self.modules[m].prelude {
                continue;
            }
            for it in idx.mod_items[m] as usize..idx.mod_items[m + 1] as usize {
                let im = idx.items.at(it);
                if im.owner != ITEM_NONE || im.name == SYM_NONE {
                    continue;
                }
                idx.pl_names.insert(im.name);
                if im.is_type || im.kind == ItemKind::IK_FUNCTION as u8 && self.module_ast_const(m as ModuleId).ext(
                    im.node,
                ).function.generics.len != 0 {
                    idx.pl_stems.insert(im.name);
                }
                if !vis_exported(im.vis) {
                    continue;
                }
                let key = im.name as u64 * 2u64 + if im.is_type {
                    1u64
                } else {
                    0u64
                };
                if idx.pl_map.get(&key).is_none() {
                    idx.pl_map.insert(key, im.node as u64 << 32 | m as u64);
                }
            }
        }
        self.index_shadows(&mut idx);
        // Through a reference, so the assignment drops the index it replaces (a raw place's does not).
        let slot = unsafe &mut *self.index.get();
        *slot = idx;
        // Sugar-shim table: (module path, fn name) hooks, resolved through the finished index (find
        // and glob_lookup read self.idx). glob_lookup only warms closure caches; the index tables it
        // answers from are final above, so resolving after the swap sees exactly the built state.
        self.fill_sugar_items();
    }

    /// Index the modules appended since the index was built (`load_user` after a checked prelude),
    /// keeping every existing module's items, symbols and ids: the modules before them import none of
    /// them. The import components, the sugar shims and the signature table are computed again.
    pub(package) fn index_append(self: &mut Self) {
        let n = self.modules.len();
        let from = self.idx().built_mods as usize;
        if from == n {
            return;
        }
        // Drop the end sentinels, append the new modules' rows, put the sentinels back.
        let _ = self.idx_mut().mod_items.pop();
        let _ = self.idx_mut().mod_imports.pop();
        let _ = self.idx_mut().mod_globs.pop();
        let _ = self.idx_mut().mod_exts.pop();
        let mut idx = replace(self.idx_mut(), PkgIndex {});
        self.index_modules_and_sccs(&mut idx, from, n);
        idx.sugar_items.clear();
        idx.sigs.clear();
        idx.sig_types.clear();
        idx.sig_of = Map::<u64, u32>::new();
        idx.confs.clear();
        idx.conf_of = Map::<u64, u64>::new();
        idx.sigs_built = false;
        idx.shadow = Set::<SymbolId>::new();
        self.index_pl_deps(&mut idx);
        self.index_shadows(&mut idx);
        *self.idx_mut() = idx;
        self.fill_sugar_items();
    }

    /// The resolved decl behind a sugar-lowering shim (NODE_NONE DefId when its module is not loaded).
    pub(package) const fn sugar_item(self: &Self, k: SugarItem) DefId {
        let h = self.idx().sugar_items.at(k as usize);
        return DefId { module: h.mid, node: h.node };
    }

    /// Fill the function-signature metadata from the owners' typed facts: one ItemSig per indexed
    /// fn/method, its param and return TypeIds copied out of the owner's per-node type table, then
    /// the conformances by interface (`PkgIndex.confs`). Runs once, after the whole package is
    /// type-checked (the driver calls it before instance planning); an index rebuild (a module
    /// appended later) clears the tables, and the next call refills them.
    pub(package) fn ensure_sigs(self: &mut Self) {
        self.ensure_index();
        if self.idx().sigs_built {
            return;
        }
        self.idx_mut().sigs_built = true;
        for k in 0..self.idx().items.len() {
            let it = *self.idx().items.at(k);
            if it.kind != ItemKind::IK_FUNCTION as u8 && it.kind != ItemKind::IK_METHOD as u8 {
                continue;
            }
            let a = self.module_ast_const(it.module);
            // An unchecked module (or a node past its typed range) records nothing: the query
            // then answers null exactly where the typed facts hold no signature either.
            if !a.valid(it.node) || a.at_const(it.node).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let fd = a.ext(it.node).function;
            let start = self.idx().sig_types.len() as u32;
            for pi in 0..fd.params.len {
                let pt = self.module_ast_const(it.module).type_of(
                    self.module_ast_const(it.module).list(fd.params)[pi as usize],
                );
                self.idx_mut().sig_types.push(pt);
            }
            for ri in 0..fd.returns.len {
                let rt = self.module_ast_const(it.module).type_of(
                    self.module_ast_const(it.module).list(fd.returns)[ri as usize],
                );
                self.idx_mut().sig_types.push(rt);
            }
            let at = self.idx().sigs.len() as u32;
            self.idx_mut().sig_of.insert(skey_mix(0, it.module as u64 << 32 | it.node as u64), at);
            self.idx_mut().sigs.push(
                ItemSig {
                    start: start,
                    np: fd.params.len as u16,
                    nr: fd.returns.len as u16,
                    generic: fd.generics.len != 0,
                },
            );
        }
        let mut rows = Vector::<u64>::with_capacity(self.idx().exts.len());
        let mut keys = Vector::<u64>::with_capacity(self.idx().exts.len());
        for m in 0..self.modules.len() {
            for k in self.idx().mod_exts[m] as usize..self.idx().mod_exts[m + 1] as usize {
                let row = m as u64 << 32 | self.idx().exts[k] as u64;
                let d = self.ext_iface(row);
                if d.node != NODE_NONE {
                    rows.push(row);
                    keys.push(skey_mix(0, d.module as u64 << 32 | d.node as u64));
                }
            }
        }
        // Chain the rows per interface back to front, then lay each chain out at its first row.
        let mut head = Map::<u64, u32>::new();
        let mut next = Vector::<u32>::new();
        next.resize_default(rows.len());
        let mut x = rows.len();
        while x > 0 {
            x -= 1;
            next[x] = (switch head.get(&keys[x]) {
                Some(v) => *v,
                None => CO_NONE,
            });
            head.insert(keys[x], x as u32);
        }
        self.idx_mut().confs.reserve(rows.len());
        for x in 0..rows.len() {
            if *head.get(&keys[x]).unwrap() != x as u32 {
                continue;
            }
            let lo = self.idx().confs.len() as u64;
            let mut r = x as u32;
            while r != CO_NONE {
                self.idx_mut().confs.push(rows[r as usize]);
                r = next[r as usize];
            }
            let hi = self.idx().confs.len() as u64;
            self.idx_mut().conf_of.insert(keys[x], lo << 32 | hi);
        }
    }

    // The interface the extend of `row` (module << 32 | extend node) conforms its target to, node
    // NONE for a plain extend.
    pub(package) fn ext_iface(self: &Self, row: u64) DefId {
        let a = self.module_ast_const((row >> 32) as ModuleId);
        let ip = a.ext(row as NodeId).extend_def.interface_type;
        if ip == NODE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        return a.resolution_def(ip);
    }

    /// The one written conformance to interface `iface` (`module << 32 | extend node`) when the package
    /// has exactly one, once its metadata is built (`ensure_sigs`); else `u64::MAX`.
    pub(package) fn sole_conformance(self: &Self, iface: DefId) u64 {
        if !self.idx().sigs_built {
            return u64::MAX;
        }
        return switch self.idx().conf_of.get(&skey_mix(0, iface.module as u64 << 32 | iface.node as u64)) {
            Some(v) => if (*v & 0xFFFFFFFFu64) - (*v >> 32) == 1 {
                self.idx().confs[(*v >> 32) as usize]
            } else {
                u64::MAX
            },
            None => u64::MAX,
        };
    }

    /// The signature metadata for fn decl (m, node), or null when none is recorded.
    pub(package) const fn item_sig(self: &Self, m: ModuleId, node: NodeId) *const ItemSig {
        if let Some(i) = self.idx().sig_of.get(&skey_mix(0, m as u64 << 32 | node as u64)) {
            return self.idx().sigs.at((*i) as usize);
        }
        return null;
    }

    /// Entry `i` of the signature type pool (see `sigs`).
    pub(package) const fn sig_type(self: &Self, i: u32) TypeId {
        return self.idx().sig_types[i as usize];
    }

    /// Build the index if it does not cover the current module set (cheap check; see build_index).
    pub(package) fn ensure_index(self: &Self) {
        if self.idx().built_mods as usize != self.modules.len() {
            self.build_index();
        }
    }

    /// The package declaration index (`index`).
    pub(package) const fn idx(self: &Self) &PkgIndex {
        return self.index.get_ref();
    }

    /// The package declaration index, to change.
    pub(package) const fn idx_mut(self: &mut Self) &mut PkgIndex {
        return self.index.get_mut();
    }

    // Record one named declaration: intern the name, append its ItemMeta, and (for top-level names
    // only, owner == ITEM_NONE) claim its (name, namespace, visibility) key first-occurrence-wins.
    // A function or const under an extend (`owner`) is a method or an associated const; a node of
    // any other kind records nothing.
    fn index_decl(self: &Self, idx: &mut PkgIndex, mid: ModuleId, src: str, node: NodeId, owner: ItemId) {
        let ast = self.module_ast_const(mid);
        let n = ast.at_const(node);
        let mut is_type = true;
        let mut vis = VIS_PRIVATE;
        let mut name_node = NODE_NONE;
        let mut kind = ItemKind::IK_STRUCT;
        switch n.kind {
            NODE_STRUCT | NODE_ENUM => {
                name_node = ast.ext_name(node);
                vis = ast.ext(node).aggregate.vis;
                if n.kind == NodeKind::NODE_ENUM {
                    kind = IK_ENUM;
                    let ms = ast.ext(node).aggregate.members;
                    for i in 0..ms.len {
                        let vsp = ast.at_const(ast.at_const(ast.list(ms)[i as usize]).as_data.variant.name).as_data.name.text;
                        idx.variant_names.insert(idx.syms.intern(src.slice(vsp.start as usize, vsp.end as usize)));
                    }
                }
            },
            NODE_TYPE_ALIAS => {
                name_node = n.as_data.type_alias.name;
                vis = n.as_data.type_alias.vis;
                kind = IK_TYPE_ALIAS;
            },
            NODE_INTERFACE => {
                name_node = ast.ext_name(node);
                vis = ast.ext(node).interface_def.vis;
                kind = IK_INTERFACE;
            },
            NODE_FUNCTION => {
                name_node = ast.ext_name(node);
                vis = ast.ext(node).function.vis;
                is_type = false;
                kind = pick(owner == ITEM_NONE, ItemKind::IK_FUNCTION, ItemKind::IK_METHOD);
            },
            NODE_CONST => {
                name_node = n.as_data.const_def.name;
                vis = n.as_data.const_def.vis;
                is_type = false;
                kind = pick(owner == ITEM_NONE, ItemKind::IK_CONST, ItemKind::IK_ASSOC_CONST);
            },
            _ => {},
        }
        if name_node == NODE_NONE {
            return;
        }
        let sp = ast.at_const(name_node).as_data.name.text;
        let len = sp.end - sp.start;
        let sym = idx.syms.intern(src.slice(sp.start as usize, sp.end as usize));
        let it = idx.items.len() as ItemId;
        idx.items.push(
            ItemMeta {
                module: mid,
                node: node,
                owner: owner,
                kind: kind as u8,
                name: sym,
                vis: vis,
                is_type: is_type,
                start: sp.start,
                len: len,
            },
        );
        if owner == ITEM_NONE {
            let key = sym as u64 * 4u64 + if is_type {
                2u64
            } else {
                0u64
            } + if vis_exported(vis) {
                1u64
            } else {
                0u64
            };
            let nm = &mut idx.name_maps[mid as usize];
            if nm.get(&key).is_none() {
                nm.insert(key, it);
            }
        }
    }

    // Fill `idx.pl_dep` from the import graph: a std module stays one while every module that imports
    // it is a prelude module or another one, and one of them is (a module the program or the build's
    // root names is not). Each pass only clears entries, so at most one pass per module.
    fn index_pl_deps(self: &Self, idx: &mut PkgIndex) {
        let n = self.modules.len();
        let mut dep = Vector::<bool>::with_capacity(n);
        for m in 0..n {
            dep.push(
                self.modules[m].has_ast && !self.modules[m].prelude && self.modules[m].pkg == PKG_STD && !self.is_rt(
                    m as i32,
                ),
            );
        }
        // Per module: bit 0 a prelude module or a candidate imports it, bit 1 another module does.
        let mut by = Vector::<u8>::new();
        by.resize_default(n);
        for _pass in 0..n + 1 {
            for m in 0..n {
                by.set(m, 0);
            }
            for x in 0..n {
                let from = pick(self.modules[x].prelude || dep[x], 1u8, 2u8);
                for e in idx.mod_imports[x]..idx.mod_imports[x + 1] {
                    let d = idx.imports[e as usize] as usize;
                    by.set(d, by[d] | from);
                }
            }
            let mut changed = false;
            for m in 0..n {
                if dep[m] && by[m] != 1 {
                    dep.set(m, false);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        idx.pl_dep = dep;
    }

    // Fill `idx.shadow` (see PkgIndex) when the package holds exactly one program module besides the
    // runtime.
    fn index_shadows(self: &Self, idx: &mut PkgIndex) {
        let n = self.modules.len();
        let mut user = n;
        for m in 0..n {
            if !self.modules[m].prelude && !self.is_rt(m as i32) && !idx.pl_dep[m] {
                if user != n {
                    return;
                }
                user = m;
            }
        }
        if user == n {
            return;
        }
        let ast = self.module_ast_const(user as ModuleId);
        for it in idx.mod_items[user] as usize..idx.mod_items[user + 1] as usize {
            let im = idx.items.at(it);
            if im.owner != ITEM_NONE || im.name == SYM_NONE || !idx.pl_names.contains(&im.name) {
                continue;
            }
            // An extern item IS its C symbol.
            let d = ast.at_const(im.node);
            let ext = switch d.kind {
                NODE_FUNCTION => ast.ext(im.node).function.is_extern(),
                NODE_STRUCT | NODE_ENUM => ast.ext_agg(im.node).is_extern,
                NODE_CONST => d.as_const_def().is_extern,
                _ => false,
            };
            if !ext {
                idx.shadow.insert(im.name);
            }
        }
    }

    // Collect module `mid`'s declarations, associated items, and resolved imports into `idx`.
    // Classification matches the pre-index lookup scan exactly (same kinds, same first-wins order);
    // extend bodies additionally contribute IK_EXTEND/IK_METHOD/IK_ASSOC_CONST records.
    fn index_module(self: &Self, idx: &mut PkgIndex, mid: ModuleId) {
        let m = mid as usize;
        let src = self.modules[m].source.as_str();
        let ast = self.module_ast_const(mid);
        let items = ast.at_const(ast.root).as_data.program.items;
        let ids = ast.list(items);
        for i in 0..items.len {
            let nid = ids[i as usize];
            let n = ast.at_const(nid);
            if n.kind == NodeKind::NODE_IMPORT {
                let path = join_parts(ast, src, n.as_data.import_decl.path, "::");
                let c = self.find_in(mid, &path);
                if c >= 0 {
                    let mut dup = false;
                    let from = idx.mod_imports[m];
                    for e in from as usize..idx.imports.len() {
                        if idx.imports[e] == c as ModuleId {
                            dup = true;
                        }
                    }
                    if !dup {
                        idx.imports.push(c as ModuleId);
                    }
                    let mut gdup = !n.as_import().glob;
                    for e in idx.mod_globs[m] as usize..idx.globs.len() {
                        gdup = gdup || idx.globs[e] == c as ModuleId;
                    }
                    if !gdup {
                        idx.globs.push(c as ModuleId);
                    }
                }
            } else if n.kind == NodeKind::NODE_EXTERN_BLOCK {
                // `pub` raw bindings / opaque handles live one level down, inside the extern block;
                // they name package-level items exactly like top-level decls (an extern enum's
                // variants come from the C header, so they get no variant records).
                let inner = n.as_data.extern_block.items;
                for j in 0..inner.len {
                    self.index_decl(idx, mid, src, ast.list(inner)[j as usize], ITEM_NONE);
                }
            } else if n.kind == NodeKind::NODE_EXTEND {
                // The extend itself anchors its associated items (owner links); it claims no name.
                idx.exts.push(nid);
                let eid = idx.items.len() as ItemId;
                let esp = n.span;
                idx.items.push(
                    ItemMeta {
                        module: mid,
                        node: nid,
                        owner: ITEM_NONE,
                        kind: ItemKind::IK_EXTEND as u8,
                        name: SYM_NONE,
                        vis: VIS_PRIVATE,
                        is_type: false,
                        start: esp.start,
                        len: esp.end - esp.start,
                    },
                );
                // Only methods and associated consts: an extend-body type alias is not indexed.
                let inner = ast.ext(nid).extend_def.items;
                for j in 0..inner.len {
                    let iid = ast.list(inner)[j as usize];
                    let ik = ast.at_const(iid).kind;
                    if ik == NodeKind::NODE_FUNCTION || ik == NodeKind::NODE_CONST {
                        self.index_decl(idx, mid, src, iid, eid);
                    }
                }
            } else {
                self.index_decl(idx, mid, src, nid, ITEM_NONE);
                if n.kind == NodeKind::NODE_ENUM {
                    let ms = ast.ext(nid).aggregate.members;
                    for k in 0..ms.len {
                        let vk = mid as u64 << 32 | ast.list(ms)[k as usize] as u64;
                        idx.variants.insert(skey_mix(0, vk), nid as u64 << 32 | k as u64);
                    }
                }
            }
        }
    }

    /// Find a top-level declaration named `name` in module `mid` that module `from` sees (`vis_ok`;
    /// `FROM_ANY`: every exported one): a type when `want_type`, otherwise a value. Returns the decl's
    /// NodeId within module `mid`'s Ast, or NODE_NONE. O(1): a byte-exact symbol probe plus one name-map
    /// probe into the package declaration index.
    @always_inline
    pub(package) fn lookup(self: &Self, from: u32, mid: ModuleId, name: str, want_type: bool) NodeId {
        if !self.modules[mid as usize].has_ast {
            return NODE_NONE;
        }
        self.ensure_index();
        let s = self.idx().syms.find(name);
        if s == SYM_NONE {
            return NODE_NONE;
        }
        return self.lookup_sym(from, mid, s, want_type);
    }

    /// A top-level declaration named `name` that module `mid` declares, exported or not: a type when
    /// `want_type`, otherwise a value; NODE_NONE when it declares none.
    pub(package) fn lookup_own(self: &Self, mid: ModuleId, name: str, want_type: bool) NodeId {
        if !self.modules[mid as usize].has_ast {
            return NODE_NONE;
        }
        self.ensure_index();
        let s = self.idx().syms.find(name);
        if s == SYM_NONE {
            return NODE_NONE;
        }
        let key = s as u64 * 4u64 + if want_type {
            2u64
        } else {
            0u64
        };
        for e in 0..2u64 {
            if let Some(it) = self.idx().name_maps[mid as usize].get(&(key + e)) {
                return self.idx().items.at((*it) as usize).node;
            }
        }
        return NODE_NONE;
    }

    /// `lookup` by the name's interned symbol `s`, for a caller that probes many modules with one
    /// name. The index must cover `mid` (`ensure_index`); a module without an Ast has no entry.
    @always_inline
    pub(package) fn lookup_sym(self: &Self, from: u32, mid: ModuleId, s: SymbolId, want_type: bool) NodeId {
        let key = s as u64 * 4u64 + if want_type {
            2u64
        } else {
            0u64
        } + 1u64;
        let it = self.idx().name_maps[mid as usize].get(&key);
        if it.is_none() {
            return NODE_NONE;
        }
        let im = self.idx().items.at((*it.unwrap()) as usize);
        if !self.vis_ok(from, mid, im.vis) {
            return NODE_NONE;
        }
        return im.node;
    }

    /// What `<mid>::<s>` names for module `from`: an item `mid` declares, else the first in import order
    /// that a module `mid` glob-imports declares, or one of that module's imports. An implicit directory
    /// index reaches its files' own items only, and sets `amb` when two of its files declare the name.
    pub(package) fn qual_lookup(self: &Self, from: u32, mid: ModuleId, s: SymbolId, want_type: bool, amb: &mut bool) LookupHit {
        let d = self.lookup_sym(from, mid, s, want_type);
        if d != NODE_NONE {
            return LookupHit { node: d, mid: mid };
        }
        let ii = self.modules[mid as usize].implicit_index;
        let mut hit = LookupHit { node: NODE_NONE, mid: 0 };
        for g in self.idx().mod_globs[mid as usize] as usize..self.idx().mod_globs[mid as usize + 1] as usize {
            let gm = self.idx().globs[g];
            let mut h = LookupHit { node: self.lookup_sym(from, gm, s, want_type), mid: gm };
            if !ii {
                self.ensure_closure(gm);
                let lst = self.clo_lists.get_ref().at(gm as usize);
                let mut i: usize = 1; // the closure starts with `gm` itself
                while h.node == NODE_NONE && i < lst.len() {
                    h = LookupHit { node: self.lookup_sym(from, lst[i], s, want_type), mid: lst[i] };
                    i += 1;
                }
            }
            if h.node != NODE_NONE {
                if hit.node != NODE_NONE {
                    *amb = true;
                    break;
                }
                hit = h;
                if !ii {
                    break;
                }
            }
        }
        return hit;
    }

    /// The `VIS_*` of declaration `node` of module `mid`.
    pub(package) fn decl_vis(self: &Self, mid: ModuleId, node: NodeId) u8 {
        return node_vis(self.module_ast_const(mid), node);
    }

    /// Like lookup but across every prelude module (the first in module order wins); the hit's `mid`
    /// is the owning module. One probe of the index's prelude name map.
    /// Is declaration `d` the prelude's type or interface `name`? A program's item of that name is not.
    pub(package) fn is_prelude_item(self: &Self, d: DefId, name: str) bool {
        let h = self.prelude_lookup(name, true);
        return h.node != NODE_NONE && d.node == h.node && d.module == h.mid;
    }

    /// Whether the build runs the checks of conversions into pattern types (`ir::CT_PATTERN`): it does not
    /// prove them (`-fno-prove`), or runs the contract checks (`-fcontract-checks`).
    pub(package) const fn pat_checks_run(self: &Self) bool {
        return (self.cg & (bman::CG_CONTRACT_CHECKS | bman::CG_NO_PROVE)) != 0;
    }

    /// Whether the build runs the contract checks of module `m`'s code (`-fcontract-checks`): the
    /// program's. A std module's clauses are proved and may name spec functions, which have no run-time
    /// form.
    pub(package) const fn contract_checks_run(self: &Self, m: ModuleId) bool {
        return (self.cg & bman::CG_CONTRACT_CHECKS) != 0 && self.modules.at(m as usize).pkg != PKG_STD;
    }

    pub(package) fn prelude_lookup(self: &Self, name: str, want_type: bool) LookupHit {
        self.ensure_index();
        let s = self.idx().syms.find(name);
        if s == SYM_NONE {
            return LookupHit { node: NODE_NONE, mid: 0 };
        }
        let lk = s as u64 * 2u64 + if want_type {
            1u64
        } else {
            0u64
        };
        return switch self.idx().pl_map.get(&lk) {
            Some(v) => LookupHit { node: (*v >> 32) as NodeId, mid: (*v & 0xFFFFFFFFu64) as ModuleId },
            None => LookupHit { node: NODE_NONE, mid: 0 },
        };
    }

    // Build (once) the cached [mid, transitive imports...] walk order for glob_lookup. Imports are
    // load-final, so the list stays valid for the whole pipeline.
    fn ensure_closure(self: &Self, mid: ModuleId) {
        let n = self.modules.len();
        let lists = unsafe &mut *self.clo_lists.get();
        let built = unsafe &mut *self.clo_built.get();
        while lists.len() < n {
            lists.push(Vector::<ModuleId>::new());
            built.push(false);
        }
        if built[mid as usize] {
            return;
        }
        let clo = self.import_closure(mid);
        let lst = &mut lists[mid as usize];
        lst.push(mid);
        for i in 0..clo.len() {
            lst.push(clo[i]);
        }
        built.set(mid as usize, true);
    }

    /// `mid`'s cached [mid, transitive imports...] list (built on first use; imports are load-final).
    /// The LSP's incremental rebuild reads it to decide which modules an edit can reach. NOTE: the
    /// implicit prelude is NOT in the list: a prelude edit must be treated as reaching everything.
    pub(package) fn module_closure(self: &Self, mid: ModuleId) *const Vector<ModuleId> {
        self.ensure_closure(mid);
        return self.clo_lists.get_ref().at(mid as usize);
    }

    /// Lookup extended over `mid`'s transitive imports (imports are public, C-style): searches `mid` itself,
    /// then every module it imports breadth-first in declaration order (the cached closure list). First hit
    /// wins.
    pub(package) fn glob_lookup(self: &Self, mid: ModuleId, name: str, want_type: bool) LookupHit {
        if mid as usize >= self.modules.len() {
            return LookupHit { node: NODE_NONE, mid: 0 };
        }
        self.ensure_closure(mid);
        let lst = self.clo_lists.get_ref().at(mid as usize);
        for i in 0..lst.len() {
            let mo = lst[i];
            let d = self.lookup(FROM_ANY, mo, name, want_type);
            if d != NODE_NONE {
                return LookupHit { node: d, mid: mo };
            }
        }
        return LookupHit { node: NODE_NONE, mid: 0 };
    }

    /// The modules `mid` transitively imports (excluding `mid` itself), breadth-first in declaration
    /// order: a BFS over the index import adjacency (identical order to the old per-call AST walk).
    pub(package) fn import_closure(self: &Self, mid: ModuleId) Vector<ModuleId> {
        let n = self.modules.len();
        let mut out = Vector::<ModuleId>::new();
        if mid as usize > n {
            return out;
        } // the standalone Ast (module == count) has no imports to walk
        self.ensure_index();
        let mut seen = Vector::<bool>::new();
        for s in 0..n + 1 {
            seen.push(false);
        }
        seen.set(mid as usize, true);
        let mut head: usize = 0;
        let mut cur = mid;
        let mut go = true;
        while go {
            if cur as usize < n {
                let from = self.idx().mod_imports[cur as usize] as usize;
                let to = self.idx().mod_imports[cur as usize + 1] as usize;
                for e in from..to {
                    let c = self.idx().imports[e];
                    if !seen[c as usize] {
                        seen.set(c as usize, true);
                        out.push(c);
                    }
                }
            }
            if head >= out.len() {
                go = false;
            } else {
                cur = out[head];
                head = head + 1;
            }
        }
        return out;
    }

    // Is `m` a user (non-prelude) module? The standalone test Ast lives at module == count (outside modules).
    const fn module_is_user(self: &Self, m: ModuleId) bool {
        return m as usize >= self.modules.len() || !self.modules[m as usize].prelude;
    }

    /// Fill row `from` of `mod_refs` (`row`: its `mod_refs_w` words, zero on entry) from the
    /// module's resolutions, both arenas. Call once all resolutions are final and before any body
    /// arena is released; one pass over the module's resolutions, independent of every other row.
    pub(package) fn mod_refs_row(self: &Self, from: usize, row: []mut u64) {
        let n = self.modules.len();
        if !self.modules[from].has_ast {
            return;
        }
        let ra = self.modules[from].ast.get_ref();
        if !ra.resolutions.frozen() && !ra.b.resolutions.frozen() {
            let p0 = ra.resolutions.base_slice();
            for i in 0..p0.len() {
                let d = p0[i];
                let to = d.module as usize;
                if d.node != NODE_NONE && to < n {
                    row[to >> 6] = row[to >> 6] | 1u64 << (to & 63) as u64;
                }
            }
            let p1 = ra.b.resolutions.base_slice();
            for i in 0..p1.len() {
                let d = p1[i];
                let to = d.module as usize;
                if d.node != NODE_NONE && to < n {
                    row[to >> 6] = row[to >> 6] | 1u64 << (to & 63) as u64;
                }
            }
            return;
        }
        let nb = ra.nodes.len();
        for i in 0..ra.nnodes() {
            let d = ra.resolution_def(Ast::nth_id_n(nb, i));
            let to = d.module as usize;
            if d.node != NODE_NONE && to < n {
                row[to / 64] = row[to / 64] | 1u64 << (to % 64) as u64;
            }
        }
    }

    // Does module `from`'s code reference anything in module `to` (a cross-module use edge)?
    fn module_imports(self: &Self, from: ModuleId, to: ModuleId) bool {
        let n = self.modules.len();
        if from as usize >= n || !self.modules[from as usize].has_ast {
            return false;
        }
        // Fast path: O(1) bitset query once built (see mod_refs_row). `to >= n` is untracked, so fall
        // through to the linear scan (preserves exact semantics for the standalone-test Ast at module==n).
        if self.mod_refs_ready && to as usize < n {
            let word = self.mod_refs[from as usize * self.mod_refs_w + to as usize / 64];
            return (word & 1u64 << (to as usize % 64) as u64) != 0;
        }
        let ra = self.modules[from as usize].ast.get_ref();
        let nb9 = ra.nodes.len();
        let nn9 = ra.nnodes();
        for i in 0..nn9 {
            let d = ra.resolution_def(Ast::nth_id_n(nb9, i));
            if d.node != NODE_NONE && d.module == to {
                return true;
            }
        }
        return false;
    }

    // The user module a type argument's layout is complete in, or MODULE_NONE (self-contained / builtin).
    // `am` names the module whose Ast pool `t` lives in (re-derived each call so no borrow spans a recursion).
    fn type_user_home(self: &Self, am: ModuleId, t: TypeId) ModuleId {
        let y = *self.modules[am as usize].ast.get_ref().type_at(t);
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_ARRAY {
            return self.type_user_home(am, y.as_data.elem);
        }
        if y.kind == TypeKind::TYPE_SLICE {
            return 0xFFFF;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_FUNCTION && !y.fn_sig() {
            if self.module_is_user(y.module) {
                return y.module;
            }
            return 0xFFFF;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.modules[am as usize].ast.get_ref().instance(y.as_data.inst);
            return self.instance_home_in(am, &it);
        }
        return 0xFFFF;
    }

    /// The module that emits instance `it` seen from module `am`: the first argument type whose
    /// home is a user module or imports the instance's own module, else the instance's module.
    pub(package) fn instance_home_in(self: &Self, am: ModuleId, it: &TyInstance) ModuleId {
        for i in 0..it.n {
            let h = self.type_user_home(am, it.args[i as usize]);
            if h != 0xFFFF as ModuleId && (self.module_is_user(h) || self.module_imports(h, it.module)) {
                return h;
            }
        }
        return it.module;
    }

    /// The modules whose emission precedes module `a`'s: an instance `a` re-homes, a method
    /// instance on a foreign generic, and a generic call into a foreign function. Reads `a`'s
    /// instance, method-instance and generic-call tables and the callees' declarations; the
    /// generic-call table names body nodes, so the row is computed while `a`'s body syntax is
    /// live.
    pub(package) fn emit_dep_row(self: &Self, a: usize, out: &mut Vector<ModuleId>) {
        let n = self.modules.len();
        out.truncate(0);
        if !self.modules[a].has_ast {
            return;
        }
        let mut dep = Set::<ModuleId>::new();
        let aa = self.module_ast_const(a as ModuleId);
        let mut i: usize = 0;
        while i < aa.ninstances() {
            let it = *aa.used_instance(i);
            let bi = it.module as usize;
            if bi >= n || bi == a || dep.contains(&it.module) {
                i = i + 1;
                continue;
            }
            let mut concrete = true;
            for k in 0..it.n {
                if !aa.type_concrete(it.args[k as usize]) {
                    concrete = false;
                }
            }
            if concrete && self.instance_home_in(a as ModuleId, &it) == a as ModuleId {
                dep.insert(it.module);
                out.push(bi as ModuleId);
            }
            i = i + 1;
        }
        i = 0;
        while i < aa.mono.len() {
            let mnode = aa.mono[i].node;
            if aa.at_const(mnode).kind != NodeKind::NODE_CALL {
                i = i + 1;
                continue;
            }
            let callee_id = aa.at_const(mnode).as_data.call.callee;
            let ck = aa.at_const(callee_id).kind;
            let fd = if ck == NodeKind::NODE_GENERIC_SPECIALIZATION {
                let e = aa.at_const(callee_id).as_data.specialization.expression;
                aa.resolution_def(e)
            } else {
                aa.resolution_def(callee_id)
            };
            let bi = fd.module as usize;
            if fd.node == NODE_NONE || bi >= n || bi == a || dep.contains(&fd.module) {
                i = i + 1;
                continue;
            }
            if !self.modules[bi].has_ast {
                i = i + 1;
                continue;
            }
            let bast = self.module_ast_const(fd.module);
            if bast.at_const(fd.node).kind != NodeKind::NODE_FUNCTION {
                i = i + 1;
                continue;
            }
            dep.insert(fd.module);
            out.push(bi as ModuleId);
            i = i + 1;
        }
    }

    /// Dependency-first module emit order: if module `a` full-monomorphizes a generic owned by `b` (re-homing a
    /// concrete instance to `a` itself), `b` must be emitted first. Kahn topo-sort with a lowest-id tiebreak;
    /// `order` is filled with `modules.len()` entries.
    pub(package) fn emit_order(self: &Self, order: &mut Vector<ModuleId>) {
        let n = self.modules.len();
        if n == 0 {
            return;
        }
        // Reverse edges in CSR form (`users[user_off[b]..user_off[b + 1]]` are the modules that emit
        // after `b`) and a min-heap of the ready modules: O(E + M log M).
        let mut deps = Vector::<Vector<ModuleId>>::new();
        deps.resize_default(n);
        for a in 0..n {
            self.emit_dep_row(a, deps.index_mut(a));
        }
        let mut indeg = Vector::<u32>::new();
        indeg.resize_default(n);
        let mut user_off = Vector::<u32>::new();
        user_off.resize_default(n + 1);
        for a in 0..n {
            let r = deps.at(a);
            indeg.set(a, r.len() as u32);
            for k in 0..r.len() {
                let bi = r[k] as usize + 1;
                user_off.set(bi, user_off[bi] + 1);
            }
        }
        for b in 0..n {
            user_off.set(b + 1, user_off[b + 1] + user_off[b]);
        }
        let mut fill = Vector::<u32>::new();
        fill.resize_default(n);
        let mut users = Vector::<u32>::new();
        users.resize_default(user_off[n] as usize);
        for a in 0..n {
            let r = deps.at(a);
            for k in 0..r.len() {
                let bi = r[k] as usize;
                users.set((user_off[bi] + fill[bi]) as usize, a as u32);
                fill.set(bi, fill[bi] + 1);
            }
        }
        let mut done = Vector::<bool>::new();
        done.resize_default(n);
        let mut ready = Vector::<u64>::new();
        for a in 0..n {
            if indeg[a] == 0 {
                gitems::heap_push(&mut ready, a as u64);
            }
        }
        // A cycle leaves no ready module: the lowest one not yet emitted goes next.
        let mut low: usize = 0;
        for _ in 0..n {
            if ready.len() == 0 {
                while done[low] {
                    low = low + 1;
                }
                gitems::heap_push(&mut ready, low as u64);
            }
            let pick = gitems::heap_pop(&mut ready) as usize;
            order.push(pick as ModuleId);
            done.set(pick, true);
            for k in user_off[pick] as usize..user_off[pick + 1] as usize {
                let x = users[k] as usize;
                if !done[x] {
                    indeg.set(x, indeg[x] - 1);
                    if indeg[x] == 0 {
                        gitems::heap_push(&mut ready, x as u64);
                    }
                }
            }
        }
    }

    // Auto-import the prelude: every TOP-LEVEL `<std_dir>/*.spc` (not subdirectories) becomes a prelude module
    // whose public items resolve unqualified. A file already loaded (explicitly imported) is flagged in place;
    // otherwise it is loaded under the reserved `__std::` namespace so its build output never collides with a
    // user's own `std/` folder. Names are sorted for deterministic module ids regardless of readdir order.
    // `user_vectors`: a module the caller loads after the prelude names a vector (`package_from_source_arch`).
    /// Whether a loaded module names a vector (`Ast.names_vectors`; prelude modules aside).
    pub(package) const fn names_vectors(self: &Self) bool {
        for i in 0..self.modules.len() {
            let md = &self.modules[i];
            if md.has_ast && md.ast.get_ref().names_vectors && !md.prelude {
                return true;
            }
        }
        return false;
    }

    // The copies' feature sets (`simd_levels`) of `simd_dispatch` over the build's features.
    /// Whether a level of `simd_levels` holds a vector backend entry the build's features do not: the
    /// vector code's copies (`CEmit::dispatch_prologue`).
    pub(package) const fn levels_plan_vectors(self: &Self) bool {
        let build = cf::close(self.features);
        for k in 0..self.simd_levels.len() {
            for i in 0..self.simd_table.len() {
                let efs = self.simd_table.at(i).fs;
                if cf::contains(self.simd_levels[k], efs) && !cf::contains(build, efs) {
                    return true;
                }
            }
        }
        return false;
    }

    /// Whether a level of `simd_levels` has a scalar feature the build's features lack, which a function's
    /// run-time copy may take (`lir::ir::CPU_SCALAR`, the code generators' copies).
    pub(package) const fn levels_add_scalar(self: &Self) bool {
        let build = cf::close(self.features);
        let names: [str; 9] = ["popcnt", "lzcnt", "bmi1", "bmi2", "movbe", "fma", "lse", "rcpc", "cssc"];
        for k in 0..self.simd_levels.len() {
            for nm in names {
                let f = cf::find(nm, self.arch);
                if f >= 0 && cf::row(f as usize).arch == self.arch && cf::has(self.simd_levels[k], f as usize) && !cf::has(
                    build,
                    f as usize,
                ) {
                    return true;
                }
            }
        }
        return false;
    }

    fn simd_levels_compute(self: &mut Self, target: i32) {
        self.simd_levels.clear();
        self.simd_hwcap.clear();
        if cf::is_empty(self.features) || self.simd_dispatch.as_str() == "off" {
            return;
        }
        // The target's run-time levels (`Target.run_time`: arm64 Linux's LSE and RCPC, then CSSC), each
        // the build's features beyond: one the build has already is no level.
        if let Some(r) = tgt::target_of(target, self.arch) {
            if r.run_time.len() != 0 {
                let mut q: usize = 0;
                for lv in r.run_time.split(";") {
                    let mut s = self.features;
                    let mut err = String::new();
                    if cf::apply(lv, target, self.arch, false, &mut s, &mut err) && !cf::contains(
                        cf::close(self.features),
                        s,
                    ) {
                        self.simd_levels.push(cf::close(s));
                        self.simd_hwcap.push(r.run_time_hwcap[2 * q]);
                        self.simd_hwcap.push(r.run_time_hwcap[2 * q + 1]);
                    }
                    q += 1;
                }
                return;
            }
        }
        if !tgt::isa(self.arch).levels {
            return;
        }
        let spec = if self.simd_dispatch.len() == 0 {
            "x86-64-v2,x86-64-v3,x86-64-v4+"
        } else {
            self.simd_dispatch.as_str()
        };
        let build = cf::close(self.features);
        let mut at: usize = 0;
        while at <= spec.len() {
            let mut end = at;
            while end < spec.len() && spec[end] != b',' {
                end += 1;
            }
            let mut s = self.features;
            let mut err = String::new();
            if cf::level(spec.slice(at, end), 0, true, &mut s, &mut err) {
                s = cf::close(s);
                let mut dup = cf::contains(build, s);
                for i in 0..self.simd_levels.len() {
                    dup = dup || cf::contains(self.simd_levels[i], s) && cf::contains(s, self.simd_levels[i]);
                }
                if !dup {
                    let mut k = self.simd_levels.len();
                    self.simd_levels.push(s);
                    while k > 0 && cf::count(self.simd_levels[k - 1]) > cf::count(s) {
                        self.simd_levels.set(k, self.simd_levels[k - 1]);
                        k -= 1;
                    }
                    self.simd_levels.set(k, s);
                }
            }
            at = end + 1;
        }
    }

    // Whether the std directory `std_dir` names is missing (empty names none): reported once, here,
    // instead of as one failed import per module that needs it.
    fn std_missing(self: &mut Self, std_dir: str) bool {
        if std_dir.len() == 0 || dutil::is_dir(std_dir) {
            return false;
        }
        unsafe stdio::fprintf(
            stdio::stderr(),
            "error: cannot find the standard library: '%.*s' is not a directory\n  = note: std is looked up beside the compiler and in its two parent directories; SC_STD_DIR names another one\n".ptr() as *const char,
            std_dir.len() as i32,
            std_dir.ptr(),
        );
        self.ok = false;
        return true;
    }

    fn load_prelude(self: &mut Self, std_dir: str, target: i32, user_vectors: bool) {
        self.simd_levels_compute(target);
        if self.std_missing(std_dir) || !self.load_prelude_files(std_dir, target) {
            return;
        }
        self.load_backend(std_dir, target, user_vectors);
        self.add_build_module(target);
    }

    // Load every top-level std file under `std_dir` as a prelude module; false when there is no
    // std directory to read.
    fn load_prelude_files(self: &mut Self, std_dir: str, target: i32) bool {
        if std_dir.len() == 0 {
            return false;
        }
        let opened = fs::read_dir(std_dir);
        if opened.is_err() {
            return false;
        }
        let mut d = opened.unwrap();
        let mut names = Vector::<String>::new();
        // Bounded by the entries of the directory; a read error ends the listing, as the end does.
        while let Some(Ok(e)) = d.next() {
            if e.name.len() < 5 || !e.name.ends_with(".spc") {
                continue;
            }
            // Skip subdirectories named "*.spc" straight from the listing's kind; only an unknown kind
            // needs a stat.
            let dir = if let Some(k) = e.kind {
                k == fs::FileKind::Dir
            } else {
                dutil::is_dir(join2(std_dir, e.name).as_str())
            };
            if !dir {
                names.push(String::from_str(e.name));
            }
        }
        // Sort by name (small: the std/ file list), byte-lexicographic with a length tiebreak (equivalent to
        // strcmp over these NUL-free views).
        names.sort();
        // Dedup: a std file is already loaded iff some already-loaded module has the SAME basename AND is the
        // same physical file (dev+ino). The basename pre-filter (a plain string compare, no syscall) keeps this
        // O(std files) even for huge projects (user modules almost never share a std/ basename, so we stat-
        // confirm only the rare collisions), and inode identity is exact + realpath-free (no getdirentries). The
        // __std:: modules appended below have distinct names and never match, so scanning only the initial m0 is
        // sufficient.
        let m0 = self.modules.len();
        // With parallel loading every file parses in one wave, then each takes its id in name order.
        let par = unsafe G_LOAD_JOBS != 1 && self.overlay_files.len() == 0 && !files_set();
        let mut us = PUnits {};
        let mut rpaths = Vector::<String>::new(); // the parallel roots' module paths
        for k in 0..names.len() {
            let file = join2(std_dir, &names[k]);
            let mut dup = false;
            for i2 in 0..m0 {
                if basename_of(&self.modules[i2].file) != names[k].as_str() {
                    continue;
                }
                if dutil::same_file(&file, &self.modules[i2].file) {
                    self.modules[i2].prelude = true;
                    dup = true;
                    break;
                }
            }
            if !dup {
                let stem = stem_of(&names[k]);
                let mut modpath = String::from_str("__std::");
                modpath.push_str(&stem);
                // An earlier prelude file's import loaded it already, under this path.
                let ex = self.find(&modpath);
                if ex >= 0 {
                    self.modules[ex as usize].prelude = true;
                    continue;
                }
                if par {
                    us.push(&modpath, &file, false);
                    rpaths.push(modpath);
                } else {
                    let id = self.load_module(&modpath, &file, self.bootstrap, target);
                    if id >= 0 {
                        self.modules[id as usize].prelude = true;
                    }
                }
            }
        }
        let roots = us.units.len();
        if roots != 0 {
            self.par_discover(&mut us, self.bootstrap, target);
        }
        for k in 0..roots {
            // An earlier root's import replayed this root already, and took its unit.
            let mut id = self.find(&rpaths[k]);
            if id < 0 {
                id = self.par_replay(&mut us, k, self.bootstrap, target);
            }
            if id >= 0 {
                self.modules[id as usize].prelude = true;
            }
        }
        return true;
    }

    /// The vector backend file of the instruction set, when std has one, the build has a feature and a
    /// module names a vector (`Ast.names_vectors`, or `user_vectors`; std's own simd.spc aside): its
    /// `@simd_impl` entries are what the lowering planner calls. A program without vectors loads none,
    /// so it pays nothing for it.
    pub(package) fn load_backend(self: &mut Self, std_dir: str, target: i32, user_vectors: bool) {
        if std_dir.len() == 0 {
            return;
        }
        // The runtime the emitted code calls (traps, allocation tracking, the stack-overflow report).
        let rf = join2(std_dir, "rt/base.spc");
        if self.rt_module < 0 && dutil::file_mtime(&rf) != 0 {
            self.rt_module = self.load_module("std::rt::base", &rf, self.bootstrap, target);
        }
        // The runner the generated `main` of a test build calls (`sc_test_main`).
        let tf = join2(std_dir, "rt/test.spc");
        if self.test_build && self.rt_test < 0 && dutil::file_mtime(&tf) != 0 {
            self.rt_test = self.load_module("std::rt::test", &tf, self.bootstrap, target);
        }
        // The writer of a `-fblock-counts` build's counts, which its `main` hands to `atexit`.
        let kf = join2(std_dir, "rt/counts.spc");
        if (self.cg_on & bman::CG_BLOCK_COUNTS) != 0 && self.rt_counts < 0 && dutil::file_mtime(&kf) != 0 {
            self.rt_counts = self.load_module("std::rt::counts", &kf, self.bootstrap, target);
        }
        // The verifier of a `-fbranch-hint-check` build's hints, which its `main` hands to `atexit`.
        let bhf = join2(std_dir, "rt/branch_hints.spc");
        if (self.cg_on & bman::CG_BRANCH_HINTS) != 0 && self.rt_branch_hints < 0 && dutil::file_mtime(&bhf) != 0 {
            self.rt_branch_hints = self.load_module("std::rt::branch_hints", &bhf, self.bootstrap, target);
        }
        // The statistical CPU sampler of a `-fsample-profile` build (`__sc_sp_init` / `__sc_sp_dump`).
        let spf = join2(std_dir, "rt/sampler.spc");
        if (self.cg_on & bman::CG_SAMPLE_PROFILE) != 0 && self.rt_sampler < 0 && dutil::file_mtime(&spf) != 0 {
            self.rt_sampler = self.load_module("std::rt::sampler", &spf, self.bootstrap, target);
        }
        // The 128-bit routines the native code calls, where only the C toolchain's archives hold them.
        let bf0 = join2(std_dir, "rt/builtins.spc");
        if !tgt::os(target).darwin && self.rt_builtins < 0 && dutil::file_mtime(&bf0) != 0 {
            self.rt_builtins = self.load_module("std::rt::builtins", &bf0, self.bootstrap, target);
        }
        // wasm has no system C library: these implement the subset the program uses, over WASI.
        if tgt::os(target).own_libc && self.rt_libc < 0 {
            let cf = join2(std_dir, "rt/libc.spc");
            let mf = join2(std_dir, "rt/libm.spc");
            if dutil::file_mtime(&cf) != 0 && dutil::file_mtime(&mf) != 0 {
                self.rt_libc = self.load_module("std::rt::libc", &cf, self.bootstrap, target);
                self.rt_libm = self.load_module("std::rt::libm", &mf, self.bootstrap, target);
            }
        }
        let vectors = user_vectors || self.names_vectors();
        // The traps the native backends' vector code calls.
        let lf = join2(std_dir, "rt/lanes.spc");
        if vectors && self.rt_lanes < 0 && dutil::file_mtime(&lf) != 0 {
            self.rt_lanes = self.load_module("std::rt::lanes", &lf, self.bootstrap, target);
        }
        let bn = tgt::isa(self.arch).simd_backend;
        if bn.len() != 0 && !cf::is_empty(self.features) && vectors {
            let bf = join2(std_dir, format("simd/backend/{}.spc", bn).as_str());
            if dutil::file_mtime(&bf) != 0 {
                let id = self.load_module(format("std::simd::backend::{}", bn).as_str(), &bf, self.bootstrap, target);
                if id >= 0 {
                    self.modules[id as usize].backend = true;
                }
            }
            let ef = join2(std_dir, format("simd/backend/{}_ext.spc", bn).as_str());
            if dutil::file_mtime(&ef) != 0 {
                let eid = self.load_module(
                    format("std::simd::backend::{}_ext", bn).as_str(),
                    &ef,
                    self.bootstrap,
                    target,
                );
                if eid >= 0 {
                    self.modules[eid as usize].backend = true;
                }
            }
            // The run-time choice of the copies reads the CPU detector (`sc_cpu_words`); a target's own
            // run-time level the kernel's HWCAP bits (`Target.run_time_hwcap`).
            let hwcap = switch tgt::target_of(target, self.arch) {
                Some(r) => r.run_time_hwcap[0] != 0,
                None => false,
            };
            if self.simd_levels.len() != 0 && !hwcap {
                let cf9 = join2(dirname_of(std_dir), "ffi/sc_cpu.spc");
                if dutil::file_mtime(&cf9) != 0 {
                    let _ = self.load_module("sc_cpu", &cf9, self.bootstrap, target);
                }
            }
        }
    }

    /// Recompute `has_gen_syntax` across all loaded modules (after prelude restore or LSP reparse).
    pub(package) const fn refresh_gen_syntax(self: &mut Self) {
        let mut any = false;
        for m in 0..self.modules.len() {
            if self.modules[m].has_ast && self.modules[m].ast.get_ref().has_gen_syntax {
                any = true;
                break;
            }
        }
        self.has_gen_syntax = any;
    }

    /// True if any loaded module uses generative struct or struct-literal `inline for` syntax.
    @always_inline
    pub(package) const fn has_generative_structs(self: &Self) bool {
        return self.has_gen_syntax;
    }

    /// Synthesized concrete `TYPE_STRUCT` for concrete generative `TYPE_INSTANCE` `t`, or `TYPE_NONE`.
    @always_inline
    pub(package) fn gen_ty_of(self: &Self, t: TypeId) TypeId {
        if !self.has_gen_syntax {
            return TYPE_NONE;
        }
        return self.gen_ty_of_slow(t);
    }

    fn gen_ty_of_slow(self: &Self, t: TypeId) TypeId {
        if self.gen_ty_map.len() == 0 {
            return TYPE_NONE;
        }
        return switch self.gen_ty_map.get(&t) {
            Some(v) => *v,
            None => TYPE_NONE,
        };
    }

    /// Hash key for `(ext_mod, ext_fn, inst_ty)` in `gen_fn_idx`.
    const fn gen_fn_key(ext_mod: ModuleId, ext_fn: NodeId, inst_ty: TypeId) u64 {
        let mut h = (ext_mod as u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ (ext_fn as u64).wrapping_mul(
            0xBF58476D1CE4E5B9u64,
        );
        h = (h ^ h >> 30).wrapping_mul(0x94D049BB133111EBu64) ^ inst_ty as u64;
        return h ^ h >> 31;
    }

    /// Record synthesized concrete method `synth` for `(ext_mod, ext_fn, inst_ty)`.
    pub(package) fn gen_fn_put(self: &mut Self, ext_mod: ModuleId, ext_fn: NodeId, inst_ty: TypeId, synth: DefId) {
        let idx = self.gen_fn_map.len() as u32;
        self.gen_fn_map.push(GenFnEntry { ext_mod: ext_mod, ext_fn: ext_fn, inst_ty: inst_ty, synth: synth });
        let k = Package::gen_fn_key(ext_mod, ext_fn, inst_ty);
        if !self.gen_fn_idx.contains_key(&k) {
            self.gen_fn_idx.insert(k, idx);
        }
    }

    /// Synthesized concrete method for `(ext_mod, ext_fn, inst_ty)`, or `NODE_NONE`.
    @always_inline
    pub(package) fn gen_fn_of(self: &Self, ext_mod: ModuleId, ext_fn: NodeId, inst_ty: TypeId) DefId {
        if !self.has_gen_syntax {
            return DefId { module: 0, node: NODE_NONE };
        }
        return self.gen_fn_of_slow(ext_mod, ext_fn, inst_ty);
    }

    fn gen_fn_of_slow(self: &Self, ext_mod: ModuleId, ext_fn: NodeId, inst_ty: TypeId) DefId {
        if self.gen_fn_map.len() == 0 {
            return DefId { module: 0, node: NODE_NONE };
        }
        let k = Package::gen_fn_key(ext_mod, ext_fn, inst_ty);
        if let Some(i0) = self.gen_fn_idx.get(&k) {
            let e = *self.gen_fn_map.at((*i0) as usize);
            if e.ext_mod == ext_mod && e.ext_fn == ext_fn && e.inst_ty == inst_ty {
                return e.synth;
            }
        }
        for i in 0..self.gen_fn_map.len() {
            let e = *self.gen_fn_map.at(i);
            if e.ext_mod == ext_mod && e.ext_fn == ext_fn && e.inst_ty == inst_ty {
                return e.synth;
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    /// True when `(m, ext_node)` is an abstract `extend` block targeting a generative struct.
    @always_inline
    pub(package) fn is_gen_tmpl_ext(self: &Self, m: ModuleId, ext_node: NodeId) bool {
        if !self.has_gen_syntax {
            return false;
        }
        return self.is_gen_tmpl_ext_slow(m, ext_node);
    }

    fn is_gen_tmpl_ext_slow(self: &Self, m: ModuleId, ext_node: NodeId) bool {
        if self.gen_tmpl_exts.len() != 0 && self.gen_tmpl_exts.contains(&(m as u64 << 32 | ext_node as u64)) {
            return true;
        }
        if m as usize >= self.modules.len() || !self.modules[m as usize].has_ast {
            return false;
        }
        let a = self.modules[m as usize].ast.get_ref();
        if a.at_const(ext_node).kind != NodeKind::NODE_EXTEND {
            return false;
        }
        if a.ext_extend(ext_node).is_generative {
            return true;
        }
        let tgt = a.ext(ext_node).extend_def.target_type;
        let td = a.resolution_def(tgt);
        if td.node == NODE_NONE || td.module as usize >= self.modules.len() || !self.modules[td.module as usize].has_ast {
            return false;
        }
        let ta = self.modules[td.module as usize].ast.get_ref();
        return ta.at_const(td.node).kind == NodeKind::NODE_STRUCT && ta.ext_agg(td.node).is_generative;
    }

    /// True when `(m, node)` is a synthesized concrete struct or `extend` block from generative desugaring.
    @always_inline
    pub(package) fn is_gen_synth(self: &Self, m: ModuleId, node: NodeId) bool {
        if !self.has_gen_syntax {
            return false;
        }
        return self.is_gen_synth_slow(m, node);
    }

    fn is_gen_synth_slow(self: &Self, m: ModuleId, node: NodeId) bool {
        return self.gen_synth_items.len() != 0 && self.gen_synth_items.contains(&(m as u64 << 32 | node as u64));
    }

    /// Recognizes `std::collections::soa` container declarations (`PKG_STD` only); zero-cost when
    /// no generative syntax is loaded.
    @always_inline
    pub(package) fn soa_kind(self: &Self, dm: ModuleId, dn: NodeId) u8 {
        if !self.has_gen_syntax {
            return SOA_NONE;
        }
        return self.soa_kind_slow(dm, dn);
    }

    fn soa_kind_slow(self: &Self, dm: ModuleId, dn: NodeId) u8 {
        if dn == NODE_NONE || dm as usize >= self.modules.len() {
            return SOA_NONE;
        }
        let mo = self.modules.at(dm as usize);
        if mo.pkg != PKG_STD || !mo.has_ast || mo.path.as_str() != "std::collections::soa" {
            return SOA_NONE;
        }
        let a = mo.ast.get_ref();
        if a.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return SOA_NONE;
        }
        let nm = a.ext_name(dn);
        if nm == NODE_NONE {
            return SOA_NONE;
        }
        let sp = a.at_const(nm).as_data.name.text;
        let s = self.source_of(dm as usize).slice(sp.start as usize, sp.end as usize);
        if s == "SoA" {
            return SOA_DYN;
        }
        if s == "SoASlice" {
            return SOA_SLICE;
        }
        if s == "SoASliceMut" {
            return SOA_SLICE_MUT;
        }
        if s == "SoAArray" {
            return SOA_ARRAY;
        }
        if s == "AoSoA" {
            return SOA_AOSOA;
        }
        return SOA_NONE;
    }

    /// ModuleId of `std::collections::soa` when loaded, else `0xFFFF`.
    pub(package) const fn soa_mod(self: &Self) ModuleId {
        if !self.has_gen_syntax {
            return 0xFFFF;
        }
        for m in 0..self.modules.len() {
            let mo = self.modules.at(m);
            if mo.pkg == PKG_STD && mo.has_ast && mo.path.as_str() == "std::collections::soa" {
                return m as ModuleId;
            }
        }
        return 0xFFFF;
    }

    /// Resolves a top-level helper function in `std::collections::soa` by name, or `NODE_NONE`.
    pub(package) fn soa_helper(self: &Self, helper_name: str) DefId {
        let sm = self.soa_mod();
        if sm == 0xFFFF {
            return DefId { module: 0, node: NODE_NONE };
        }
        let mo = self.modules.at(sm as usize);
        let a = mo.ast.get_ref();
        let src = self.source_of(sm as usize);
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let it = a.list(items)[i as usize];
            if a.at_const(it).kind == NodeKind::NODE_FUNCTION {
                let nm = a.ext_name(it);
                if nm != NODE_NONE {
                    let sp = a.at_const(nm).as_data.name.text;
                    if src.slice(sp.start as usize, sp.end as usize) == helper_name {
                        return DefId { module: sm, node: it };
                    }
                }
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }
}
