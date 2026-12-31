// Package construction, module loading, and cross-stage symbol/type/schedule storage.
// Loads the root module and transitive imports into per-module ASTs, auto-imports the std prelude,
// seeds nominal builtin decls, and serves package-wide lookup indices and import closures.
// After typechecking, propagates concrete generic instances to owner modules and computes emit order.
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

pub(package) const BT_COUNT_N: usize = BuiltinType::BT_COUNT as usize;

/// One loaded module: `::`-joined path (mangling/lookup key), file path, source buffer, and AST.
/// `ast` is held by value in an `UnsafeCell` for parallel stage mutation under the package lock;
/// `has_ast` records whether lexing and parsing succeeded.
@derive(Persist)
pub(package) struct Module {
    pub(package) path: String,
    pub(package) file: String,
    pub(package) source: String,
    pub(package) orig_src_len: u32, // pre-`gen_struct` length; `0xFFFFFFFF` if no synthetic suffix
    pub(package) src_id: u64,
    pub(package) tok_id: u64,
    pub(package) loc_tok_id: u64,
    pub(package) mtime: i64,
    pub(package) ast: UnsafeCell<Ast>, // becomes HIR in place after `hir::lower`
    pub(package) has_ast: bool,
    pub(package) prelude: bool,
    pub(package) backend: bool, // `std/simd/backend/<isa>.spc`; rendered apart, emits no own TU
    pub(package) pkg: u16, // `PKG_*` or `PKG_VENDOR + k` (`pub(package)` visibility root)
    pub(package) scope: String, // `pub(module)` visibility prefix; empty = whole package
    pub(package) implicit_index: bool,
}

extend Module {
    pub(package) const fn orig_source(self: &Self) str {
        if self.orig_src_len == 0xFFFFFFFF || self.orig_src_len as usize >= self.source.len() {
            return self.source.as_str();
        }
        return self.source.as_str().slice(0, self.orig_src_len as usize);
    }
}

pub(package) const PKG_STD: u16 = 0;
pub(package) const PKG_FFI: u16 = 1;
pub(package) const PKG_PROJECT: u16 = 2;
pub(package) const PKG_VENDOR: u16 = 3;

pub(package) const SOA_NONE: u8 = 0;
pub(package) const SOA_DYN: u8 = 1;
pub(package) const SOA_SLICE: u8 = 2;
pub(package) const SOA_SLICE_MUT: u8 = 3;
pub(package) const SOA_ARRAY: u8 = 4;
pub(package) const SOA_AOSOA: u8 = 5;

/// Asking-module sentinel for compiler-internal `lookup` calls: every exported item is visible.
pub(package) const FROM_ANY: u32 = 0xFFFFFFFF;

/// Per-module C-emitter sharding override (`--shard` / manifest), partitioning a module into
/// `tus` translation units or splitting monomorphized instances into `insts` shards.
pub(package) struct ShardRule {
    pub(package) module: String,
    pub(package) tus: u32,
    pub(package) insts: u32,
}

// Monotone item readiness states (`ItemSched.state`): writers release-store after semantic writes;
// readers acquire-load. Values 2 and 3 are unused.
pub(package) const IS_PARSED: u8 = 0;
pub(package) const IS_RESOLVED: u8 = 1;
pub(package) const IS_CHECKING: u8 = 4;
pub(package) const IS_CHECKED: u8 = 5;
pub(package) const IS_IR_READY: u8 = 6;

/// Package-wide item dependency graph, Tarjan SCC condensation, and monotone readiness table
/// (`state` in `IS_PARSED..IS_IR_READY`) driving parallel Mode C grouped-DAG compilation.
/// `pre_*` holds lexical/import pre-edges; `fin_*` holds resolved edges plus `dyn_edges` discovered
/// during checking; `cdep_*`/`citem_*` index the condensed component DAG.
pub(package) struct ItemSched {
    pub(package) key: Vector<u64>,
    pub(package) skey: Vector<u64>,
    pub(package) shp_off: Vector<u32>,
    pub(package) shp_edges: Vector<u32>,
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
    pub(package) ret_attr: Vector<u8>,
    pub(package) dyn_edges: UnsafeCell<Set<u64>>,
    pub(package) by_node: Vector<u32>,
    pub(package) by_node_key: Vector<u64>,
    pub(package) top_lo: Vector<u32>,
    pub(package) body_hi: Vector<u32>,
    pub(package) pin_hi: Vector<u32>,
    pub(package) pin_n: Vector<u32>,
    pub(package) bnames: Vector<u64>,
    pub(package) bmask: u64,
    pub(package) cdep_off: Vector<u32>,
    pub(package) cdep: Vector<u32>,
    pub(package) citem_off: Vector<u32>,
    pub(package) citem: Vector<u32>,
    pub(package) built: bool,
    pub(package) final_edges: bool,
    pub(package) finalized: bool,
    pub(package) build_ns: u64,
    pub(package) final_ns: u64,
    pub(package) hash_ns: u64,
}

extend ItemSched {
    pub(package) const fn retained(self: &Self) usize {
        return (self.key.capacity() + self.sig_hash.capacity()) * 8 + (self.pre_off.capacity() + self.pre_edges.capacity() + self.fin_off.capacity() + self.fin_edges.capacity() + self.comp.capacity() + self.by_node.capacity() + self.top_lo.capacity() + self.body_hi.capacity() + self.pin_hi.capacity() + self.pin_n.capacity() + self.bnames.capacity() * 2 + self.cdep_off.capacity() + self.cdep.capacity() + self.citem_off.capacity() + self.citem.capacity()) * 4 + self.state.capacity() + self.ret_attr.capacity() + self.dyn_edges.get_ref().len() * 16;
    }
}

/// Saved proof-driver state allowing incremental proof runs to resume across SCC components
/// (`next` indexes `comp`) while retaining the `irl::Keep` cache and accumulated diagnostics.
pub(package) struct ProveResume {
    pub(package) owner: u32,
    pub(package) keep: irl::Keep,
    pub(package) comp: Vector<u32>,
    pub(package) mods: Vector<bool>,
    pub(package) next: usize,
    pub(package) errs: errs::Errors,
}

/// Collected solver budget usage (`spent` Z3/SMT steps) and optimization/lemma hints for `--lint-proofs`.
pub(package) struct ProofLint {
    pub(package) spent: u64,
    pub(package) hints: Vector<ProofHint>,
}

/// Single proof-lint diagnostic hint (e.g. heavy quantifier or missing lemma call) on `module`/`item`.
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

/// Root compilation unit owning all loaded `Module`s, the shared `TypePool` (`tt`), target/profile
/// settings, package symbol index (`index`), coroutine/cancellation reachability tables, item
/// scheduler (`sched`), C-header metadata, and generative-struct expansion maps.
/// One observed concrete specialization of a generic interface method dispatched through `dyn`.
/// Collected whole-package in `InstGraph`, canonically sorted and frozen before TU cache check and emission.
pub(package) struct DynGenSlot {
    pub(package) iface_ty: TypeId,
    pub(package) iface_stem: String,
    pub(package) method: DefId,
    pub(package) targs: [TypeId; 8],
    pub(package) ntargs: u8,
    pub(package) suffix: String,
}

/// `wl_*` and `UnsafeCell` fields coordinate concurrent worker reads/writes during parallel passes.
pub(package) struct Package {
    pub(package) modules: Vector<Module>,
    pub(package) mod_index: Map<u64, u32>,
    pub(package) mod_chain: Vector<u32>,
    pub(package) arch: i32,
    pub(package) features: cf::CpuFeatureSet,
    pub(package) simd_width: u32,
    pub(package) simd_dispatch: String,
    pub(package) simd_levels: Vector<cf::CpuFeatureSet>,
    pub(package) simd_hwcap: Vector<u64>,
    pub(package) fn_union: cf::CpuFeatureSet,
    pub(package) simd_table: Vector<cf::SimdEntry>,
    pub(package) pic: bool,
    pub(package) build_cfg: u32,
    pub(package) opt: i32,
    pub(package) debug_info: bool,
    pub(package) cg_on: u64,
    pub(package) cg_off: u64,
    pub(package) cg: u64,
    pub(package) sysroot: String,
    pub(package) test_build: bool,
    pub(package) profile: String,
    pub(package) profiles: Vector<String>,
    pub(package) build_module: i32,
    pub(package) build_target: i32,
    pub(package) rt_module: i32,
    pub(package) rt_test: i32,
    pub(package) rt_counts: i32,
    pub(package) rt_branch_hints: i32,
    pub(package) rt_sampler: i32,
    pub(package) rt_libc: i32,
    pub(package) rt_libc_threads: i32,
    pub(package) rt_builtins: i32,
    pub(package) rt_libm: i32,
    pub(package) rt_lanes: i32,
    pub(package) lazy_std: bool,
    pub(package) full_std_mask: Vector<bool>,
    pub(package) root: i32,
    pub(package) root_module: u32,
    pub(package) bootstrap: bool,
    pub(package) root_dir: String,
    pub(package) gen_root: String,
    pub(package) prove_dir: String,
    pub(package) obj_dir: String,
    pub(package) stamp_mod: i32,
    pub(package) stamp_hash: u64,
    pub(package) unit_files: u64,
    pub(package) std_root: String,
    pub(package) std_internals: bool,
    pub(package) lib_build: bool,
    pub(package) lib_exports_c: bool,
    pub(package) syntax_released: bool,
    pub(package) vendors: Vector<String>,
    pub(package) vendor_std: Vector<bool>,
    pub(package) no_trusted_code: Vector<String>,
    pub(package) forbid_capabilities: Vector<String>,
    pub(package) alt_root: String,
    pub(package) ok: bool,
    pub(package) load_errors: Vector<LoadError>,
    pub(package) core_module: ModuleId,
    pub(package) core_seeded: bool,
    pub(package) builtin_decls: [NodeId; BT_COUNT_N],
    pub(package) method_used: Vector<Vector<bool>>,
    pub(package) co_state: u8,
    pub(package) co_spans: Vector<Vector<u64>>,
    pub(package) co_inst: Vector<Vector<u64>>,
    pub(package) co_fnv: Vector<u64>,
    pub(package) cancel_state: u8,
    pub(package) cancel_marks: Vector<Set<u64>>,
    pub(package) cancel_fnv: bool,
    pub(package) cancel_fnv_mask: u64,
    pub(package) cancel_used: bool,
    pub(package) always_methods: Set<u64>,
    pub(package) dyn_gslots: Vector<DynGenSlot>,
    pub(package) dyn_gdigest: u64,
    pub(package) cir: *mut void,
    pub(package) wl_on: bool,
    pub(package) wl_eng: UnsafeCell<usize>,
    pub(package) wl_got: UnsafeCell<Vector<u32>>,
    pub(package) wl_slot_tok: Vector<atm::Atomic<usize>>,
    pub(package) wl_slot_mid: UnsafeCell<Vector<i64>>,
    pub(package) inl_store: *const void,
    pub(package) cap_store: *const void,
    pub(package) ce_reads: UnsafeCell<Vector<u64>>,
    pub(package) ce_breads: UnsafeCell<Vector<u64>>,
    pub(package) ce_vals: UnsafeCell<Vector<u64>>,
    pub(package) prove_fd: Map<u64, u64>,
    pub(package) xscoped: Set<u64>,
    pub(package) extern_ints: Map<u64, i64>,
    pub(package) extern_objs: Map<u64, String>,
    pub(package) c_fns: Set<u64>,
    pub(package) opaque_cls: Map<u64, u8>,
    pub(package) c_shaped: Set<u64>,
    pub(package) c_reads: Vector<u64>,
    pub(package) opaque_lay: Map<u64, String>,
    pub(package) header_files: Vector<String>,
    pub(package) lines: Vector<Vector<u32>>,
    pub(package) native: bool,
    pub(package) lir_opt: bool,
    pub(package) opt_report: String,
    pub(package) layout_report: String,
    pub(package) dts_out: String,
    pub(package) opt_rep: *const optr::Report,
    pub(package) jobs: u32,
    pub(package) sched: ItemSched,
    pub(package) shard_rules: Vector<ShardRule>,
    pub(package) tt: Box<UnsafeCell<TypePool>>,
    pub(package) pub_map: Vector<Vector<TypeId>>,
    pub(package) publications: u32,
    pub(package) tt_class: Vector<u8>,
    pub(package) mod_refs: Vector<u64>,
    pub(package) mod_refs_w: usize,
    pub(package) mod_refs_ready: bool,
    index: UnsafeCell<PkgIndex>,
    clo_lists: UnsafeCell<Vector<Vector<ModuleId>>>,
    clo_built: UnsafeCell<Vector<bool>>,
    pub(package) tok_scratch: Vector<tok::Token>,
    pub(package) dir_cache: DirCache,
    spec: PUnits,
    pub(package) lint_warnings: u32,
    pub(package) lint_set: Vector<bool>,
    pub(package) lint_pub: bool,
    pub(package) lint_proofs: bool,
    pub(package) lint_docs: bool,
    pub(package) proof_lint: ProofLint,
    pub(package) proof_only: Vector<u32>,
    pub(package) proof_cap: u64,
    pub(package) prove_steps: u32,
    pub(package) lir_out: *mut String,
    pub(package) keep_bodies: bool,
    pub(package) overlay_files: Vector<String>,
    pub(package) overlay_texts: Vector<String>,
    pub(package) icost_on: bool,
    pub(package) icost_tc: Vector<u64>,
    pub(package) icost_rs: UnsafeCell<Vector<u64>>,
    pub(package) icost_bc: Vector<u64>,
    pub(package) icost_lw: Vector<u64>,
    pub(package) icost_mod: Vector<u64>,
    pub(package) ctfe_edges: UnsafeCell<Vector<u64>>,
    pub(package) body_hold: Vector<bool>,
    pub(package) def_refs: Vector<Vector<RefEdge>>,
    pub(package) item_edges: Vector<Vector<RefEdge>>,
    pub(package) src_released: Vector<bool>,
    pub(package) src_cache: UnsafeCell<SourceCache>,
    pub(package) lsp_packed: bool,
    pub(package) bc_pending: Vector<bool>,
    pub(package) prove_owed: Vector<bool>,
    pub(package) prove_resume: ProveResume,
    pub(package) prove_cache: irl::Keep,
    pub(package) recur: recur::Summaries,
    pub(package) reach_scans: Vector<ReachScan>,
    pub(package) reach_scanned: bool,
    pub(package) reach_stale: bool,
    pub(package) reach_key: u64,
    pub(package) ce_steps: u32,
    pub(package) ce_mem: u64,
    pub(package) carry: PreludeCarry,
    pub(package) has_gen_syntax: bool,
    pub(package) gen_ty_map: Map<TypeId, TypeId>,
    pub(package) gen_fn_map: Vector<GenFnEntry>,
    pub(package) gen_fn_idx: Map<u64, u32>,
    pub(package) gen_tmpl_exts: Set<u64>,
    pub(package) gen_synth_items: Set<u64>,
}

/// Transient per-request cache of lazily re-read closed-module sources (`Package::source_of`).
/// Boxed strings keep stable addresses across append-only reads and drop via `clear_src_cache`.
pub(package) struct SourceCache {
    pub(package) mods: Vector<u32>,
    pub(package) texts: Vector<Box<String>>,
}

/// Mapping from a generative template method `(ext_mod, ext_fn)` and concrete instance type
/// `inst_ty` to its synthesized monomorphized `synth` declaration.
@derive(Copy)
pub(package) struct GenFnEntry {
    pub(package) ext_mod: ModuleId,
    pub(package) ext_fn: NodeId,
    pub(package) inst_ty: TypeId,
    pub(package) synth: DefId,
}

/// Prelude-stage item schedule and proof-key metadata carried into stage 2 (`driver::emit::check_prelude`).
/// `items == 0` marks a single-stage pipeline with no prechecked prelude.
@derive(Persist)
pub(package) struct PreludeCarry {
    pub(package) items: u32,
    pub(package) keep: bool,
    pub(package) rs_edges: Vector<u64>,
    pub(package) tc_edges: Vector<u64>,
    pub(package) state: Vector<u8>,
    pub(package) ret_attr: Vector<u8>,
    pub(package) dyn_edges: Set<u64>,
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
extend GenFnEntry as PlainPersist {}
extend ItemSched as Persist {}
extend DynGenSlot as Persist {
    pub fn save(self: &Self, w: &mut Writer) {
        self.iface_ty.save(w);
        self.iface_stem.save(w);
        self.method.save(w);
        for i in 0..8 {
            self.targs[i].save(w);
        }
        self.ntargs.save(w);
        self.suffix.save(w);
    }

    pub fn load(self: &mut Self, r: &mut Reader) {
        self.iface_ty.load(r);
        self.iface_stem.load(r);
        self.method.load(r);
        for i in 0..8 {
            self.targs[i].load(r);
        }
        self.ntargs.load(r);
        self.suffix.load(r);
    }
}
extend DirCache as Persist {}

/// Cross-item reference edge (`key` packs target `DefId` or symbol hash; `owner` holds item id
/// with bit 31 `REF_BODY_EDGE` for body-only edges or `REF_MODULE_WIDE` for module-level edges).
pub(package) struct RefEdge {
    pub(package) key: u64,
    pub(package) owner: u32,
}

pub(package) const REF_MODULE_WIDE: u32 = 0x7FFFFFFF;
pub(package) const REF_BODY_EDGE: u32 = 0x80000000;

/// Hash-chained directory listing cache avoiding redundant `readdir` syscalls while resolving imports.
pub(package) struct DirCache {
    pub(package) dirs: Vector<String>,
    pub(package) entries: Vector<Vector<String>>,
    pub(package) state: Vector<u8>,
    pub(package) heads: Map<u64, u32>,
    pub(package) next: Vector<u32>,
}

/// Output of single-file lex+parse (`parse_source`), returning the recycled `tokens` buffer on both paths.
pub(package) struct ParseResult {
    pub(package) ast: Ast,
    pub(package) ok: bool,
    pub(package) tokens: Vector<tok::Token>,
    pub(package) tok_id: u64,
    pub(package) loc_tok_id: u64,
}

/// Resolved module-level item lookup result (`node == NODE_NONE` on miss).
pub(package) struct LookupHit {
    pub(package) node: NodeId,
    pub(package) mid: ModuleId,
}

pub(package) type ItemId = u32;
pub(package) const ITEM_NONE: ItemId = 0xFFFFFFFF;
pub(package) const CE_SITE_NONE: u32 = 0xFFFF;

pub(package) type SymbolId = u32;
pub(package) const SYM_NONE: SymbolId = 0xFFFFFFFF;

/// Kind tag for indexed top-level and member items stored in `PkgIndex.items`.
pub(package) enum ItemKind {
    IK_FUNCTION,
    IK_STRUCT,
    IK_ENUM,
    IK_TYPE_ALIAS,
    IK_INTERFACE,
    IK_CONST,
    IK_EXTEND,
    IK_METHOD,
    IK_ASSOC_CONST,
}

/// Fixed 28-byte index record for one package item (`owner == ITEM_NONE` for top-level items;
/// `start..start+len` slices the module source span). Enforced by `static_assert(sizeof(ItemMeta) == 28)`.
pub(package) struct ItemMeta {
    pub(package) node: NodeId,
    pub(package) owner: ItemId,
    pub(package) name: SymbolId,
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) module: ModuleId,
    pub(package) kind: u8,
    pub(package) vis: u8,
    pub(package) is_type: bool,
}

static_assert(sizeof(ItemMeta) == 28, "ItemMeta must stay 28 bytes");

/// Interned symbol table mapping distinct identifier strings to dense `SymbolId`s via hash chains.
pub(package) struct SymTab {
    pub(package) names: Vector<String>,
    pub(package) index: Map<u64, u32>,
    pub(package) chain: Vector<u32>,
}

// Persist `SymTab` without its rebuildable hash index and collision chains.
extend SymTab as Persist {
    fn save(self: &SymTab, w: &mut Writer) {
        self.names.save(w);
    }

    fn load(self: &mut SymTab, r: &mut Reader) {
        self.names.load(r);
        self.index = Map::<u64, u32>::new();
        self.chain = Vector::<u32>::with_capacity(self.names.len());
        if !r.ok {
            return;
        }
        for id in 0..self.names.len() {
            let h = fnv(self.names.at(id).as_str());
            let prev = switch self.index.get(&h) {
                Some(v) => *v,
                None => SYM_NONE,
            };
            self.chain.push(prev);
            self.index.insert(h, id as u32);
        }
    }
}

/// Compact function signature slice into `PkgIndex.sig_types` (`start`, param count `np`, return count `nr`).
pub(package) struct ItemSig {
    pub(package) start: u32,
    pub(package) np: u16,
    pub(package) nr: u16,
    pub(package) generic: bool,
}

/// Runtime/std helper entry points resolved lazily for concurrency sugar (`launch`, `select`,
/// `parallel for`, cancellation probes, and disjoint buffer helpers).
pub(package) enum SugarItem {
    SI_SUBMIT,
    SI_PAR_RANGE,
    SI_SEL_NEW,
    SI_SEL_ARM_RECV,
    SI_SEL_ARM_SEND,
    SI_SEL_WAIT,
    SI_SEL_WAIT_TIMEOUT,
    SI_SEL_POLL,
    SI_SEL_WON,
    SI_SEL_RECV,
    SI_SEL_SEND,
    SI_CANCEL_PROBE,
    SI_CANCEL_LBEGIN,
    SI_CANCEL_LEND,
    SI_CANCEL_MENTER,
    SI_CANCEL_MEXIT,
    SI_DISJOINT_WRITE,
    SI_DISJOINT_PTR_AT,
    SI_DISTINCT_AT,
    SI_DISJOINT_RANGE_AT,
    SI_COUNT,
}

const SI_COUNT_N: usize = SugarItem::SI_COUNT as usize;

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

/// Persisted package-wide name index, import/glob adjacency lists, module SCC table, prelude
/// lookup caches (`pl_*`), and extracted function signatures (`sigs`/`sig_types`).
@derive(Persist)
pub(package) struct PkgIndex {
    pub(package) syms: SymTab,
    pub(package) items: Vector<ItemMeta>,
    pub(package) mod_items: Vector<u32>,
    pub(package) name_maps: Vector<Map<u64, u32>>,
    pub(package) globs: Vector<ModuleId>,
    pub(package) mod_globs: Vector<u32>,
    pub(package) imports: Vector<ModuleId>,
    pub(package) mod_imports: Vector<u32>,
    pub(package) scc_of: Vector<u32>,
    pub(package) sugar_items: Vector<LookupHit>,
    pub(package) pl_map: Map<u64, u64>,
    pub(package) pl_names: Set<SymbolId>,
    pub(package) variant_names: Set<SymbolId>,
    pub(package) pl_stems: Set<SymbolId>,
    pub(package) shadow: Set<SymbolId>,
    pub(package) pl_dep: Vector<bool>,
    pub(package) sigs: Vector<ItemSig>,
    pub(package) sig_types: Vector<TypeId>,
    pub(package) sig_of: Map<u64, u32>,
    pub(package) sigs_built: bool,
    pub(package) built_mods: u32,
    pub(package) variants: Map<u64, u64>,
    pub(package) exts: Vector<NodeId>,
    pub(package) mod_exts: Vector<u32>,
    pub(package) confs: Vector<u64>,
    pub(package) conf_of: Map<u64, u64>,
}

extend SymTab {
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
        self.chain.push(head);
        self.index.insert(h, id);
        return id;
    }
}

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

const CO_NONE: u32 = 0xFFFFFFFFu32;
const CO_ESC: u32 = 0xFFFFFFFEu32;
const CO_NO_SITE: u64 = 0xFFFFFFFFFFFFFFFFu64;

const fn fn_name<'s>(a: &Ast, src: str<'s>, n: NodeId) str<'s> {
    let sp = a.at_const(a.ext_name(n)).as_data.name.text;
    return src.slice(sp.start as usize, sp.end as usize);
}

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

fn named_decl(a: &Ast, n: NodeId) DefId {
    let r = a.resolution_def(n);
    if r.node == NODE_NONE && a.at_const(n).kind == NodeKind::NODE_MEMBER {
        return a.resolution_def(a.at_const(n).as_data.member.member);
    }
    return r;
}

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

// Whole-package coroutine and cancellation call graph assembled in `reach_solve`.
// Maps every `(module, node)` declaration to a dense id (`ix`) and propagates reachability from
// `launch`/runtime entry points, interface dispatch (CHA), and function-pointer escapes (`esc`).
struct CoGraph {
    pub(package) start: Vector<u32>,
    pub(package) span: Vector<u64>,
    pub(package) parent: Vector<u32>,
    pub(package) lim: Vector<u32>,
    pub(package) dmod: Vector<u32>,
    pub(package) node: Vector<u32>,
    pub(package) closure: Vector<u8>,
    pub(package) need: Vector<u64>,
    pub(package) ix: Vector<u32>,
    pub(package) ix_start: Vector<usize>,
    pub(package) nb: Vector<usize>,
    pub(package) on: Vector<u8>,
    pub(package) marked: Vector<u8>,
    pub(package) queue: Vector<u32>,
    pub(package) spans: Vector<Vector<u64>>,
    pub(package) esc: Vector<u32>,
    pub(package) in_esc: Vector<u8>,
    pub(package) escaped: bool,
    pub(package) stdm: Vector<u8>,
    pub(package) ureach: Vector<u8>,
    pub(package) inst: Vector<Vector<u64>>,
}

extend CoGraph {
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

    const fn module_of(self: &Self, d: u32) usize {
        return self.dmod[d as usize] as usize;
    }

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

    fn escape(self: &mut Self) {
        if self.escaped {
            return;
        }
        self.escaped = true;
        for i in 0..self.esc.len() {
            self.mark(self.esc[i]);
        }
    }

    fn add_esc(self: &mut Self, d: u32) {
        if self.in_esc[d as usize] == 0 {
            self.in_esc.set(d as usize, 1);
            self.esc.push(d);
        }
    }
}

const CO_TGT_ESC: u64 = 0xFFFFFFFFFFFFFFFFu64;
const CO_TGT_OP: u64 = 1u64 << 63;

const CO_PAR_BAD: u8 = 1;
const CO_DYN: u8 = 2;

const fn def_key(d: DefId) u64 {
    return d.module as u64 << 32 | d.node as u64;
}

/// Immutable runtime entry-point table shared across parallel per-module `co_scan` workers
/// (`ent`/`ent_p` identify runtime spawn APIs and their closure parameter slots; `acc`/`req`/`tsh`
/// locate cancellation hooks).
pub(package) struct ReachCtx {
    pub(package) rt: bool, // True when `std::parallel::runtime` is loaded in the package
    pub(package) ent: Vector<u64>,
    pub(package) ent_p: Vector<u32>,
    pub(package) acc: DefId,
    pub(package) req: NodeId,
    pub(package) tsh: NodeId,
    pub(package) task_mid: i32,
}

/// Per-module coroutine and cancellation call-site summary produced in parallel by `co_scan` and
/// merged deterministically by `reach_solve`.
pub(package) struct ReachScan {
    pub(package) nb: u32,
    pub(package) nn: u32,
    pub(package) d_span: Vector<u64>,
    pub(package) d_node: Vector<u32>,
    pub(package) d_parent: Vector<u32>,
    pub(package) d_clo: Vector<u8>,
    pub(package) d_need: Vector<u64>,
    pub(package) r_decl: Vector<u32>,
    pub(package) r_tgt: Vector<u64>,
    pub(package) r_site: Vector<u32>,
    pub(package) r_chk: Vector<u8>,
    pub(package) s_bad: Vector<u64>,
    pub(package) s_par: Vector<u8>,
    pub(package) s_prop: Vector<u32>,
    pub(package) prop: Vector<u16>,
    pub(package) seeds: Vector<u64>,
    pub(package) esc: Vector<u64>,
    pub(package) c_row: Vector<u64>,
    pub(package) c_span: Vector<u64>,
    pub(package) c_tgt: Vector<u64>,
    pub(package) c_used: bool,
}

extend ReachScan {
    pub(package) const fn new() ReachScan {
        return ReachScan {};
    }

    pub(package) const fn retained_bytes(self: &Self) usize {
        return (self.d_span.capacity() + self.d_need.capacity() + self.r_tgt.capacity() + self.s_bad.capacity() + self.seeds.capacity() + self.esc.capacity() + self.c_row.capacity() + self.c_span.capacity() + self.c_tgt.capacity()) * 8 + (self.d_node.capacity() + self.d_parent.capacity() + self.r_decl.capacity() + self.r_site.capacity() + self.s_prop.capacity()) * 4 + self.prop.capacity() * 2 + self.d_clo.capacity() + self.r_chk.capacity() + self.s_par.capacity();
    }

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

/// Virtual filesystem hook table installed via thread-local `set_files` (used by LSP overlays
/// and in-memory test harnesses to intercept file reads and directory listings).
pub(package) struct FileSource {
    pub(package) ctx: *mut void,
    pub(package) read: fn(*mut void, str, &mut String) bool,
    pub(package) list: fn(*mut void, str, &mut Vector<String>) bool,
}

@thread_local
static mut G_FILES: *const FileSource = null;

/// Redirect file reads on the calling thread through `fs` until `set_files(null)`.
/// Ownership: `fs` must remain valid until cleared.
pub(package) fn set_files(fs: *const FileSource) {
    unsafe G_FILES = fs;
}

pub(package) fn files_set() bool {
    return unsafe G_FILES != null;
}

/// Recorded module-loading error (`module < 0` for root-level failures; `off == IMPORT_OFF_NONE`
/// when no source byte offset applies).
pub(package) struct LoadError {
    pub(package) module: i32,
    pub(package) off: u32,
    pub(package) msg: String,
}

pub(package) const IMPORT_OFF_NONE: u32 = 0xFFFFFFFF;

@thread_local
static mut G_LOAD_LOG: *mut String = null;

/// Redirect load diagnostics on the calling thread into `log` until `set_load_log(null)`.
/// Ownership: `log` must remain valid until cleared.
pub(package) fn set_load_log(log: *mut String) {
    unsafe G_LOAD_LOG = log;
}

fn load_error(msg: &String) {
    let log = unsafe G_LOAD_LOG;
    if log != null {
        unsafe (*log).push_string(msg);
    } else {
        msg.eprint();
    }
}

/// Cooperative cancellation handle checked during parallel module loading via thread-local `G_STOP`.
pub(package) struct StopReq {
    pub(package) tok: *const ptask::CancelToken,
    pub(package) deadline: u64,
    pub(package) poll_fn: Option<fn(*mut void) bool>,
    pub(package) poll_ctx: *mut void,
    pub(package) stopped: bool,
}

@thread_local
static mut G_STOP: *mut StopReq = null;

/// Poll `req` for cancellation during loading on the calling thread until `set_stop(null)`.
/// Ownership: `req` must remain valid until cleared.
pub(package) fn set_stop(req: *mut StopReq) {
    unsafe G_STOP = req;
}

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

pub(package) fn poll_stop() bool {
    if !stop_now() {
        return false;
    }
    let r = unsafe G_STOP;
    unsafe (*r).stopped = true;
    return true;
}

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

pub(package) fn read_file(path: str) Option<String> {
    let mut mt: i64 = 0;
    return read_file_mt(path, &mut mt);
}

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

pub(package) fn read_module(path: str, file: str, mt: &mut i64, id: &mut u64) Option<String> {
    if path == "__std::tuple" {
        let disk = read_file_mt(file, mt);
        if disk.is_none() {
            return disk;
        }
        *id = dutil::str_id(disk.unwrap().as_str());
        return Some(tuple_module_source());
    }
    if path == "__std::target" {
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

fn target_module_source() String {
    let mut out = String::from_str(
        "// The build-setting enums, built by the compiler from its target table. The compiler defines the\n// constants `PLATFORM: Platform`, `ARCH: Arch` and `ENDIAN: Endian` from its flags; the variant order is\n// the bit order of `@platform` and `@arch`.\n\n/// An operating system target: the names `@platform(...)` accepts.\npub enum Platform {\n",
    );
    for is_isa in [false, true] {
        if is_isa {
            out.push_str("}\n\n/// An instruction set: the names `@arch(...)` accepts.\npub enum Arch {\n");
        }
        let vs = tgt::axis_variants(is_isa);
        let label = pick(is_isa, "Target instruction set", "Target operating system");
        for i in 0..vs.len() {
            out.format_into("    /// {} `{}`.\n    {},\n", label, vs[i], vs[i]);
        }
    }
    out.push_str(
        "}\n\n/// The byte order of the target.\npub enum Endian {\n    /// Least-significant byte first.\n    Little,\n    /// Most-significant byte first.\n    Big,\n}\n",
    );
    out.pad_nul(lexer::SOURCE_PAD);
    return out;
}

fn tuple_name(out: &mut String, n: u32) {
    out.format_into("Tuple{}<", n);
    for i in 0..n {
        out.format_into("{}T{}", pick(i == 0, "", ", "), i);
    }
    out.push_str(">");
}

fn tuple_extend(out: &mut String, n: u32, iface: str) {
    out.push_str("\nextend<");
    for i in 0..n {
        out.format_into("{}T{}: {}", pick(i == 0, "", ", "), i, iface);
    }
    out.push_str("> ");
    tuple_name(out, n);
    out.format_into(" as {} {{\n", iface);
}

fn tuple_chunks(out: &mut String, n: u32) {
    out.push_str("self._0.hash_chunks()");
    for i in 1..n {
        out.format_into(".concat(self._{}.hash_chunks())", i);
    }
}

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
    out.format_into("        if T{}::equiv(&a._{}, &c._{}) && T{}::less(&a._{}, &c._{}) {{\n", k, k, k, k, k, k);
    out.format_into("            T{}::less_equiv(&a._{}, &c._{}, &c._{});\n", k, k, k, k);
    out.format_into("            T{}::less_irrefl(&c._{});\n        }}\n    }}\n\n", k, k);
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
            out.format_into("    /// Element {} of the tuple (accessed as `.{}`).\n    pub _{}: T{},\n", i, i, i, i);
        }
        out.push_str("}\n");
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

pub(package) const fn dirname_of(path: str) str {
    let k = path.len() - basename_of(path).len();
    if k == 0 {
        return ".";
    }
    return path.slice(0, k - 1);
}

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

fn module_file_path(root_dir: str, ast: &Ast, src: str, parts: NodeList) String {
    let rel = join_parts(ast, src, parts, "/");
    let mut out = String::from_str(root_dir);
    out.push_str("/");
    out.push_str(&rel);
    out.push_str(".spc");
    return out;
}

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

pub(package) fn join2(a: str, b: str) String {
    let mut out = String::with_capacity(a.len() + 1 + b.len());
    out.push_str(a);
    out.push_byte(b'/');
    out.push_str(b);
    return out;
}

extend DirCache {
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
    pub(package) fn listed(self: &mut Self, dir: str) bool {
        let i = self.index_of(dir);
        return self.state[i] == DIR_LISTED;
    }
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

pub(package) const DIR_ABSENT: u8 = 0;
pub(package) const DIR_LISTED: u8 = 1;
pub(package) const DIR_UNREAD: u8 = 2;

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
    while let Some(Ok(e)) = d.next() {
        names.push(String::from_str(e.name));
    }
    names.sort();
    return DIR_LISTED;
}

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

// Per-file output slot from parallel import pre-scanning in `imports_resolve_batch`.
struct ImpScanItem {
    skip: bool,
    rels: Vector<String>,
    lasts: Vector<String>,
}

// Shared atomic work-queue context for `imp_scan_worker` threads.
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

fn parse_source(source: &mut String, file: str, bootstrap_tags: bool, recycled: Vector<tok::Token>) ParseResult {
    return parse_source_q(source, file, bootstrap_tags, recycled, false);
}

/// Compute `(tok_id, loc_tok_id)` for a scanned token stream:
/// `tok_id` hashes `(kind, slice)` ignoring comments and whitespace;
/// `loc_tok_id` hashes `(kind, line, col, slice)` ignoring comments while preserving token positions.
/// Returns non-zero values (bit 0 set) so 0 remains the uncomputed sentinel.
pub(package) const fn hash_token_stream(src: str, toks: &Vector<tok::Token>) (u64, u64) {
    let mut ht = dutil::FNV_BASIS;
    let mut hl = dutil::FNV_BASIS;
    let mut pos: usize = 0;
    let mut line: u32 = 1;
    let mut line_start: usize = 0;
    let n = src.len();
    for i in 0..toks.len() {
        let t = toks[i];
        if t.kind() == tt::TokenType::Eof {
            continue;
        }
        let st = t.start() as usize;
        let en = t.end() as usize;
        while pos < st && pos < n {
            if src[pos] == b'\n' {
                line += 1;
                line_start = pos + 1;
            }
            pos += 1;
        }
        let col = (st - line_start) as u32 + 1;
        let sp = if st <= en && en <= n {
            src.slice(st, en)
        } else {
            ""
        };
        let k = t.kind() as u64;
        ht = dutil::fnv_cont(skey_mix(ht, k), sp);
        hl = dutil::fnv_cont(skey_mix(skey_mix(hl, k), line as u64 | col as u64 << 32), sp);
    }
    return (ht | 1, hl | 1);
}

/// Read `path`, write its raw content hash into `src_id`, and return its `loc_tok_id` (0 on read or lex error).
pub(package) fn file_loc_tok_id(path: str, src_id: &mut u64) u64 {
    let opt = read_file(path);
    if opt.is_none() {
        *src_id = 0;
        return 0;
    }
    let mut src = opt.unwrap();
    *src_id = dutil::str_id(&src);
    let mut lx = lexer::Lexer::new(&mut src, path);
    lx.scan_tokens();
    if lx.has_errors() {
        return 0;
    }
    let (_, loc) = hash_token_stream(lx.bytes, &lx.tokens);
    return loc;
}

fn parse_source_q(source: &mut String, file: str, bootstrap_tags: bool, recycled: Vector<tok::Token>, quiet: bool) ParseResult {
    let mut lx = lexer::Lexer::new(source, file);
    lx.tokens = recycled;
    lx.scan_tokens();
    if lx.has_errors() {
        if !quiet {
            lx.log_errors();
        }
        return ParseResult { ast: Ast::new(0), ok: false, tokens: lx.take_tokens(), tok_id: 0, loc_tok_id: 0 };
    }
    let toks = lx.take_tokens();
    let vectors = lx.vectors;
    let src = source.as_str();
    let (tok_id, loc_tok_id) = hash_token_stream(src, &toks);
    let mut ps = parser::Parser::new(toks, src, file);
    ps.set_bootstrap_tags(bootstrap_tags);
    ps.build_ast();
    if ps.has_errors() {
        if !quiet {
            ps.log_errors();
        }
        return ParseResult { ast: Ast::new(0), ok: false, tokens: ps.take_tokens(), tok_id: 0, loc_tok_id: 0 };
    }
    let mut out = ps.take_ast();
    out.init_types();
    out.names_vectors = vectors;
    return ParseResult { ast: out, ok: true, tokens: ps.take_tokens(), tok_id: tok_id, loc_tok_id: loc_tok_id };
}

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

pub(package) fn full_std_active() bool {
    return full_std_env().len() != 0;
}

static mut G_LOAD_JOBS: u32 = 1;

static mut G_ARCH: i32 = -1;
static mut G_FEATURES: cf::CpuFeatureSet = cf::CpuFeatureSet { w: [0, 0] };

pub(package) fn set_load_target(arch: i32, features: cf::CpuFeatureSet) {
    unsafe G_ARCH = arch;
    unsafe G_FEATURES = features;
}

pub(package) fn set_load_jobs(j: u32) {
    unsafe G_LOAD_JOBS = j;
    prt::set_stack_size(8usize << 20);
    if j != 1 {
        prt::set_worker_count(j as usize);
    }
}

/// Pre-parsed module staging unit created during parallel speculative loading (`PUnits`).
/// Holds the parsed `Ast`, extracted import edges (`child_*`), and captured diagnostics (`log`)
/// until the main thread commits modules in deterministic DFS import order.
pub(package) struct PUnit {
    pub(package) path: String,
    pub(package) file: String,
    pub(package) source: String,
    pub(package) src_id: u64,
    pub(package) tok_id: u64,
    pub(package) loc_tok_id: u64,
    pub(package) mtime: i64,
    pub(package) ast: Ast,
    pub(package) ok: bool,
    pub(package) resolved: bool,
    pub(package) child_paths: Vector<String>,
    pub(package) child_files: Vector<String>,
    pub(package) child_offs: Vector<u32>,
    pub(package) log: String,
    pub(package) next: u32,
}

/// Hash-indexed pool of boxed `PUnit`s (`Box` keeps unit addresses stable while worker tasks run).
pub(package) struct PUnits {
    pub(package) units: Vector<Box<PUnit>>,
    pub(package) heads: Map<u64, u32>,
}

extend PUnits {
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
                    tok_id: 0,
                    loc_tok_id: 0,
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

// Shared work-stealing context for parallel build-condition pruning (`@platform`/`@arch`/`@when`).
struct PfCtx {
    p: *mut Package,
    next: *const atm::Atomic<usize>,
    n: usize,
    target: i32,
}

// Completion queue synchronizing background `par_parse_task` workers with the main loader loop.
struct PDone {
    pub(package) m: psy::Mutex<Vector<u32>>,
    pub(package) cv: psy::Condvar,
}

// Explicit DFS stack frame used to walk imports iteratively in deterministic source order.
struct LoadFrame {
    pub(package) owner: i32,
    pub(package) paths: Vector<String>,
    pub(package) files: Vector<String>,
    pub(package) offs: Vector<u32>,
    pub(package) next: usize,
}

// Sendable worker task payload pointing to one boxed `PUnit` and optional in-memory overlay slice.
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

unsafe extend PParse as Send {}

/// Background speculative pre-loader for user modules overlapping with prelude-image loading;
/// call `join` before transferring pre-parsed `units` into the live `Package`.
pub(package) struct UserSpec {
    pub(package) v: Package,
    pub(package) units: PUnits,
    pub(package) wg: psy::WaitGroup,
}

extend UserSpec {
    pub(package) fn new() Box<UserSpec> {
        return Box::<UserSpec>::new(UserSpec { v: Package::new(), units: PUnits {}, wg: psy::WaitGroup::new() });
    }

    pub(package) fn join(self: &Self) {
        self.wg.wait_masked();
    }
}

// Worker launch closure payload for speculative user-module parsing (`UserSpec`).
struct SpecTask {
    pub(package) s: *mut UserSpec,
    pub(package) target: i32,
}

unsafe extend SpecTask as Send {}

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
    u.tok_id = parsed.tok_id;
    u.loc_tok_id = parsed.loc_tok_id;
    u.ok = true;
}

pub(package) fn package_load(root_file: str, std_dir: str, bootstrap_tags: bool, target: i32) Package {
    return package_load_rooted(root_file, dirname_of(root_file), "", std_dir, bootstrap_tags, target);
}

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

pub(package) fn real_path_of(path: str) String {
    return fs::realpath(path).unwrap_or(String::new());
}

pub(package) fn package_new(root_dir: str, alt_dir: str, std_dir: str) Package {
    ts_init();
    return package_base(root_dir, alt_dir, std_dir, Vector::<String>::new(), Vector::<String>::new());
}

/// Load only the std prelude into a fresh `Package` (shared starting point for batch/LSP loads).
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

pub(package) fn package_from_source(src: str, std_dir: str, target: i32) Package {
    if unsafe G_ARCH >= 0 {
        let mut p = prelude_package_for(std_dir, target, unsafe G_ARCH, unsafe G_FEATURES, source_names_vectors(src));
        p.add_source_module(src, target);
        return p;
    }
    return package_from_source_arch(src, std_dir, target, unsafe shim::sc_host_arch());
}

pub(package) fn package_from_source_arch(src: str, std_dir: str, target: i32, arch: i32) Package {
    let mut p = prelude_package_arch(std_dir, target, arch, source_names_vectors(src));
    p.add_source_module(src, target);
    return p;
}

pub(package) fn source_names_vectors(src: str) bool {
    let mut source = String::from_str(src);
    let mut lx = lexer::Lexer::new(&mut source, "<harness>");
    lx.scan_tokens();
    return !lx.has_errors() && lx.vectors;
}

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

pub(package) const fn runtime_path(path: str) bool {
    return path.starts_with("std::parallel") || path.starts_with("std::rt::") || path == "sc_runtime";
}

pub(package) const fn basename_of(path: str) str {
    let mut k = path.len();
    while k > 0 && path[k - 1] != b'/' {
        k -= 1;
    }
    return path.slice(k, path.len());
}

// Deterministic structural sort key for publishing provisional (`TYPE_PROV`) types into `Package.tt`.
// Sorting by `w[0..11]` before insertion guarantees identical `TypeId` assignment regardless of
// parallel worker completion order (preserving gen-1 == gen-2 fixpoint identity).
struct PubKey {
    pub(package) w: [u64; 11],
    pub(package) idx: u32,
    pub(package) rec: Ty,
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

const fn pub_depth(batch: &TypePool, depth: &Vector<u32>, b: usize) u32 {
    let mut kids: [u32; 10] = [[0] = 0];
    let n = pub_child_ids(batch, b, &mut kids);
    let mut d: u32 = 0;
    for i in 0..n {
        d = d.max(depth[kids[i] as usize] + 1);
    }
    return d;
}

fn pub_children(batch: &TypePool, b: usize, out: &mut Vector<u32>) {
    let mut kids: [u32; 10] = [[0] = 0];
    let n = pub_child_ids(batch, b, &mut kids);
    for i in 0..n {
        out.push(kids[i]);
    }
}

const fn pub_fin(fin: &Vector<TypeId>, t: TypeId) TypeId {
    if (t & TYPE_PROV) == 0 {
        return t;
    }
    return fin[(t & TYPE_PROV_MASK) as usize];
}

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
        k.w[1] = y.as_data.decl;
    }
    return k;
}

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

pub(package) interface SlotVariance {
    fn slot_variance(self: &mut Self, m: ModuleId, d: NodeId, i: u32) u32;
}

/// Trivial `SlotVariance` implementation treating every generic parameter slot as `V_INVARIANT`.
pub(package) struct Invariant {}

extend Invariant as SlotVariance {
    fn slot_variance(self: &mut Self, m: ModuleId, d: NodeId, i: u32) u32 {
        return V_INVARIANT;
    }
}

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
    pub(package) const fn is_rt(self: &Self, m: i32) bool {
        return m >= 0 && (m == self.rt_module || m == self.rt_test || m == self.rt_counts || m == self.rt_branch_hints || m == self.rt_sampler || m == self.rt_builtins || self.is_libc(
            m,
        ));
    }

    pub(package) const fn prelude_dep(self: &Self, m: usize) bool {
        let d = &self.idx().pl_dep;
        return m < d.len() && d[m];
    }

    pub(package) const fn bc_lazy(self: &Self, m: usize) bool {
        return self.lazy_std && (self.modules.at(m).prelude || self.prelude_dep(m)) && !(m < self.full_std_mask.len() && self.full_std_mask[m]) && !self.is_rt(
            m as i32,
        ) && m as i32 != self.rt_lanes;
    }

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

    pub(package) const fn ghost_fn(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = self.module_ast_const(d.module);
        return a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_ghost();
    }

    pub(package) const fn in_std(self: &Self, m: usize) bool {
        let pth = self.modules.at(m).path.as_str();
        return pth.starts_with("std::") || pth.starts_with("__std::");
    }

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

    pub(package) const fn is_libc(self: &Self, m: i32) bool {
        return m >= 0 && (m == self.rt_libc || m == self.rt_libc_threads || m == self.rt_libm);
    }

    pub(package) fn decl_nlt(self: &Self, a: &Ast, m: ModuleId, d: NodeId) u32 {
        if d == NODE_NONE {
            return 0;
        }
        if m == a.module {
            return a.lifetimes_of(d).len;
        }
        return self.modules.at(m as usize).ast.get_ref().lifetimes_of(d).len;
    }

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

    fn lt_outer<V: SlotVariance>(self: &Self, a: &Ast, y: &Ty, f: u8, out: &mut Vector<u8>, depth: u32, v: &mut V) {
        let mut vs = Vector::<u32>::new();
        self.sig_outer(a, y, &mut vs, depth + 1, v);
        for g in 0..vs.len() {
            out.push(ltf_vary(f, vs[g]) | LTF_BEHIND);
        }
    }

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

    pub(package) fn lt_count(self: &Self, a: &Ast, t: TypeId) u32 {
        let mut fl = Vector::<u8>::new();
        self.lt_walk(a, t, 0, &mut fl, 0, &mut Invariant {});
        return fl.len() as u32;
    }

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

    pub(package) fn extern_header_scoped(self: &Self, m: ModuleId, nid: NodeId) bool {
        let a = self.modules[m as usize].ast.get_ref();
        let eb = a.at_const(nid).as_data.extern_block;
        if eb.header == NODE_NONE {
            return false;
        }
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
        if self.is_rt(m) {
            return true;
        }
        let hs = a.at_const(eb.header).span;
        let src = self.modules[m as usize].source.as_str();
        return !rth::rt_has_header(src.slice((hs.start + 1) as usize, (hs.end - 1) as usize));
    }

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

    pub(package) fn extern_item_scoped(self: &Self, d: DefId) bool {
        return self.xscoped.contains(&(d.module as u64 << 32 | d.node as u64));
    }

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

    pub(package) const fn fn_value_type(self: &Self, a: &Ast, t: TypeId) bool {
        let y = a.type_at(t);
        return y.kind == TypeKind::TYPE_FUNCTION && (y.fn_sig() || self.module_ast_const(y.module).at_const(
            y.as_data.decl,
        ).kind == NodeKind::NODE_FUNCTION);
    }

    pub(package) fn fn_set(self: &Self, m: ModuleId, f: NodeId) cf::CpuFeatureSet {
        if f == NODE_NONE || !tgt::isa(self.arch).fn_features {
            return self.features;
        }
        return cf::close(cf::join(self.features, self.fn_features(m, f)));
    }

    pub(package) fn platform_filter(self: &mut Self, target: i32) {
        let n = self.modules.len();
        let from = self.root_module as usize;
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
        let v = &mut s.v;
        for i in 0..q.modules.len() {
            let m = q.modules.at(i);
            let _ = v.add_module(m.path.clone(), m.file.clone(), String::new(), m.src_id, m.mtime, Ast::new(0), false);
            v.modules[i].tok_id = m.tok_id;
            v.modules[i].loc_tok_id = m.loc_tok_id;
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
        self.modules[id as usize].tok_id = parsed.tok_id;
        self.modules[id as usize].loc_tok_id = parsed.loc_tok_id;
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        self.modules[id as usize].prelude = true;
        self.build_module = id;
    }

    pub(package) const fn is_root_module(self: &Self, m: ModuleId) bool {
        return m as i32 == self.root || m as usize < self.lint_set.len() && self.lint_set[m as usize];
    }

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

    pub(package) const fn is_target_module(self: &Self, m: ModuleId) bool {
        return m as usize < self.modules.len() && self.modules[m as usize].prelude && basename_of(
            &self.modules[m as usize].file,
        ) == "target.spc";
    }

    pub(package) const fn profile_name<'a>(self: &'a Self) str<'a> {
        if self.profile.len() == 0 {
            return "debug";
        }
        return self.profile.as_str();
    }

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

    pub(package) const fn when_index(self: &Self) u32 {
        let mut w = self.bc_value(BC_TEST) as u32;
        for k in BC_LOCKDEP..BC_OVERFLOW_CHECKS + 1 {
            w = w | self.bc_value(k) as u32 << when_var(k);
        }
        return w;
    }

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
            let mut ks = n.span.end;
            let mut ke = n.span.end;
            if take != NODE_NONE {
                ks = self.modules[mi].ast.get_ref().at_const(take).span.start;
                ke = self.modules[mi].ast.get_ref().at_const(take).span.end;
            }
            bc_scan_names(&self.modules[mi].source, n.span.start, ks, &mut names);
            bc_scan_names(&self.modules[mi].source, ke, n.span.end, &mut names);
            let ast = self.modules[mi].ast.get_mut();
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

    fn bc_const(self: &Self, mi: usize, id: NodeId) i32 {
        let n = self.modules[mi].ast.get_ref().at_const(id);
        if n.kind != NodeKind::NODE_IDENTIFIER {
            return -1;
        }
        let sp = n.as_data.name.text;
        return bc_index(self.modules[mi].source.as_str().slice(sp.start as usize, sp.end as usize));
    }

    pub(package) fn platform_filter_module(self: &mut Self, mi: usize, target: i32) {
        if self.modules[mi].has_ast {
            self.prune_build_sites(mi);
        }
        let arch = self.arch;
        let when = self.when_index();
        let m = &mut self.modules[mi];
        let root = m.ast.get_mut().root;
        if m.ast.get_mut().at_const(root).kind != NodeKind::NODE_PROGRAM {
            return;
        }
        let mut dropped = Vector::<NodeId>::new();
        for k in 0..m.ast.get_mut().attrs.len() {
            let at = m.ast.get_mut().attrs.at(k);
            if at.kind == AttrKind::ATTR_PLATFORM as u8 && (at.arg >> target as u32 & 1u32) == 0 {
                dropped.push(at.owner);
            }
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

    pub(package) const fn map_type(self: &Self, m: ModuleId, t: TypeId) TypeId {
        if (t & TYPE_PROV) == 0 || m as usize >= self.pub_map.len() {
            return t;
        }
        return self.pub_map.at(m as usize)[(t & TYPE_PROV_MASK) as usize];
    }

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

    /// Merge every module's local type pool into `Package.tt` and populate `pub_map` remappings.
    pub(package) fn publish_types(self: &mut Self) {
        let n = self.modules.len();
        self.ensure_index();
        self.pub_map.clear();
        let mut batch = TypePool::new();
        let mut bmaps = Vector::<Vector<TypeId>>::new();
        let mut bimaps = Vector::<Vector<u32>>::new();
        let mut cpre = Vector::<Vector<u32>>::new();
        {
            let mut refs = Vector::<u64>::new();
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
            for m in 0..n {
                let mut map = Vector::<TypeId>::new();
                let mut imap = Vector::<u32>::new();
                let cmap = replace(cpre.index_mut(m), Vector::<u32>::new());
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

    pub(package) fn check_published(self: &Self) bool {
        for m in 0..self.modules.len() {
            if self.modules.at(m).has_ast && self.modules.at(m).ast.get_ref().has_provisional() {
                eprintln("type-validate: module {} still holds a provisional type id after publication", m);
                return false;
            }
        }
        return true;
    }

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
            rt_libc_threads: -1,
            rt_builtins: -1,
            rt_libm: -1,
            rt_lanes: -1,
            lazy_std: false,
            root: -1,
            stamp_mod: -1,
            stamp_hash: 0,
            tt: Box::<UnsafeCell<TypePool>>::new(UnsafeCell::<TypePool>::new(TypePool::new())),
            ok: true,
            jobs: 1,
        };
    }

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

    pub(package) fn reach_compute(self: &mut Self) {
        let cx = self.reach_ctx();
        let mut scans = Vector::<ReachScan>::with_capacity(self.modules.len());
        for m in 0..self.modules.len() {
            scans.push(self.co_scan(m, &cx));
        }
        self.reach_solve(&scans);
    }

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

    fn decl_kind(self: &Self, m: usize, d: DefId) NodeKind {
        assert(d.module as usize == m || (d.node & NODE_BODY) == 0, "another module's body node is never named");
        return self.module_ast_const(d.module).at_const(d.node).kind;
    }

    /// Scan module `m` into a standalone `ReachScan` for coroutine-reachability and cancellation
    /// propagation. Read-only on `self` so workers scan modules in parallel; collects nested
    /// function/closure spans, direct/operator/deref/seq-pattern/match-view call edges, runtime
    /// entry seeds, and escaped function values.
    pub(package) fn co_scan(self: &Self, m: usize, cx: &ReachCtx) ReachScan {
        let mut s = ReachScan::new();
        if !cx.rt || !self.modules.at(m).has_ast {
            return s;
        }
        // Collect function/closure spans and candidate call/operator/function-value sites.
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
        let mut callee = Vector::<u64>::new();
        callee.resize_default(nn9 / 64 + 1);
        let mut sites = Vector::<u32>::with_capacity(nn9 / 12 + 8);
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
        // Sort declaration spans and link each nested function/closure to its enclosing parent.
        sort_spans(&mut dm_span, &mut dm_node);
        let mut open = CO_NONE;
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
        // Classify call sites, parameter-callback propagation (`d_need`), runtime seeds, and escapes.
        let mut hint = CO_NONE;
        for si in 0..sites.len() {
            let ni = sites[si];
            if site_named[si] == 1 {
                let ck = a.dense(ni);
                if (callee[ck / 64] >> (ck % 64) as u64 & 1u64) != 0 {
                    continue;
                }
            }
            let n = a.at_const(ni);
            if site_named[si] == 2 {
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
                    if t.module == cx.acc.module && t.node == cx.acc.node || self.decl_kind(m, t) == NodeKind::NODE_FUNCTION {
                        s.c_span.push(n.span.start as u64 << 32 | n.span.end as u64);
                        s.c_tgt.push(def_key(t));
                    }
                }
                if t.node != NODE_NONE {
                    let tk = self.decl_kind(m, t);
                    if tk != NodeKind::NODE_FUNCTION && tk != NodeKind::NODE_CLOSURE {
                        if tk == NodeKind::NODE_STRUCT || tk == NodeKind::NODE_ENUM || tk == NodeKind::NODE_VARIANT || tk == NodeKind::NODE_TYPE_ALIAS {
                            continue;
                        }
                        t = DefId { module: 0, node: NODE_NONE };
                    }
                }
                if t.node == NODE_NONE {
                    if a.is_free_call(ni, src) {
                        continue;
                    }
                    if d == CO_NONE {
                        continue;
                    }
                    let cn = named_node(a, cd.callee);
                    if a.at_const(cn).kind == NodeKind::NODE_IDENTIFIER && a.resolution_def(cn).node == NODE_NONE {
                        continue;
                    }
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
        // Append implicit operator, `Deref`, `SeqPattern`, and `MatchView` method call edges.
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
                break;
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

    /// Solve whole-package coroutine reachability (`co_spans`/`co_inst`/`co_fnv`) and cooperative
    /// cancellation propagation (`cancel_marks`/`cancel_fnv_mask`) from per-module `scans`.
    /// Runs deterministically in five stages: dense declaration indexing, CHA interface expansion,
    /// fixed-point callback-need and user-reachability propagation, BFS from coroutine spawn seeds,
    /// and reverse cancellation reachability from `cancel_accept`.
    pub(package) fn reach_solve(self: &mut Self, scans: &Vector<ReachScan>) {
        let nm = self.modules.len();
        assert(scans.len() == nm, "one reachability scan per module");
        // Reset package reachability outputs and classify user vs std vs runtime modules.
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
        // Index all per-module declarations into flat `CoGraph` tables and build CHA dispatch edges.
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
        let mut ifm = Vector::<u64>::new();
        let mut imp = Vector::<u64>::new();
        let mut defs = Vector::<u64>::new();
        self.co_dispatch(&mut ifm, &mut imp, &mut defs);
        let mut ifs = ifm.clone();
        ifs.sort();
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
        // Build reverse CSR (`t_start`/`t_ix`) and propagate callback-parameter needs (`g.need`)
        // and std-to-user reachability tiers (`g.ureach`) to fixed point.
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
        let mut iface = Vector::<u8>::new();
        iface.resize_default(nd);
        for i in 0..ifm.len() {
            let dm = defs[(ifm[i] & 0xFFFFFFFFu64) as usize];
            let md = g.decl_of((dm >> 32) as ModuleId, (dm & 0xFFFFFFFFu64) as NodeId);
            if md != CO_NONE {
                iface.set(md as usize, 1);
            }
        }
        let mut r_std = Vector::<u8>::new();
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
        // Build forward CSR (`r_start`/`r_ix`) and BFS from coroutine seeds, marking escapes when
        // indirect or unanalyzed callbacks can invoke user closures.
        let mut r_start = Vector::<u32>::new();
        r_start.resize_default(nd + 1);
        for i in 0..nr {
            let d = r_decl[i] as usize;
            r_start.set(d + 1, r_start[d + 1] + 1);
        }
        for d in 0..nd {
            r_start.set(d + 1, r_start[d + 1] + r_start[d]);
        }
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
        if seeds.len() != 0 || seed_esc {
            for i in 0..frees.len() {
                g.mark(frees[i]);
            }
        }
        for si in 0..seeds.len() {
            if g.need[seeds[si] as usize] != 0 {
                g.escape();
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
                        g.escape();
                    } else if site != CO_NO_SITE && (scans.at((site >> 32) as usize).s_bad[(site & 0xFFFFFFFFu64) as usize] & g.need[t as usize]) != 0 {
                        g.escape();
                    }
                }
                if !g.escaped && site != CO_NO_SITE && g.stdm[g.module_of(t)] == 2 && (sp & CO_PAR_BAD) != 0 {
                    g.escape();
                }
                g.mark(t);
            }
        }
        let mut seeded = Vector::<u8>::new();
        seeded.resize_default(nd);
        for si in 0..seeds.len() {
            seeded.set(seeds[si] as usize, 1);
        }
        let mut fnv = Vector::<u32>::new();
        for i in 0..g.esc.len() {
            let e = g.esc[i];
            if g.closure[e as usize] == 0 || seeded[e as usize] == 0 {
                self.co_fnv.push(g.module_of(e) as u64 << 32 | g.node[e as usize] as u64);
                fnv.push(e);
            }
        }
        self.co_spans = replace(&mut g.spans, Vector::<Vector<u64>>::new());
        self.co_inst = replace(&mut g.inst, Vector::<Vector<u64>>::new());
        // Reverse-propagate `cancel_accept` reachability into `cancel_marks` and compute the
        // arity/return-shape bitmask (`cancel_fnv_mask`) for escaped cancellable function values.
        let acc = self.glob_lookup(rt as ModuleId, "cancel_accept", false);
        if acc.node == NODE_NONE {
            return;
        }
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
            let h = ifm[i] >> 32;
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

    pub(package) fn cancel_on(self: &Self, m: ModuleId, sp: tok::Span) bool {
        if self.cancel_state != 1 {
            return false;
        }
        if m as usize >= self.cancel_marks.len() {
            return false;
        }
        return self.cancel_marks.at(m as usize).contains(&(sp.start as u64 << 32 | sp.end as u64));
    }

    pub(package) const fn module_ast_const(self: &Self, mid: ModuleId) &Ast {
        if self.wl_on {
            self.wl_take_ast(mid, self.modules[mid as usize].ast.get());
        }
        return self.modules[mid as usize].ast.get_ref();
    }

    pub(package) const fn module_ast_ptr(self: &Self, mid: ModuleId) *mut Ast {
        let ap = self.modules[mid as usize].ast.get();
        if self.wl_on {
            self.wl_take_ast(mid, ap);
        }
        return ap;
    }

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

    pub(package) fn wl_eng_hold(self: &Self) {
        unsafe atomic::store_usize(self.wl_eng.get(), Ast::itok(), 0);
    }

    pub(package) fn wl_eng_end(self: &Self) {
        unsafe atomic::store_usize(self.wl_eng.get(), 0, 0);
        let got = unsafe &mut *self.wl_got.get();
        for i in 0..got.len() {
            let mid = got[i] as usize;
            unsafe (*self.modules[mid].ast.get()).wl_leave();
        }
        got.clear();
    }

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

    pub(package) fn self_first(self: &Self, f: DefId) bool {
        let a = self.module_ast_const(f.module);
        let ps = a.ext(f.node).function.params;
        if ps.len == 0 {
            return false;
        }
        let nm = a.at_const(a.at_const(a.list(ps)[0]).as_data.parameter.name).as_data.name.text;
        return self.source_of(f.module as usize).slice(nm.start as usize, nm.end as usize) == "self";
    }

    /// Return module `m`'s source text, lazily re-reading into `src_cache` if released (verified by `src_id`).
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

    /// Drop all lazily cached closed-module sources from `src_cache` between LSP requests.
    pub(package) fn clear_src_cache(self: &mut Self) {
        let c = unsafe &mut *self.src_cache.get();
        if c.mods.len() != 0 {
            c.mods = Vector::<u32>::new();
            c.texts = Vector::<Box<String>>::new();
        }
    }

    pub(package) const fn orig_source_matches(self: &Self, m: usize, text: str) bool {
        if m < self.src_released.len() && self.src_released[m] {
            return dutil::str_id(text) == self.modules.at(m).src_id;
        }
        return text == self.modules.at(m).orig_source();
    }

    /// Release module `m`'s in-RAM source buffer for closed LSP modules (`source_of` re-reads on demand).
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

    /// Restore module `m`'s released source text into `Module.source` from disk, verifying `src_id`.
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

    pub(package) fn hydrate_all_sources(self: &mut Self) bool {
        let nr = self.src_released.len().min(self.modules.len());
        for i in 0..nr {
            if self.src_released[i] && !self.hydrate_source(i) {
                return false;
            }
        }
        return true;
    }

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

    pub(package) fn item_state_at(self: &Self, it: ItemId) u8 {
        return unsafe atomic::load_u8(&self.sched.state[it as usize], 1);
    }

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

    pub(package) fn item_state(self: &Self, m: ModuleId, node: NodeId) u8 {
        let it = self.item_of(m, node);
        if it == ITEM_NONE {
            return IS_PARSED;
        }
        return self.item_state_at(it);
    }

    pub(package) fn set_item_state(self: &mut Self, it: ItemId, st: u8) {
        let cur = self.item_state_at(it);
        assert(st >= cur, "item readiness states only move up");
        unsafe atomic::store_u8(self.sched.state.index_mut(it as usize), st, 2);
    }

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

    pub(package) fn item_ret_attr(self: &Self, m: ModuleId, node: NodeId) i32 {
        let it = self.item_of(m, node);
        if it == ITEM_NONE {
            return 0 - 1;
        }
        return unsafe atomic::load_u8(&self.sched.ret_attr[it as usize], 1);
    }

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

    pub(package) const fn reset_module_states(self: &mut Self, m: usize) {
        if !self.sched.built {
            return;
        }
        for it in self.idx().mod_items[m] as usize..self.idx().mod_items[m + 1] as usize {
            self.sched.state.set(it, IS_RESOLVED);
        }
    }

    pub(package) const fn can_release_bodies_early(self: &Self) bool {
        for i in 0..self.modules.len() {
            if self.modules[i].has_ast && !self.bc_lazy(i) && !self.in_std(i) && self.modules[i].ast.get_ref().assert_fns.len() != 0 {
                return false;
            }
        }
        return true;
    }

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

    pub(package) const fn variant_enum(self: &Self, vd: DefId, pos: &mut i64) NodeId {
        if let Some(v) = self.idx().variants.get(&skey_mix(0, vd.module as u64 << 32 | vd.node as u64)) {
            *pos = (*v & 0xFFFFFFFFu64) as i64;
            return (*v >> 32) as NodeId;
        }
        *pos = -1;
        return NODE_NONE;
    }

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
        if path.starts_with("std::") && path.slice(5, path.len()).find("::") < 0 {
            return self.find(format("__std::{}", path.slice(5, path.len())).as_str());
        }
        return -1;
    }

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
        self.modules[id].tok_id = parsed.tok_id;
        self.modules[id].loc_tok_id = parsed.loc_tok_id;
        self.root = id as i32;
        if ok {
            self.modules[id].ast.get_mut().module = id as ModuleId;
        } else {
            self.ok = false;
        }
        self.platform_filter_module(id, target);
    }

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
                tok_id: 0,
                loc_tok_id: 0,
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
        if has_ast && self.tt.deref().get_ref().len() != 0 {
            self.modules[id as usize].ast.get_mut().gt.p = self.tt.deref_mut().get_mut();
        }
        return id;
    }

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
        if std_root.len() != 0 {
            if (a.sugar_marks & SUGAR_LAUNCH) != 0 {
                let mut rf = String::from_str(std_root);
                rf.push_str("/std/parallel/runtime.spc");
                child_paths.push(String::from_str("std::parallel::runtime"));
                child_files.push(rf);
                child_offs.push(IMPORT_OFF_NONE);
            }
            if (a.sugar_marks & SUGAR_SELECT) != 0 {
                let mut sf = String::from_str(std_root);
                sf.push_str("/std/parallel/selector.spc");
                child_paths.push(String::from_str("std::parallel::selector"));
                child_files.push(sf);
                child_offs.push(IMPORT_OFF_NONE);
            }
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

    pub(package) fn load_module(self: &mut Self, mod_path: str, file_path: str, bootstrap_tags: bool, target: i32) i32 {
        if unsafe G_LOAD_JOBS != 1 && !files_set() {
            return self.load_module_par(mod_path, file_path, bootstrap_tags, target);
        }
        return self.load_module_serial(mod_path, file_path, -1, IMPORT_OFF_NONE, bootstrap_tags, target);
    }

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

    fn par_discover(self: &mut Self, us: &mut PUnits, bootstrap_tags: bool, target: i32) {
        let mut dc = replace(&mut self.dir_cache, DirCache {});
        let done = PDone { m: psy::Mutex::<Vector<u32>>::new(Vector::<u32>::new()), cv: psy::Condvar::new() };
        let wg = psy::WaitGroup::new();
        let mut started: usize = 0;
        let mut busy: usize = 0;
        let max_busy = (unsafe G_LOAD_JOBS).max(1) as usize * 2;
        let mut tok_pool = Vector::<Box<Vector<tok::Token>>>::with_capacity(max_busy);
        let mut free_slots = Vector::<usize>::with_capacity(max_busy);
        for s in 0..max_busy {
            tok_pool.push(Box::<Vector<tok::Token>>::new(Vector::<tok::Token>::new()));
            free_slots.push(s);
        }
        let mut unit_slot = Vector::<usize>::new();
        let mut ready = Vector::<u32>::new();
        loop {
            if busy == 0 && us.units.len() - started == 1 {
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
        wg.wait_masked();
        dc.sort();
        self.dir_cache = dc;
    }

    fn par_replay(self: &mut Self, us: &mut PUnits, r: usize, bootstrap_tags: bool, target: i32) i32 {
        let mut expand = false;
        let root = self.par_visit(us, r, -1, IMPORT_OFF_NONE, bootstrap_tags, target, &mut expand);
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
            if self.find(cp) >= 0 {
                continue;
            }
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
        self.modules[id as usize].tok_id = u.tok_id;
        self.modules[id as usize].loc_tok_id = u.loc_tok_id;
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        let log = replace(&mut us.units.index_mut(ui).log, String::new());
        self.print_log(id, &log);
        *expand = true;
        return id;
    }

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

    fn parse_module(self: &mut Self, mod_path: str, file_path: str, from: i32, off: u32, bootstrap_tags: bool) i32 {
        let mut source = String::new();
        let mut mt: i64 = 0;
        let mut sid: u64 = 0;
        let ovi = self.overlay_index(file_path);
        if ovi >= 0 {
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
        self.modules[id as usize].tok_id = parsed.tok_id;
        self.modules[id as usize].loc_tok_id = parsed.loc_tok_id;
        if !ok {
            self.ok = false;
            return id;
        }
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        return id;
    }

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

    pub(package) const fn builtin_decl(self: &Self, b: BuiltinType) NodeId {
        if self.core_seeded && b as usize < BT_COUNT_N {
            return self.builtin_decls[b as usize];
        }
        return NODE_NONE;
    }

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
            return true;
        }
        let want = da.intern_dyn(iface.module, iface.node, wa, TypeQualifier::TYPE_QUAL_NONE as u8);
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

    pub(package) fn const_param_bt(self: &Self, m: ModuleId, gp: NodeId) BuiltinType {
        let mut tm = m;
        let mut a = self.module_ast_const(m);
        let mut tn = a.ext(gp).generic_param.const_type;
        let mut hops: u32 = 0;
        while tn != NODE_NONE && hops < 8 {
            let d = a.resolution_def(tn);
            if d.node == NODE_NONE {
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

    pub(package) fn build_index(self: &Self) {
        let n = self.modules.len();
        let mut idx = PkgIndex {};
        self.index_modules_and_sccs(&mut idx, 0, n);
        self.index_pl_deps(&mut idx);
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
        let slot = unsafe &mut *self.index.get();
        *slot = idx;
        self.fill_sugar_items();
    }

    pub(package) fn index_append(self: &mut Self) {
        let n = self.modules.len();
        let from = self.idx().built_mods as usize;
        if from == n {
            return;
        }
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

    pub(package) const fn sugar_item(self: &Self, k: SugarItem) DefId {
        let h = self.idx().sugar_items.at(k as usize);
        return DefId { module: h.mid, node: h.node };
    }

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

    pub(package) fn ext_iface(self: &Self, row: u64) DefId {
        let a = self.module_ast_const((row >> 32) as ModuleId);
        let ip = a.ext(row as NodeId).extend_def.interface_type;
        if ip == NODE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        return a.resolution_def(ip);
    }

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

    pub(package) const fn item_sig(self: &Self, m: ModuleId, node: NodeId) *const ItemSig {
        if let Some(i) = self.idx().sig_of.get(&skey_mix(0, m as u64 << 32 | node as u64)) {
            return self.idx().sigs.at((*i) as usize);
        }
        return null;
    }

    pub(package) const fn sig_type(self: &Self, i: u32) TypeId {
        return self.idx().sig_types[i as usize];
    }

    pub(package) fn ensure_index(self: &Self) {
        if self.idx().built_mods as usize != self.modules.len() {
            self.build_index();
        }
    }

    pub(package) const fn idx(self: &Self) &PkgIndex {
        return self.index.get_ref();
    }

    pub(package) const fn idx_mut(self: &mut Self) &mut PkgIndex {
        return self.index.get_mut();
    }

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
                let inner = n.as_data.extern_block.items;
                for j in 0..inner.len {
                    self.index_decl(idx, mid, src, ast.list(inner)[j as usize], ITEM_NONE);
                }
            } else if n.kind == NodeKind::NODE_EXTEND {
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
                let mut i: usize = 1;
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

    pub(package) fn decl_vis(self: &Self, mid: ModuleId, node: NodeId) u8 {
        return node_vis(self.module_ast_const(mid), node);
    }

    pub(package) fn is_prelude_item(self: &Self, d: DefId, name: str) bool {
        let h = self.prelude_lookup(name, true);
        return h.node != NODE_NONE && d.node == h.node && d.module == h.mid;
    }

    pub(package) const fn pat_checks_run(self: &Self) bool {
        return (self.cg & (bman::CG_CONTRACT_CHECKS | bman::CG_NO_PROVE)) != 0;
    }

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

    pub(package) fn module_closure(self: &Self, mid: ModuleId) *const Vector<ModuleId> {
        self.ensure_closure(mid);
        return self.clo_lists.get_ref().at(mid as usize);
    }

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

    pub(package) fn import_closure(self: &Self, mid: ModuleId) Vector<ModuleId> {
        let n = self.modules.len();
        let mut out = Vector::<ModuleId>::new();
        if mid as usize > n {
            return out;
        }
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

    const fn module_is_user(self: &Self, m: ModuleId) bool {
        return m as usize >= self.modules.len() || !self.modules[m as usize].prelude;
    }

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

    fn module_imports(self: &Self, from: ModuleId, to: ModuleId) bool {
        let n = self.modules.len();
        if from as usize >= n || !self.modules[from as usize].has_ast {
            return false;
        }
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

    pub(package) fn instance_home_in(self: &Self, am: ModuleId, it: &TyInstance) ModuleId {
        for i in 0..it.n {
            let h = self.type_user_home(am, it.args[i as usize]);
            if h != 0xFFFF as ModuleId && (self.module_is_user(h) || self.module_imports(h, it.module)) {
                return h;
            }
        }
        return it.module;
    }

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

    pub(package) fn emit_order(self: &Self, order: &mut Vector<ModuleId>) {
        let n = self.modules.len();
        if n == 0 {
            return;
        }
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

    pub(package) const fn names_vectors(self: &Self) bool {
        for i in 0..self.modules.len() {
            let md = &self.modules[i];
            if md.has_ast && md.ast.get_ref().names_vectors && !md.prelude {
                return true;
            }
        }
        return false;
    }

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
        while let Some(Ok(e)) = d.next() {
            if e.name.len() < 5 || !e.name.ends_with(".spc") {
                continue;
            }
            let dir = if let Some(k) = e.kind {
                k == fs::FileKind::Dir
            } else {
                dutil::is_dir(join2(std_dir, e.name).as_str())
            };
            if !dir {
                names.push(String::from_str(e.name));
            }
        }
        names.sort();
        let m0 = self.modules.len();
        let par = unsafe G_LOAD_JOBS != 1 && self.overlay_files.len() == 0 && !files_set();
        let mut us = PUnits {};
        let mut rpaths = Vector::<String>::new();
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

    pub(package) fn load_backend(self: &mut Self, std_dir: str, target: i32, user_vectors: bool) {
        if std_dir.len() == 0 {
            return;
        }
        let rf = join2(std_dir, "rt/base.spc");
        if self.rt_module < 0 && dutil::file_mtime(&rf) != 0 {
            self.rt_module = self.load_module("std::rt::base", &rf, self.bootstrap, target);
        }
        let tf = join2(std_dir, "rt/test.spc");
        if self.test_build && self.rt_test < 0 && dutil::file_mtime(&tf) != 0 {
            self.rt_test = self.load_module("std::rt::test", &tf, self.bootstrap, target);
        }
        let kf = join2(std_dir, "rt/counts.spc");
        if (self.cg_on & bman::CG_BLOCK_COUNTS) != 0 && self.rt_counts < 0 && dutil::file_mtime(&kf) != 0 {
            self.rt_counts = self.load_module("std::rt::counts", &kf, self.bootstrap, target);
        }
        let bhf = join2(std_dir, "rt/branch_hints.spc");
        if (self.cg_on & bman::CG_BRANCH_HINTS) != 0 && self.rt_branch_hints < 0 && dutil::file_mtime(&bhf) != 0 {
            self.rt_branch_hints = self.load_module("std::rt::branch_hints", &bhf, self.bootstrap, target);
        }
        let spf = join2(std_dir, "rt/sampler.spc");
        if (self.cg_on & bman::CG_SAMPLE_PROFILE) != 0 && self.rt_sampler < 0 && dutil::file_mtime(&spf) != 0 {
            self.rt_sampler = self.load_module("std::rt::sampler", &spf, self.bootstrap, target);
        }
        let bf0 = join2(std_dir, "rt/builtins.spc");
        if !tgt::os(target).darwin && self.rt_builtins < 0 && dutil::file_mtime(&bf0) != 0 {
            self.rt_builtins = self.load_module("std::rt::builtins", &bf0, self.bootstrap, target);
        }
        if tgt::os(target).own_libc && self.rt_libc < 0 {
            let cf = join2(std_dir, "rt/libc.spc");
            let mf = join2(std_dir, "rt/libm.spc");
            if dutil::file_mtime(&cf) != 0 && dutil::file_mtime(&mf) != 0 {
                self.rt_libc = self.load_module("std::rt::libc", &cf, self.bootstrap, target);
                self.rt_libm = self.load_module("std::rt::libm", &mf, self.bootstrap, target);
            }
            if cf::has(self.features, cf::F_ATOMICS) && self.rt_libc_threads < 0 {
                let tf = join2(std_dir, "rt/libc_threads.spc");
                if dutil::file_mtime(&tf) != 0 {
                    self.rt_libc_threads = self.load_module("std::rt::libc_threads", &tf, self.bootstrap, target);
                }
            }
        }
        let vectors = user_vectors || self.names_vectors();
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

    @always_inline
    pub(package) const fn has_generative_structs(self: &Self) bool {
        return self.has_gen_syntax;
    }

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

    const fn gen_fn_key(ext_mod: ModuleId, ext_fn: NodeId, inst_ty: TypeId) u64 {
        let mut h = (ext_mod as u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ (ext_fn as u64).wrapping_mul(
            0xBF58476D1CE4E5B9u64,
        );
        h = (h ^ h >> 30).wrapping_mul(0x94D049BB133111EBu64) ^ inst_ty as u64;
        return h ^ h >> 31;
    }

    pub(package) fn gen_fn_put(self: &mut Self, ext_mod: ModuleId, ext_fn: NodeId, inst_ty: TypeId, synth: DefId) {
        let idx = self.gen_fn_map.len() as u32;
        self.gen_fn_map.push(GenFnEntry { ext_mod: ext_mod, ext_fn: ext_fn, inst_ty: inst_ty, synth: synth });
        let k = Package::gen_fn_key(ext_mod, ext_fn, inst_ty);
        if !self.gen_fn_idx.contains_key(&k) {
            self.gen_fn_idx.insert(k, idx);
        }
    }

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
