// Package/module data structures, VFS, source hydration, and core queries.
import module::loader::loading as *;
import stdio;
import stdlib;
import atomic;
import driver_shim as shim;
import std::platform::fs;
import std::platform::clock;
import std::parallel::task as ptask;
import lexer::token as tok;
import lexer::lexer as lexer;
import ast::ast as *;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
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

extend ProveResume {
    pub(package) fn empty() ProveResume {
        return ProveResume {
            owner: 0,
            keep: irl::Keep::new(),
            comp: Vector::<u32>::new(),
            mods: Vector::<bool>::new(),
            next: 0,
            errs: errs::Errors::new(),
        };
    }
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
    pub(module) index: UnsafeCell<PkgIndex>,
    pub(module) clo_lists: UnsafeCell<Vector<Vector<ModuleId>>>,
    pub(module) clo_built: UnsafeCell<Vector<bool>>,
    pub(package) tok_scratch: Vector<tok::Token>,
    pub(package) dir_cache: DirCache,
    pub(module) spec: PUnits,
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

pub(module) const SI_COUNT_N: usize = SugarItem::SI_COUNT as usize;

pub(module) const SI_MODULES: [str<'static>; SI_COUNT_N] = [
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
pub(module) const SI_NAMES: [str<'static>; SI_COUNT_N] = [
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

pub(module) const CO_NONE: u32 = 0xFFFFFFFFu32;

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
    pub(package) bind_cur: NodeId,
    pub(package) tg_spawn: NodeId,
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

    pub(module) const fn decl_at(self: &Self, sp: tok::Span) u32 {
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

    pub(module) const fn decl_near(self: &Self, sp: tok::Span, hint: u32) u32 {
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

pub(module) fn load_error(msg: &String) {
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

pub(module) fn stem_of(path: str) String {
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

pub(module) fn module_file_path(root_dir: str, ast: &Ast, src: str, parts: NodeList) String {
    let rel = join_parts(ast, src, parts, "/");
    let mut out = String::from_str(root_dir);
    out.push_str("/");
    out.push_str(&rel);
    out.push_str(".spc");
    return out;
}

pub(module) fn module_index_path(root_dir: str, ast: &Ast, src: str, parts: NodeList) String {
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
    pub(module) fn sort(self: &mut Self) {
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
pub(module) const fn item_span(src: str, a: &Ast, id: NodeId) tok::Span {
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

pub(module) static mut G_LOAD_JOBS: u32 = 1;

pub(module) static mut G_ARCH: i32 = -1;
pub(module) static mut G_FEATURES: cf::CpuFeatureSet = cf::CpuFeatureSet { w: [0, 0] };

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
        if m < 0 || m as usize >= self.modules.len() {
            return false;
        }
        if m == self.rt_module || m == self.rt_test || m == self.rt_counts || m == self.rt_branch_hints || m == self.rt_sampler || m == self.rt_builtins || self.is_libc(
            m,
        ) {
            return true;
        }
        return m != self.rt_lanes && self.modules.at(m as usize).path.as_str().starts_with("std::rt::");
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
        if m < 0 || m as usize >= self.modules.len() {
            return false;
        }
        if m == self.rt_libc || m == self.rt_libc_threads || m == self.rt_libm {
            return true;
        }
        let path = self.modules.at(m as usize).path.as_str();
        return path.starts_with("std::rt::libc_") || path.starts_with("std::rt::libm_");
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
            prove_cache: irl::Keep::new(),
            prove_resume: ProveResume::empty(),
            ok: true,
            jobs: 1,
        };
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

    pub(package) const fn idx(self: &Self) &PkgIndex {
        return self.index.get_ref();
    }

    pub(package) const fn idx_mut(self: &mut Self) &mut PkgIndex {
        return self.index.get_mut();
    }

    pub(package) fn decl_vis(self: &Self, mid: ModuleId, node: NodeId) u8 {
        return node_vis(self.module_ast_const(mid), node);
    }

    pub(package) const fn pat_checks_run(self: &Self) bool {
        return (self.cg & (bman::CG_CONTRACT_CHECKS | bman::CG_NO_PROVE)) != 0;
    }

    pub(package) const fn contract_checks_run(self: &Self, m: ModuleId) bool {
        return (self.cg & bman::CG_CONTRACT_CHECKS) != 0 && self.modules.at(m as usize).pkg != PKG_STD;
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
