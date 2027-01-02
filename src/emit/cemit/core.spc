// Core C11/LIR emitter state (`CEmit`, `Refusal`, `Demand`, `DynLir`, `LfMask`), backend selection,
// conformance binding, ABI/type/place predicates, and C literal/string/aux helpers.
import ast::ast as *;
import std::platform::process;
import emit::mangle as mbe;
import emit::cflow as cfl;
import emit::probe as prb;
import ir::layout as lay;
import ir::core as ir;
import lexer::token_type as tt;
import lexer::token as tok;
import module::loader as loader;
import emit::simd_plan as sp;
import ir::cpu_features as cf;
import target::table as tgt;
import lir::lower as lw;
import lir::ir as lir_ir;
import lir::config as lcfg;
import lir::ct as lct;
import build_system::manifest as bman;
import build_system::ext as ext;

pub(package) const ZEROED_BOX_MSG: str = "zeroed: a value that holds a Box has no all-zero form";
pub(module) const RENDER_NEST_MAX: u32 = 256;

pub(module) const NONE16: u16 = 0xFFFF;

pub(module) const SWITCH_LINE_CASES: u32 = 16;

pub(module) const INST_DEPTH_MAX: u32 = 256;

pub(package) const fn inst_depth_why() str<'static> {
    return "generic instantiation nests deeper than 256 levels: a generic function or type reaches itself with a growing type argument";
}

pub(module) const INLINE_LOOKAHEAD: u32 = 256;

pub(module) const RD_NEW: u32 = 0x80000000;

pub(module) const FOLD_READS_MAX: u32 = 64;

pub(module) const INLINE_CHAIN_MAX: u32 = 64;

pub(module) const RT_DEFINED_KEY: u64 = 0x5bd1e9955bd1e995;

pub(module) const fn conf_key(im: ModuleId, inode: NodeId, tm: ModuleId, tnode: NodeId) u64 {
    return (im as u64 << 32 | inode as u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ (tm as u64 << 32 | tnode as u64);
}

/// Recorded C-emission refusal pointing to source byte range `(m, start..end)` and static reason `why`.
pub(package) struct Refusal {
    pub(package) m: ModuleId,
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) why: str<'static>,
}

// Pending `(dyn_type, concrete_src_type)` pair queued for vtable + thunk generation in `emit_dyn`.
pub(module) struct DynDue {
    pub(package) pm: ModuleId,
    pub(package) dt: TypeId,
    pub(package) srm: ModuleId,
    pub(package) srt: TypeId,
    pub(package) own: bool, // True for owning `Box<dyn I>` (emits drop thunk with `am`/`at` allocator)
    pub(package) am: ModuleId,
    pub(package) at: TypeId,
    pub(package) pair: String,
    pub(package) stem: String,
    pub(package) src: String,
    pub(package) h: u64,
    pub(package) own9: ModuleId,
}

/// Per-module backend enablement bitmask returned by `backends_of`.
pub(package) const BK_C: u8 = 1; // emit C11 text
pub(package) const BK_LIR: u8 = 2; // lower to LIR for native backend or IR inspection
pub(package) const BK_CT: u8 = 4; // compile-time LIR evaluation active

pub(package) const fn cpu_facts(pk: &loader::Package, fs: cf::CpuFeatureSet) lir_ir::Cpu {
    return lcfg::cpu_facts_for(pk.arch, fs);
}

pub(package) const fn sve_byte(pk: &loader::Package) bool {
    let hw = switch tgt::target_of(pk.build_target, pk.arch) {
        Some(r) => r.sve_hwcap,
        None => false,
    };
    return hw && pk.native && pk.simd_dispatch.as_str() != "off" && !lcfg::has_feature(
        pk.arch,
        cf::close(pk.features),
        "sve",
    );
}

pub(package) fn backends_of(pk: &loader::Package) Vector<u8> {
    let n = pk.modules.len();
    let mut out = Vector::<u8>::with_capacity(n);
    let all = pk.native;
    let ct = !all && lct::loaded(pk);
    let sel = stdlib::get_env("SC_LIR").unwrap_or(String::new());
    for i in 0..n {
        let on = all || pk.lir_out != null || ext::reads_ir() || in_list(&sel, &pk.modules.at(i).path);
        out.push(ast::pick(all, 0u8, BK_C) | ast::pick(on, BK_LIR, 0u8) | ast::pick(ct, BK_CT, 0u8));
    }
    return out;
}

/// Extract a C prototype ending in `;\n` from a rendered function definition `body`, stripping
/// leading `inline` and `__attribute__((...))` prefixes.
pub(package) fn proto_of(body: str, out: &mut String) {
    let bs = body;
    let n = bs.len();
    let mut start: usize = 0;
    loop {
        if start + 7 <= n && bs.slice(start, start + 7) == "inline " {
            start += 7;
        } else if start + 13 <= n && bs.slice(start, start + 13) == "__attribute__" {
            let mut j = start + 13;
            let mut depth: i32 = 0;
            let mut began = false;
            while j < n {
                let c = bs.byte_at(j);
                if c == 40 {
                    depth += 1;
                    began = true;
                } else if c == 41 {
                    depth -= 1;
                }
                j += 1;
                if began && depth == 0 {
                    break;
                }
            }
            while j < n && bs.byte_at(j) == 32 {
                j += 1;
            }
            start = j;
        } else {
            break;
        }
    }
    let mut i = start;
    while i + 1 < n {
        if bs.byte_at(i) == 32 && bs.byte_at(i + 1) == 123 || bs.byte_at(i) == 59 {
            break;
        }
        i += 1;
    }
    out.push_str(bs.slice(start, i));
    out.push_str(";\n");
}

pub(package) fn lir_requested(pk: &loader::Package) bool {
    return pk.lir_out != null || ext::reads_ir() || stdlib::getenv("SC_LIR") != null;
}

pub(package) const fn in_list(sel: str, path: str) bool {
    if sel == "1" {
        return true;
    }
    let mut rest = sel;
    for _ in 0..sel.len() + 1 {
        if rest.len() == 0 {
            return false;
        }
        let c = rest.find_byte(b',');
        let item = if c < 0 {
            rest
        } else {
            rest.slice(0, c as usize)
        };
        if item == path {
            return true;
        }
        if c < 0 {
            return false;
        }
        rest = rest.slice(c as usize + 1, rest.len());
    }
    return false;
}

// Native LIR vtable slot summary collected alongside C emission (`slots` lists symbol names;
// `data[i]` marks data/size/align slots vs function pointers).
pub(module) struct DynLir {
    pub(package) unit: ModuleId,
    pub(package) ok: bool,
    pub(package) slots: Vector<String>,
    pub(package) data: Vector<bool>,
}

extend DynLir {
    pub(module) fn new(unit: ModuleId, ok: bool) DynLir {
        return DynLir { unit: unit, ok: ok, slots: Vector::<String>::new(), data: Vector::<bool>::new() };
    }
}

/// Per-worker streaming C11 / LIR body emitter, demand collector, and reusable scratch pool.
/// Ownership: `pkg` and `base` (when shared via `prepare_shared`) must outlive `CEmit`.
pub(package) struct CEmit {
    pub(package) pkg: *const loader::Package,
    pub(package) lir: Option<Box<lw::Lower>>,
    pub(package) backends: Vector<u8>,
    pub(module) snap_out: *mut Vector<mbe::MSub>,
    pub(module) snap_took: bool,
    pub(package) out: String,
    pub(package) err: str<'static>,
    pub(package) refused: Vector<Refusal>,
    pub(package) mg: mbe::Mangler,
    pub(package) collect_demand: bool,
    pub(package) demand: Vector<Demand>,
    pub(package) glue_envs: Vector<GlueEnv>,
    pub(module) arr_ret: bool,
    pub(module) cur_tail_call: bool,
    pub(package) noret: bool,
    pub(module) cap_base: u32,
    pub(module) cap_on: bool,
    pub(module) cap_mut: u64,
    pub(module) cap_pool: String,
    pub(module) cap_off: Vector<u32>,
    pub(module) cap_len: Vector<u32>,
    pub(package) aux: String,
    pub(package) env_fwd: String,
    pub(package) env_skip: Map<u64, u64>,
    pub(package) env_hashes: Vector<u64>,
    pub(package) stat_decls: String,
    pub(package) fn_attrs: String,
    pub(package) simd_on: bool,
    pub(package) no_split: bool,
    pub(package) render_all: bool,
    pub(package) disp: Vector<String>,
    pub(package) disp_k: Vector<u32>,
    pub(module) fwd_spelled: u64,
    pub(module) simd_trace: bool,
    pub(package) fs: cf::CpuFeatureSet,
    pub(module) ml_ch: Vector<u32>,
    pub(module) ml_chunks: Vector<u32>,
    pub(module) ml_alias: Vector<u32>,
    pub(module) ml_cnt: Vector<u32>,
    pub(module) ml_def: Vector<u32>,
    pub(module) ml_use: Vector<u32>,
    pub(module) ml_lf: Vector<LfMask>,
    pub(module) vec_prog: bool,
    pub(module) ml_cf: *const cfl::CFlow,
    pub(package) blk_defs: String,
    pub(package) blk_seen: Set<u64>,
    pub(module) blk_due: Vector<DefId>,
    pub(module) dyn_due: Vector<DynDue>,
    pub(module) dyn_flushing: bool,
    pub(package) blk_protos: String,
    pub(package) uses_tasks: u8,
    pub(package) stat_seen: Set<u64>,
    pub(package) stat_items: Vector<StatRef>,
    pub(package) glue: Vector<StatRef>,
    pub(package) glue_seen: Set<u64>,
    pub(package) extern_protos: String,
    pub(package) extern_seen: Set<u64>,
    pub(module) mret: String,
    pub(package) dyn_defs: String,
    pub(package) dyn_pairs: String,
    pub(package) dyn_def_seen: Set<u64>,
    pub(package) dyn_tabs: String,
    pub(package) dyn_tab_seen: Set<u64>,
    pub(package) dyn_decls: String,
    pub(package) ti_reqs: Vector<StatRef>,
    pub(package) ti_seen: Set<u64>,
    pub(package) ca_reqs: Vector<CustomAttrReq>,
    pub(package) ca_seen: Set<u64>,
    pub(package) ext_backed: Set<u64>,
    pub(package) sent_decls: String,
    pub(package) sent_defs: String,
    pub(package) sent_seen: Set<u64>,
    pub(module) sx_emitted: Vector<bool>,
    pub(module) sx_lbl: Vector<bool>,
    pub(module) sx_fell: bool,
    pub(module) sx_nest: u32,
    pub(module) sx_goto: bool,
    pub(module) sx_sw_brk: u32,
    pub(module) sx_coal: Vector<u32>,
    pub(module) sx_nm_pool: String,
    pub(module) sx_nm_off: Vector<u32>,
    pub(module) sx_nm_len: Vector<u32>,
    pub(module) sx_used: Vector<bool>,
    pub(module) sx_addr: Vector<bool>,
    pub(module) sx_rw: Vector<bool>,
    pub(module) sx_drop: Vector<bool>,
    pub(module) sx_uses: Vector<u32>,
    pub(module) sx_bare: Vector<u32>,
    pub(module) sx_deref: Vector<u32>,
    pub(module) sx_rtrap: Vector<u8>,
    pub(module) sx_gload: Vector<u32>,
    pub(module) sx_inline: Vector<u32>,
    pub(module) sx_fuse: Vector<bool>,
    pub(module) sx_declared: Vector<bool>,
    pub(module) sx_call_fwd: Vector<bool>,
    pub(module) sx_cs_pool: String,
    pub(module) sx_cs_off: Vector<u32>,
    pub(module) sx_cs_len: Vector<u32>,
    pub(module) assert_helpers: u8,
    pub(module) lit_on: bool,
    pub(module) lit_ids: Vector<u32>,
    pub(module) lit_decls: String,
    pub(module) sx_skip_place: u32,
    pub(module) sx_skip_rvalue: u32,
    pub(module) line_pool: Vector<u32>,
    pub(module) line_off: Vector<u64>,
    pub(module) sym_memo: Map<u64, u64>,
    pub(module) sym_memo_ctx: i64,
    pub(module) conf_ix: Map<u64, Vector<u64>>,
    pub(module) conf_mods: usize,
    pub(module) base: *const CEmit,
    pub(module) shared: bool,
    pub(module) build_fs: cf::CpuFeatureSet,
    pub(module) sym_pool: String,
    pub(module) sym_off: Vector<u32>,
    pub(module) sym_len: Vector<u32>,
    pub(module) sym_hash: Vector<u64>,
    pub(module) scratch: Vector<String>,
    pub(module) cf_pool: Vector<cfl::CFlow>,
    pub(module) u32_pool: Vector<Vector<u32>>,
    pub(module) bool_pool: Vector<Vector<bool>>,
    pub(module) decl_memo: Map<u64, u64>,
    pub(module) decl_txt: Vector<String>,
    pub(module) destr_memo: Map<u64, u64>,
    pub(module) wx_on: bool,
    pub(module) wx_woff: Vector<u32>,
    pub(module) wx_wst: Vector<u32>,
    pub(module) wx_coff: Vector<u32>,
    pub(module) wx_cblk: Vector<u32>,
    pub(module) wx_sblk: Vector<u32>,
    pub(module) pv_on: bool,
    pub(module) pv_void: Vector<bool>,
    pub(module) decl_mode: Vector<u8>,
    pub(package) cf_ext: *const cfl::CFlow,
    pub(module) sx_reserved: Map<u64, u64>,
    pub(module) sx_assigned: Map<u64, u64>,
    pub(module) sx_seen_ty: Map<u64, u64>,
    pub(package) demand_seen: Set<u64>,
    pub(module) ti_memo2: Map<u64, u64>,
    pub(package) sh_on: bool,
    pub(package) sh_env_k: Vector<u64>,
    pub(package) sh_env_e: Vector<u32>,
    pub(package) sh_stat_k: Vector<u64>,
    pub(package) sh_stat_v: Vector<u32>,
    pub(package) sh_glue_k: Vector<u64>,
    pub(package) sh_glue_v: Vector<u32>,
    pub(package) sh_ext_k: Vector<u64>,
    pub(package) sh_ext_e: Vector<u32>,
    pub(package) sh_dyd_k: Vector<u64>,
    pub(package) sh_dyd_e: Vector<u32>,
    pub(package) sh_dyd_e2: Vector<u32>,
    pub(package) sh_dyt_k: Vector<u64>,
    pub(package) sh_dyt_e: Vector<u32>,
    pub(package) sh_dyt_e2: Vector<u32>,
    pub(package) sh_blk_k: Vector<u64>,
    pub(package) sh_blk_e: Vector<u32>,
    pub(package) sh_blk_e2: Vector<u32>,
    pub(package) sh_sent_k: Vector<u64>,
    pub(package) sh_sent_e: Vector<u32>,
    pub(package) sh_sent_e2: Vector<u32>,
    pub(package) sh_ti_k: Vector<u64>,
    pub(package) sh_ti_v: Vector<u32>,
    pub(package) sh_ca_k: Vector<u64>,
    pub(package) sh_ca_v: Vector<u32>,
    pub(package) sh_aux_k: Vector<u64>,
    pub(package) sh_aux_e: Vector<u32>,
    pub(package) aux_own: Vector<ModuleId>,
    pub(package) stat_end: Vector<u32>,
    pub(package) dyt_own: Vector<ModuleId>,
    pub(package) dyt_sym: Vector<String>,
    pub(module) dyl: DynLir,
    pub(package) hdr_k: Vector<ModuleId>,
    pub(package) hdr_h: Vector<u64>,
    pub(module) tid_start: Vector<u32>,
    pub(module) tid_pool: Vector<u64>,
    pub(package) pr: prb::Probe,
}

/// Generic substitution environment captured alongside a queued drop-glue emitter entry.
pub(package) struct GlueEnv {
    pub(package) subs: Vector<mbe::MSub>,
}

/// External or generic static/const symbol reference queued for declaration/initialization in C.
pub(package) struct StatRef {
    pub(package) em: ModuleId,
    pub(package) def: DefId,
    pub(package) sym: String,
    pub(package) ty: TypeId,
    pub(package) args: Vector<mbe::MSub>,
}

/// Queued `@attribute` reflection table (`annotated_types`/`annotated_fns`) materialized as a
/// static C array under `sym` (`mode` selects type vs function reflection entries).
pub(package) struct CustomAttrReq {
    pub(package) em: ModuleId,
    pub(package) def: DefId,
    pub(package) attr_ty: TypeId,
    pub(package) res_ty: TypeId,
    pub(package) mode: u8,
    pub(package) sym: String,
}

/// Borrowed slice of explicit method-level generic type arguments in module `m` passed to `iface_target_sym_i`.
pub(package) struct IfTargs<'a> {
    pub(package) m: ModuleId,
    pub(package) at: Slice<'a, TypeId>,
}

/// Demanded monomorphized or `@target_feature`-specialized function instance (`def`, `subs`, `fs`)
/// queued for emission under canonical C symbol `sym` (deduplicated by `dk`).
pub(package) struct Demand {
    pub(package) def: DefId,
    pub(package) sym: String,
    pub(package) dk: u64,
    pub(package) subs: Vector<mbe::MSub>,
    pub(package) sfx: String,
    pub(package) fs: cf::CpuFeatureSet,
}

extend CEmit {
    /// Ownership: `pkg` must remain valid and immutable for the lifetime of the returned emitter.
    pub(package) fn new(pkg: *const loader::Package) CEmit {
        // Safety: caller guarantees `pkg` is a valid immutable `Package` outliving `CEmit`.
        let pk = unsafe &*pkg;
        return CEmit::make(pkg, mbe::Mangler::new(pkg), backends_of(pk), pk.names_vectors());
    }

    /// Create a worker emitter sharing `proto`'s immutable conformance and mangler lookup tables.
    pub(package) fn new_like(proto: &CEmit) CEmit {
        let mut c = CEmit::make(proto.pkg, mbe::Mangler::new_like(&proto.mg), proto.backends.clone(), proto.vec_prog);
        c.base = pick::<*const CEmit>(proto.shared, proto, proto.base);
        return c;
    }

    /// Create a minimal worker emitter sharing `proto`'s tables with no active LIR backend.
    pub(package) fn new_empty(proto: &CEmit) CEmit {
        let mut c = CEmit::make(proto.pkg, mbe::Mangler::new_like(&proto.mg), Vector::<u8>::new(), proto.vec_prog);
        c.base = pick::<*const CEmit>(proto.shared, proto, proto.base);
        return c;
    }

    pub(module) const fn ext_backs(self: &Self, k: &u64) bool {
        if self.base != null {
            // Safety: `self.base` points to a frozen `prepare_shared` prototype outliving `self`.
            return unsafe (*self.base).ext_backed.contains(k);
        }
        return self.ext_backed.contains(k);
    }

    pub(module) const fn env_skipped(self: &Self, eh: &u64) bool {
        // Safety: `self.base` (when non-null) points to a frozen `prepare_shared` prototype outliving `self`.
        if self.base != null && unsafe (*self.base).env_skip.contains_key(eh) {
            return true;
        }
        return self.env_skip.contains_key(eh);
    }

    pub(package) const fn shares(self: &Self) bool {
        return self.base != null;
    }

    /// Freeze conformance and mangler lookup tables so parallel workers (`new_like`) can read them safely.
    pub(package) fn prepare_shared(self: &mut Self) {
        if self.conf_mods != self.p().modules.len() {
            self.index_confs();
        }
        self.mg.prepare_shared();
        self.shared = true;
    }

    fn make(pkg: *const loader::Package, mg0: mbe::Mangler, backends: Vector<u8>, vec_prog: bool) CEmit {
        let mut mg = mg0;
        mg.tn_on = true;
        // Safety: caller guarantees `pkg` is a valid immutable `Package` outliving `CEmit`.
        let pk = unsafe &*pkg;
        let simd_on = mg.vec_regs;
        let mut any = false;
        for i in 0..backends.len() {
            any = any || (backends[i] & (BK_LIR | BK_CT)) != 0;
        }
        let lir = if any {
            let mut l = Box::new(
                lw::Lower::new(lay::target_for(pk.arch).ptr as u32, pk.bc_value(BC_OVERFLOW_CHECKS) == 0),
            );
            if !simd_on {
                l.pkg.vec_regs = 0;
            } else {
                l.pkg.vec_regs = mg.vec_reg_bytes as u32;
            }
            lcfg::configure_target(&mut l.pkg, pk.build_target, pk.arch, pk.features, pk.opt, pk.cg, pk.pic);
            l.strict = (pk.cg & bman::CG_STRICT_ALIASING) != 0;
            l.counts = (pk.cg & bman::CG_BLOCK_COUNTS) != 0;
            l.branch_hints = (pk.cg & bman::CG_BRANCH_HINTS) != 0;
            l.sample_profile = (pk.cg & bman::CG_SAMPLE_PROFILE) != 0;
            l.relaxed_acquire = (pk.cg & bman::CG_RELAXED_ACQUIRE) != 0;
            l.rt_counts_mod = pk.rt_counts;
            l.rt_branch_hints_mod = pk.rt_branch_hints;
            l.rt_sampler_mod = pk.rt_sampler;
            if let Some(path) = stdlib::get_env("SC_PROFILE_USE") {
                switch loader::read_file(&path) {
                    Some(text) => {
                        l.prof = lir_ir::profile_parse(&text);
                    },
                    None => {
                        l.prof_bad = true;
                    },
                }
            }
            for k in 0..pk.simd_levels.len() {
                l.pkg.copy_flags.push(cpu_facts(pk, pk.simd_levels[k]).flags() & lir_ir::CPU_SCALAR);
                let lfs = cf::close(cf::join(pk.features, pk.simd_levels[k]));
                let mut tc = cpu_facts(pk, lfs);
                tc.own = true;
                let mut cmp_eq = false;
                for m in k + 1..pk.simd_levels.len() {
                    if !cf::contains(pk.simd_levels[m], pk.simd_levels[k]) {
                        cmp_eq = true;
                        break;
                    }
                }
                l.pkg.simd_tiers.push(lir_ir::SimdTier { cpu: tc, cmp_eq: cmp_eq });
            }
            l.pkg.sve_byte = sve_byte(pk);
            l.pkg.vec_max = l.pkg.vec_max.max(cpu_facts(pk, cf::close(cf::join(pk.features, pk.fn_union))).vector);
            for i in 0..pk.simd_levels.len() {
                l.pkg.vec_max = l.pkg.vec_max.max(
                    cpu_facts(pk, cf::close(cf::join(pk.features, pk.simd_levels[i]))).vector,
                );
            }
            l.pkg.debug = pk.debug_info;
            if l.pkg.debug {
                l.pkg.comp_dir = process::current_dir().unwrap_or(String::new());
            }
            Option::<Box<lw::Lower>>::Some(l)
        } else {
            Option::<Box<lw::Lower>>::None
        };
        return CEmit {
            pkg: pkg,
            lir: lir,
            backends: backends,
            simd_on: simd_on,
            vec_prog: vec_prog,
            no_split: pk.native,
            simd_trace: stdlib::env_is("SC_SIMD_TRACE", "1"),
            fs: pk.features,
            mg: mg,
            sx_sw_brk: cfl::NONE,
            sx_skip_place: ir::IR_NONE,
            sx_skip_rvalue: ir::IR_NONE,
            sym_memo_ctx: -2,
            build_fs: cf::close(pk.features),
            dyl: DynLir::new(0, false),
            pr: prb::Probe::new(stdlib::getenv("SC_CEMIT_STATS") != null, stdlib::getenv("SC_BUILD_MEM") != null),
        };
    }

    pub(module) fn cfget(self: &mut Self) cfl::CFlow {
        let c9 = switch self.cf_pool.pop() {
            Some(c) => c,
            None => cfl::CFlow::new_empty(),
        };
        return c9;
    }

    pub(module) fn cfput(self: &mut Self, cf: cfl::CFlow) {
        self.cf_pool.push(cf);
    }

    pub(module) fn sget(self: &mut Self) String {
        let s9 = switch self.scratch.pop() {
            Some(s) => s,
            None => String::new(),
        };
        return s9;
    }

    pub(module) fn sput(self: &mut Self, s: String) {
        let mut s9 = s;
        s9.clear();
        self.scratch.push(s9);
    }
    pub(module) fn uget(self: &mut Self) Vector<u32>
        panics if true
        ensures |r| r.view().len() == 0
        ensures self.sx_inline.view().len() == old(self.sx_inline.view()).len() && self.sx_rtrap.view().len() == old(self.sx_rtrap.view()).len() && self.sx_uses.view().len() == old(self.sx_uses.view()).len() && self.sx_bare.view().len() == old(self.sx_bare.view()).len() && self.sx_deref.view().len() == old(self.sx_deref.view()).len() && self.sx_drop.view().len() == old(self.sx_drop.view()).len() && self.sx_call_fwd.view().len() == old(self.sx_call_fwd.view()).len() && self.sx_cs_off.view().len() == old(self.sx_cs_off.view()).len() && self.sx_cs_len.view().len() == old(self.sx_cs_len.view()).len()
    {
        let mut v9 = switch self.u32_pool.pop() {
            Some(v) => v,
            None => Vector::<u32>::new(),
        };
        v9.clear_copy();
        return v9;
    }

    pub(module) fn uput(self: &mut Self, v: Vector<u32>)
        panics if true
        ensures self.sx_inline.view().len() == old(self.sx_inline.view()).len() && self.sx_rtrap.view().len() == old(self.sx_rtrap.view()).len() && self.sx_uses.view().len() == old(self.sx_uses.view()).len() && self.sx_bare.view().len() == old(self.sx_bare.view()).len() && self.sx_deref.view().len() == old(self.sx_deref.view()).len() && self.sx_drop.view().len() == old(self.sx_drop.view()).len() && self.sx_call_fwd.view().len() == old(self.sx_call_fwd.view()).len() && self.sx_cs_off.view().len() == old(self.sx_cs_off.view()).len() && self.sx_cs_len.view().len() == old(self.sx_cs_len.view()).len()
    {
        let mut v9 = v;
        v9.clear_copy();
        self.u32_pool.push(v9);
    }

    pub(module) fn bget(self: &mut Self) Vector<bool>
        panics if true
        ensures |r| r.view().len() == 0
        ensures self.sx_inline.view().len() == old(self.sx_inline.view()).len() && self.sx_rtrap.view().len() == old(self.sx_rtrap.view()).len() && self.sx_uses.view().len() == old(self.sx_uses.view()).len() && self.sx_bare.view().len() == old(self.sx_bare.view()).len() && self.sx_deref.view().len() == old(self.sx_deref.view()).len() && self.sx_drop.view().len() == old(self.sx_drop.view()).len() && self.sx_call_fwd.view().len() == old(self.sx_call_fwd.view()).len() && self.sx_cs_off.view().len() == old(self.sx_cs_off.view()).len() && self.sx_cs_len.view().len() == old(self.sx_cs_len.view()).len()
    {
        let mut v9 = switch self.bool_pool.pop() {
            Some(v) => v,
            None => Vector::<bool>::new(),
        };
        v9.clear_copy();
        return v9;
    }

    pub(module) fn bput(self: &mut Self, v: Vector<bool>)
        panics if true
        ensures self.sx_inline.view().len() == old(self.sx_inline.view()).len() && self.sx_rtrap.view().len() == old(self.sx_rtrap.view()).len() && self.sx_uses.view().len() == old(self.sx_uses.view()).len() && self.sx_bare.view().len() == old(self.sx_bare.view()).len() && self.sx_deref.view().len() == old(self.sx_deref.view()).len() && self.sx_drop.view().len() == old(self.sx_drop.view()).len() && self.sx_call_fwd.view().len() == old(self.sx_call_fwd.view()).len() && self.sx_cs_off.view().len() == old(self.sx_cs_off.view()).len() && self.sx_cs_len.view().len() == old(self.sx_cs_len.view()).len()
    {
        let mut v9 = v;
        v9.clear_copy();
        self.bool_pool.push(v9);
    }

    pub(module) fn reserve_local_ty(self: &mut Self, m: ModuleId, t: TypeId) {
        let cacheable = self.mg.subs.len() == 0;
        let mut key: u64 = 0;
        let mut ei: usize = 0;
        if cacheable {
            if self.tid_start.len() == 0 {
                self.tid_start.push(0);
            }
            key = skey_mix(0, m as u64 << 32 | t as u64);
            if let Some(v) = self.ti_memo2.get(&key) {
                let hit = (*v) as usize;
                for k in *self.tid_start.at(hit)..*self.tid_start.at(hit + 1) {
                    self.sx_reserved.insert(*self.tid_pool.at(k as usize), 1);
                }
                return;
            }
            ei = self.tid_start.len() - 1;
        }
        let mut cs = self.sget();
        self.mg.no_edges = true;
        let okc = self.mg.ctype(m, t, "", &mut cs);
        self.mg.no_edges = false;
        if okc {
            let h0 = self.tid_pool.len();
            collect_ident_hashes(&cs, &mut self.tid_pool);
            for k in h0..self.tid_pool.len() {
                self.sx_reserved.insert(*self.tid_pool.at(k), 1);
            }
            if !cacheable {
                self.tid_pool.truncate(h0);
            }
        }
        self.sput(cs);
        if cacheable {
            self.tid_start.push(self.tid_pool.len() as u32);
            self.ti_memo2.insert(key, ei as u64);
        }
    }

    pub(module) fn src_line(self: &mut Self, m: ModuleId, pos: u64) u64 {
        if self.line_off.len() == 0 {
            for _mi in 0..self.p().modules.len() {
                self.line_off.push(0xFFFFFFFFFFFFFFFFu64);
                self.line_off.push(0);
            }
        }
        if self.line_off[m as usize * 2] == 0xFFFFFFFFFFFFFFFFu64 {
            let start = self.line_pool.len() as u64;
            let src = self.p().modules.at(m as usize).source.as_str();
            for k in 0..src.len() {
                let c = src.byte_at(k);
                if c == 10 || c == 13 && (k + 1 == src.len() || src.byte_at(k + 1) != 10) {
                    self.line_pool.push(k as u32);
                }
            }
            self.line_off.set(m as usize * 2, start);
            self.line_off.set(m as usize * 2 + 1, self.line_pool.len() as u64);
        }
        let s = self.line_off[m as usize * 2] as usize;
        let mut lo = s;
        let mut hi = self.line_off[m as usize * 2 + 1] as usize;
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.line_pool[mid] as u64 < pos {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return 1 + (lo - s) as u64;
    }

    pub(module) const fn p<'a>(self: &Self) &'a loader::Package {
        // Safety: `CEmit::new` requires `self.pkg` to outlive `self` as a valid immutable `Package`.
        return unsafe &*self.pkg;
    }

    pub(module) const fn isa(self: &Self) tgt::Isa {
        return tgt::isa(self.p().arch);
    }

    pub(module) const fn fail(self: &mut Self, why: str<'static>) bool {
        if self.err.len() == 0 {
            self.err = why;
        }
        return false;
    }

    pub(module) fn ty_c(self: &mut Self, m: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        if t == TYPE_NONE {
            out.push_str("void");
            if decl.len() != 0 {
                out.push_str(" ");
                out.push_str(decl);
            }
            return true;
        }
        if !self.mg.ctype(m, t, decl, out) {
            return self.fail("ctype");
        }
        return true;
    }

    pub(module) fn ret_c(self: &mut Self, m: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        if t == TYPE_NONE {
            return self.ty_c(m, t, decl, out);
        }
        if !self.mg.ret_ctype(m, t, decl, out) {
            return self.fail("ctype");
        }
        return true;
    }

    pub(module) fn param_c(self: &mut Self, m: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        if !self.mg.param_ctype(m, t, decl, out) {
            return self.fail("ctype");
        }
        return true;
    }

    pub(module) fn push_bind(
        self: &Self,
        snap: &mut Vector<mbe::MSub>,
        pm: ModuleId,
        pnode: NodeId,
        am: ModuleId,
        at: TypeId,
        lim: u32,
    ) {
        let y = *self.p().module_ast_const(am).type_at(at);
        if y.kind == TypeKind::TYPE_GENERIC && y.module == pm && y.as_data.decl == pnode {
            return;
        }
        snap.push(mbe::MSub { pm: pm, pnode: pnode, am: am, at: at, lim: lim });
    }

    pub(module) fn bind_conformance(
        self: &mut Self,
        snap: &mut Vector<mbe::MSub>,
        rm: ModuleId,
        rt: TypeId,
        iface: DefId,
        conf: DefId,
    ) {
        let mut em = conf.module;
        let ext = if conf.node != NODE_NONE {
            conf.node
        } else {
            self.mg.conform_ext(rm, rt, iface, &mut em)
        };
        if ext == NODE_NONE {
            return;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
            self.bind_recv(snap, em, ext, rm, &it);
        }
        let ea = self.p().module_ast_const(em);
        let itn = ea.ext(ext).extend_def.interface_type;
        if ea.at_const(itn).kind != NodeKind::NODE_TYPE_PATH {
            return;
        }
        let targs = ea.at_const(itn).as_data.type_path.args;
        let igens = self.p().module_ast_const(iface.module).ext(iface.node).interface_def.generics;
        let l0 = snap.len() as u32;
        let mut g: u32 = 0;
        while g < targs.len && g < igens.len {
            let at = ea.type_of(ea.list(targs)[g as usize]);
            if at != TYPE_NONE {
                self.push_bind(
                    snap,
                    iface.module,
                    self.p().module_ast_const(iface.module).list(igens)[g as usize],
                    em,
                    at,
                    l0,
                );
            }
            g += 1;
        }
    }

    pub(module) fn conf_for_args(self: &mut Self, rm: ModuleId, rt: TypeId, pm: ModuleId, iit: &TyInstance) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut rit = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            rit.decl = y.as_data.decl;
        } else if self.p().module_ast_const(rm).targs_of(rt, &mut rit) {} else if y.kind == TypeKind::TYPE_BUILTIN {
            rit.module = self.p().core_module;
            rit.decl = self.p().builtin_decl(y.builtin());
        }
        if rit.decl == NODE_NONE {
            return none;
        }
        let mut hit = none;
        let mut napply: u32 = 0;
        let cx = if self.base != null {
            self.base
        } else {
            if self.conf_mods != self.p().modules.len() {
                self.index_confs();
            }
            self as *const CEmit
        };
        let key = conf_key(iit.module, iit.decl, rit.module, rit.decl);
        // Safety: `cx` is either `self` or the frozen `prepare_shared` prototype outliving `self`.
        let nx = switch unsafe (*cx).conf_ix.get(&key) {
            Some(v) => v.len(),
            None => 0,
        };
        for xi in 0..nx {
            let e = unsafe (*cx).conf_ix.get(&key).unwrap()[xi];
            let em = (e >> 32) as ModuleId;
            let iid = e as NodeId;
            let da = self.p().module_ast_const(em);
            let ed = da.ext_extend(iid);
            let ir0 = da.resolution_def(ed.interface_type);
            let tg = da.resolution_def(ed.target_type);
            if ir0.module != iit.module || ir0.node != iit.decl || tg.module != rit.module || tg.node != rit.decl {
                continue;
            }
            if rit.n != 0 && !self.mg.ext_applies_inst(em, iid, rm, &rit) {
                continue;
            }
            napply += 1;
            if hit.node != NODE_NONE {
                continue;
            }
            let mut snap = mbe::subs_copy(&self.mg.subs);
            let base = snap.len();
            if rit.n != 0 {
                self.bind_recv(&mut snap, em, iid, rm, &rit);
            }
            for k in base..snap.len() {
                self.mg.push_msub(snap[k]);
            }
            let dt = da.type_of(ed.interface_type);
            let mut same = dt != TYPE_NONE;
            if same {
                let di = *da.instance(da.type_at(dt).as_data.inst);
                same = di.n == iit.n;
                let mut k: u8 = 0;
                while same && k < di.n {
                    let mut g1 = TYPE_NONE;
                    let mut g2 = TYPE_NONE;
                    same = self.mg.ground(em, di.args[k as usize], pm, &mut g1) && self.mg.ground(
                        pm,
                        iit.args[k as usize],
                        pm,
                        &mut g2,
                    ) && g1 == g2;
                    k += 1;
                }
            }
            self.mg.pop_subs(snap.len() - base);
            if same {
                hit = DefId { module: em, node: iid };
            }
        }
        return pick(napply > 1, hit, none);
    }

    fn index_confs(self: &mut Self) {
        self.conf_ix.clear();
        self.conf_mods = self.p().modules.len();
        for xm in 0..self.conf_mods {
            if !self.p().modules.at(xm).has_ast {
                continue;
            }
            let da = self.p().module_ast_const(xm as ModuleId);
            let items = da.at_const(da.root).as_data.program.items;
            for i in 0..items.len {
                let iid = da.list(items)[i as usize];
                if da.at_const(iid).kind != NodeKind::NODE_EXTEND || self.p().is_gen_tmpl_ext(xm as ModuleId, iid) {
                    continue;
                }
                let ed = da.ext_extend(iid);
                if ed.interface_type == NODE_NONE || da.at_const(ed.interface_type).kind != NodeKind::NODE_TYPE_PATH {
                    continue;
                }
                let ir0 = da.resolution_def(ed.interface_type);
                let tg = da.resolution_def(ed.target_type);
                let key = conf_key(ir0.module, ir0.node, tg.module, tg.node);
                self.conf_ix.entry(key).or_default().push(xm as u64 << 32 | iid as u64);
            }
        }
    }

    pub(module) fn bind_recv(
        self: &Self,
        snap: &mut Vector<mbe::MSub>,
        em: ModuleId,
        ext: NodeId,
        am: ModuleId,
        it: &TyInstance,
    ) {
        let g0 = snap.len() as u32;
        let ea = self.p().module_ast_const(em);
        let eg = ea.ext(ext).extend_def.generics;
        let pat = ea.type_of(ea.ext(ext).extend_def.target_type);
        if ext_is_identity(ea, pat, ea, em, ext) {
            let mut gi: u32 = 0;
            while gi < eg.len && gi as u8 < it.n {
                self.push_bind(snap, em, ea.list(eg)[gi as usize], am, it.args[gi as usize], g0);
                gi += 1;
            }
        } else {
            let mut pi = TyInstance {};
            let _ = ea.targs_of(pat, &mut pi);
            let np = ext_arity(ea, ext, pi.n);
            let mut j: u32 = 0;
            while j < np && j < it.n {
                let x = xarg_of(ea, pi.args[j as usize], ea, em, eg);
                let at = it.args[j as usize];
                if x.kind == XA_PARAM {
                    self.push_bind(snap, em, ea.list(eg)[x.par as usize], am, at, g0);
                } else if x.kind == XA_FORM {
                    let gid = ea.list(eg)[x.par as usize];
                    let gbt = self.p().const_param_bt(em, gid);
                    let mut v: i64 = 0;
                    let mut vbt = BuiltinType::BT_COUNT;
                    let mut q = i128::zero();
                    let ptr32 = lay::target_for(self.p().arch).ptr == 4;
                    if self.mg.fold_cval_at(am, at, &mut v, &mut vbt, self.mg.subs.len()) && xarg_solve(
                        &x,
                        cval_exact(v, vbt),
                        gbt,
                        ptr32,
                        &mut q,
                    ) {
                        // Safety: `module_ast_ptr(am)` is valid for serial const-argument materialization.
                        let ct = unsafe (*self.p().module_ast_ptr(am)).const_value(cval_bits(q), gbt);
                        self.push_bind(snap, em, gid, am, ct, g0);
                    }
                }
                j += 1;
            }
        }
        let ra = self.p().module_ast_const(it.module);
        let sg = ra.ext(it.decl).aggregate.generics;
        let mut gj: u32 = 0;
        while gj < sg.len && gj as u8 < it.n {
            self.push_bind(snap, it.module, ra.list(sg)[gj as usize], am, it.args[gj as usize], g0);
            gj += 1;
        }
    }

    pub(package) const fn is_prelude(self: &Self, m: ModuleId, decl: NodeId, name: str) bool {
        return self.p().is_prelude_item(DefId { module: m, node: decl }, name);
    }

    pub(module) const fn is_str_ty(self: &Self, rm: ModuleId, rt: TypeId) bool {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        return y.kind == TypeKind::TYPE_STRUCT && self.is_prelude(y.module, y.as_data.decl, "str");
    }

    pub(module) const fn ptr_order_cast(self: &Self, rm: ModuleId, rt: TypeId, t: tt::TokenType) str<'static> {
        if rt == TYPE_NONE || t != tt::TokenType::LessThan && t != tt::TokenType::LessThanEqual && t != tt::TokenType::GreaterThan && t != tt::TokenType::GreaterThanEqual {
            return "";
        }
        return mbe::if_s(self.p().module_ast_const(rm).type_at(rt).kind == TypeKind::TYPE_POINTER, "(uintptr_t)", "");
    }

    pub(module) fn place_c_arr_len(self: &mut Self, b: &ir::CoreBody, plid: ir::PlaceId) i64 {
        let pl = b.place(plid);
        if pl.proj_len == 0 {
            let n = self.arr_n(b, b.local(pl.base).ty);
            if n > 0 {
                return n;
            }
            return 0 - 1;
        }
        let pj = b.proj(pl.proj_start + pl.proj_len - 1);
        if pj.kind != ir::PJ_FIELD {
            return 0 - 1;
        }
        let prev = if pl.proj_len >= 2 {
            b.proj(pl.proj_start + pl.proj_len - 2).ty
        } else {
            b.local(pl.base).ty
        };
        let mut rm = b.module;
        let mut rt = prev;
        self.rty(b, prev, &mut rm, &mut rt);
        self.peel_refs(&mut rm, &mut rt);
        let dm = self.agg_module_res(rm, rt);
        let da = self.p().module_ast_const(dm);
        let ftn = if pj.sub != NODE_NONE {
            if da.at_const(pj.sub).kind != NodeKind::NODE_FIELD {
                return 0 - 1;
            }
            da.at_const(pj.sub).as_data.field.ty
        } else {
            let decl = self.agg_decl_res(rm, rt);
            if decl == NODE_NONE {
                return 0 - 1;
            }
            let ms = da.ext(decl).aggregate.members;
            if pj.data >= ms.len {
                return 0 - 1;
            }
            da.list(ms)[pj.data as usize]
        };
        let ftl = da.type_of(ftn);
        if ftl == TYPE_NONE {
            return 0 - 1;
        }
        let y_f = *da.type_at(ftl);
        if y_f.kind != TypeKind::TYPE_ARRAY {
            return 0 - 1;
        }
        let ay = *self.p().module_ast_const(rm).type_at(rt);
        let mut nb: usize = 0;
        if y_f.arr_sym() && ay.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.p().module_ast_const(rm).instance(ay.as_data.inst);
            nb = self.mg.push_generics(dm, da.ext(it.decl).aggregate.generics, rm, &it);
        }
        let n = self.mg.arr_len(dm, &y_f);
        self.mg.pop_subs(nb);
        if n > 0 {
            return n;
        }
        return 0 - 1;
    }

    pub(module) fn arg_slot_erased(self: &mut Self, b: &ir::CoreBody, callee0: DefId, i: u32, opid: ir::OperandId) bool {
        let aty = b.operand(opid).ty;
        if aty == TYPE_NONE || !self.erased(b, aty) {
            return false;
        }
        if callee0.node == NODE_NONE {
            return true;
        }
        let mut callee = callee0;
        if self.mg.in_interface(callee0.module, callee0.node) != NODE_NONE && self.mg.last_method_def.node != NODE_NONE {
            callee = self.mg.last_method_def;
        }
        return self.param_by_value(callee, i, true);
    }

    pub(module) fn param_decl_ty(self: &Self, d: DefId, i: u32) TypeId {
        let fa = self.p().module_ast_const(d.module);
        let fnn = fa.at_const(d.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || i >= fa.ext(d.node).function.params.len {
            return TYPE_NONE;
        }
        let pn = fa.at_const(fa.list(fa.ext(d.node).function.params)[i as usize]);
        if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
            return TYPE_NONE;
        }
        return fa.type_of(pn.as_data.parameter.ty);
    }

    pub(module) fn param_by_value(self: &mut Self, callee: DefId, i: u32, missing: bool) bool {
        let pty = self.param_decl_ty(callee, i);
        if pty == TYPE_NONE {
            return missing;
        }
        let mut pk = self.p().module_ast_const(callee.module).type_at(pty).kind;
        if pk == TypeKind::TYPE_GENERIC {
            let mut xm = callee.module;
            let mut xt = pty;
            if self.mg.resolve(callee.module, pty, &mut xm, &mut xt) {
                pk = self.p().module_ast_const(xm).type_at(xt).kind;
            }
        }
        return pk != TypeKind::TYPE_REFERENCE && pk != TypeKind::TYPE_POINTER;
    }

    pub(module) const fn operand_ty(self: &Self, b: &ir::CoreBody, opid: ir::OperandId) TypeId {
        let op = b.operand(opid);
        if op.ty == TYPE_NONE && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) {
            return b.place(op.data).ty;
        }
        return op.ty;
    }

    pub(module) fn param_decl_kind(self: &Self, d: DefId, i: u32) TypeKind {
        let pty = self.param_decl_ty(d, i);
        if pty == TYPE_NONE {
            return TYPE_NEVER;
        }
        return self.p().module_ast_const(d.module).type_at(pty).kind;
    }

    pub(module) fn c128_of(self: &Self, b: &ir::CoreBody, t: TypeId) u8 {
        if t == TYPE_NONE {
            return 0;
        }
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return self.mg.c128_kind(rm, rt);
    }

    pub(module) fn c128_arg(self: &mut Self, b: &ir::CoreBody, callee: DefId, i: u32, opid: ir::OperandId) u8 {
        let mut rm = b.module;
        let mut rt = self.operand_ty(b, opid);
        if rt == TYPE_NONE {
            return 0;
        }
        self.rty(b, rt, &mut rm, &mut rt);
        let by_val = callee.node == NODE_NONE || self.param_by_value(callee, i, true);
        if !by_val {
            return 0;
        }
        for _ in 0..4 {
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            let e = y.as_data.elem;
            let mut em = rm;
            let mut et = e;
            if self.mg.resolve(rm, e, &mut em, &mut et) {
                rm = em;
                rt = et;
            } else {
                rt = e;
            }
        }
        return self.mg.c128_kind(rm, rt);
    }

    pub(module) fn is_unit(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return true;
        }
        let y = self.rty_y(b, t);
        if y.kind == TypeKind::TYPE_NEVER {
            return true;
        }
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID;
    }

    pub(module) fn erased(self: &mut Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return true;
        }
        let y = *self.p().module_ast_const(b.module).type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            let bt = y.builtin();
            return bt == BuiltinType::BT_VOID || bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_DYN {
            return false;
        }
        if y.kind == TypeKind::TYPE_NEVER {
            return true;
        }
        if self.mg.macro_on {
            return false;
        }
        return (self.mg.zclass(b.module, t) & 6) != 0;
    }

    pub(package) fn sentinel(self: &mut Self, align: u64, dst: &mut String) {
        let fresh = !self.sent_seen.contains(&align);
        if self.mg.rec_on && self.mg.rec_dup_once(align ^ 18) {
            let mut ev = mbe::RecEv::blank(mbe::RK_ZST);
            ev.a = align as u32;
            self.mg.rec.push(ev);
        }
        if fresh {
            self.sent_seen.insert(align);
            self.sent_decls.push_str("extern unsigned char __sc_zst_");
            self.sent_decls.push_u64(align);
            self.sent_decls.push_str(";\n");
            if align > 1 {
                self.sent_defs.push_str("_Alignas(");
                self.sent_defs.push_u64(align);
                self.sent_defs.push_str(") ");
            }
            self.sent_defs.push_str("unsigned char __sc_zst_");
            self.sent_defs.push_u64(align);
            self.sent_defs.push_str(";\n");
            if self.sh_on {
                self.sh_sent_k.push(align);
                self.sh_sent_e.push(self.sent_decls.len() as u32);
                self.sh_sent_e2.push(self.sent_defs.len() as u32);
            }
        }
        dst.push_str("__sc_zst_");
        dst.push_u64(align);
    }

    pub(package) fn zst_sentinel_ref(self: &mut Self, rm: ModuleId, rt: TypeId, dst: &mut String) bool {
        let lo = self.mg.layout_sub(rm, rt);
        let mut a9: u64 = 1;
        if lo.ok && lo.align > 1 {
            a9 = lo.align;
        }
        dst.push_str("((void *)&");
        self.sentinel(a9, dst);
        dst.push_str(")");
        return true;
    }

    pub(module) fn rty(self: &Self, b: &ir::CoreBody, t: TypeId, rm: &mut ModuleId, rt: &mut TypeId) {
        if !self.mg.resolve(b.module, t, rm, rt) {
            *rm = b.module;
            *rt = t;
        }
    }

    pub(module) fn rty_y(self: &Self, b: &ir::CoreBody, t: TypeId) Ty {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return *self.p().module_ast_const(rm).type_at(rt);
    }

    pub(module) fn arr_n(self: &Self, b: &ir::CoreBody, t: TypeId) i64 {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_ARRAY {
            return -1;
        }
        return self.mg.arr_len(rm, &y);
    }

    pub(module) fn open_drop_guard(o: &mut String, t: &ir::Terminator) {
        o.push_str("  ");
        if t.args_len == 1 {
            o.push_str("if (_");
            o.push_u64(t.args_start);
            o.push_str(") { ");
        }
    }

    pub(module) fn stored_returns(self: &mut Self, b: &ir::CoreBody) u32 {
        let mut n: u32 = 0;
        for r in 0..b.returns {
            if !self.erased(b, b.local(r).ty) {
                n += 1;
            }
        }
        return n;
    }

    pub(module) const fn agg_module_res(self: &Self, rm: ModuleId, rt: TypeId) ModuleId {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            return a.instance(y.as_data.inst).module;
        }
        return y.module;
    }
    pub(module) const fn agg_decl_res(self: &Self, rm: ModuleId, rt: TypeId) NodeId {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            return a.instance(y.as_data.inst).decl;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return y.as_data.decl;
        }
        return NODE_NONE;
    }

    pub(module) fn agg_module(self: &Self, b: &ir::CoreBody, t: TypeId) ModuleId {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return self.agg_module_res(rm, rt);
    }

    pub(module) fn agg_decl(self: &Self, b: &ir::CoreBody, t: TypeId) NodeId {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return self.agg_decl_res(rm, rt);
    }

    pub(package) const fn renders(self: &Self, m: ModuleId) bool {
        return (self.backends[m as usize] & BK_C) != 0;
    }

    pub(package) const fn spells(self: &Self, m: ModuleId) bool {
        return self.render_all || self.renders(m);
    }

    pub(module) const fn lir_on(self: &Self, m: ModuleId) bool {
        return self.lir.is_some() && !self.mg.macro_on && (self.backends[m as usize] & BK_LIR) != 0;
    }

    pub(module) fn declare_only(self: &mut Self, mark: usize) {
        let mut d = String::new();
        proto_of(self.out.as_str().slice(mark, self.out.len()), &mut d);
        self.out.truncate(mark);
        self.out.push_string(&d);
    }

    pub(module) fn ct_only(self: &Self, b: &ir::CoreBody) bool {
        return self.ct_def(b.module, b.owner);
    }

    pub(module) fn ct_def(self: &Self, m: ModuleId, d: DefId) bool {
        if self.lir.is_none() || self.mg.macro_on || (self.backends[m as usize] & (BK_CT | BK_LIR)) != BK_CT || d.node == NODE_NONE {
            return false;
        }
        return self.p().module_ast_const(d.module).attr_of(d.node, AttrKind::ATTR_CONSTANT_TIME) != null;
    }

    pub(package) fn lir_claim(self: &mut Self, unit: u32, what: str, own: bool) {
        if let Some(l) = &mut self.lir {
            l.claim(unit, what, own);
        }
    }

    pub(package) const fn lir_take_pend_c(self: &mut Self) bool {
        if let Some(l) = &mut self.lir {
            return l.take_pend_c();
        }
        return false;
    }

    pub(package) fn swap_caches(self: &mut Self, cc: &mut lw::LCaches) {
        if self.lir.is_none() {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        l.deref_mut().swap_caches(cc);
        self.lir = Some(l);
    }

    pub(package) const fn lir_bodies(self: &Self) usize {
        if let Some(l) = &self.lir {
            return l.pkg.bodies.len();
        }
        return 0;
    }

    pub(package) fn lir_reserve(self: &mut Self, n: usize) {
        if let Some(l) = &mut self.lir {
            l.pkg.bodies.reserve(n);
        }
    }

    pub(package) fn lir_absorb(self: &mut Self, other: &mut CEmit) {
        if self.lir.is_none() || other.lir.is_none() {
            return;
        }
        let mut a = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let mut o = replace(&mut other.lir, Option::<Box<lw::Lower>>::None).unwrap();
        a.deref_mut().absorb(o.deref_mut());
        self.lir = Some(a);
        other.lir = Some(o);
    }

    pub(module) fn close_body(self: &mut Self, b: &ir::CoreBody, mark: usize, ok: bool) bool {
        if !ok {
            self.out.truncate(mark);
            self.refuse(b);
            return false;
        }
        self.pr.count(prb::C_BODIES, 1);
        self.pr.count(prb::C_OUT_BYTES, (self.out.len() - mark) as u64);
        return true;
    }

    pub(module) const fn inst_depth(self: &Self) u32 {
        let mut n: u32 = 0;
        for i in 0..self.mg.subs.len() {
            if i == 0 || self.mg.subs.at(i).lim != self.mg.subs.at(i - 1).lim {
                n += 1;
            }
        }
        return n;
    }

    pub(module) fn refuse(self: &mut Self, b: &ir::CoreBody) {
        let mut m = b.module;
        let mut sp = if b.locals_len() != 0 {
            b.local(0).span
        } else {
            b.block(b.entry).term.span
        };
        if self.err == inst_depth_why() && self.is_std(m) {
            for i in 0..self.mg.subs.len() {
                let sb = *self.mg.subs.at(i);
                if !self.is_std(sb.pm) {
                    m = sb.pm;
                    sp = self.p().module_ast_const(m).at_const(sb.pnode).span;
                    break;
                }
            }
        }
        self.refused.push(Refusal { m: m, start: sp.start, end: sp.end, why: self.err });
    }

    const fn is_std(self: &Self, m: ModuleId) bool {
        let md = self.p().modules.at(m as usize);
        return md.prelude || md.path.as_str().starts_with("std::");
    }

    pub(module) fn fn_decl(self: &mut Self, m: ModuleId, t: TypeId, mark: usize, decl: usize, o: &mut String) bool {
        let rs = o.as_str().slice(mark, decl - 1);
        if !rs.ends_with(")") && !rs.ends_with("]") {
            return true;
        }
        let mut d = self.sget();
        d.push_str(o.as_str().slice(decl, o.len()));
        o.truncate(mark);
        let ok = self.mg.ctype(m, t, &d, o);
        self.sput(d);
        return ok;
    }

    pub(module) fn is_view_mut(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        return self.is_prelude(it.module, it.decl, "SliceMut");
    }

    pub(module) fn restrict_param(self: &mut Self, b: &ir::CoreBody, l: u32) bool {
        if l < b.returns || l >= b.returns + b.args {
            return false;
        }
        let mut rm = b.module;
        let mut rt = b.local(l).ty;
        self.rty(b, rt, &mut rm, &mut rt);
        let py = *self.p().module_ast_const(rm).type_at(rt);
        return py.kind == TypeKind::TYPE_REFERENCE && py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && !b.local(l).is_mutable && !self.mg.is_zst(
            rm,
            py.as_data.elem,
        );
    }

    pub(module) fn same_resolved_elem(self: &Self, am: ModuleId, ae: TypeId, cm: ModuleId, ce: TypeId) bool {
        let mut aem = am;
        let mut aet = ae;
        let _ = self.mg.resolve(am, ae, &mut aem, &mut aet);
        let mut cem = cm;
        let mut cet = ce;
        let _ = self.mg.resolve(cm, ce, &mut cem, &mut cet);
        return aem == cem && aet == cet;
    }

    fn same_type_as(self: &Self, b: &ir::CoreBody, a: TypeId, c: TypeId, ptr_mode: bool) bool {
        if ptr_mode && (a == TYPE_NONE || c == TYPE_NONE) {
            return false;
        }
        let mut am = b.module;
        let mut at = a;
        self.rty(b, a, &mut am, &mut at);
        let mut cm = b.module;
        let mut ct = c;
        self.rty(b, c, &mut cm, &mut ct);
        if am == cm && at == ct {
            return true;
        }
        let ay = *self.p().module_ast_const(am).type_at(at);
        let cy = *self.p().module_ast_const(cm).type_at(ct);
        if ptr_mode {
            let aptr = ay.kind == TypeKind::TYPE_POINTER || ay.kind == TypeKind::TYPE_REFERENCE;
            let cptr = cy.kind == TypeKind::TYPE_POINTER || cy.kind == TypeKind::TYPE_REFERENCE;
            let mutq = TypeQualifier::TYPE_QUAL_MUT as u8;
            if !aptr || !cptr || ay.qualifier == mutq != (cy.qualifier == mutq) {
                return false;
            }
        } else if ay.kind != TypeKind::TYPE_ARRAY || cy.kind != TypeKind::TYPE_ARRAY || self.mg.arr_len(am, &ay) != self.mg.arr_len(
            cm,
            &cy,
        ) {
            return false;
        }
        return self.same_resolved_elem(am, ay.as_data.elem, cm, cy.as_data.elem);
    }

    pub(module) fn same_local_type(self: &Self, b: &ir::CoreBody, a: TypeId, c: TypeId) bool {
        return self.same_type_as(b, a, c, false);
    }

    pub(module) fn same_c_type(self: &Self, b: &ir::CoreBody, a: TypeId, c: TypeId) bool {
        return self.same_type_as(b, a, c, true);
    }

    pub(module) fn same_c_cast(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        return rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC && b.operand(rv.a).kind != ir::OP_CONST && self.same_c_type(
            b,
            b.operand(rv.a).ty,
            rv.target,
        );
    }

    pub(package) fn lspell(self: &Self, l: u32, dst: &mut String) {
        let c = (*self.sx_coal.at(l as usize)) as usize;
        let ln = self.sx_nm_len[c] as usize;
        if ln != 0 {
            let off = self.sx_nm_off[c] as usize;
            dst.push_str(self.sx_nm_pool.as_str().slice(off, off + ln));
        } else {
            dst.push_str("_");
            dst.push_u64(c as u64);
        }
    }

    pub(module) const fn compound_op(t: tt::TokenType) str<'static> {
        return switch t {
            Plus => "+=",
            Minus => "-=",
            Star => "*=",
            Slash => "/=",
            Percent => "%=",
            Ampersand => "&=",
            Pipe => "|=",
            Caret => "^=",
            LeftShift => "<<=",
            RightShift => ">>=",
            _ => "",
        };
    }

    pub(module) const fn c_binop(t: tt::TokenType) str<'static> {
        return switch t {
            Plus | PlusEqual => "+",
            Minus | MinusEqual => "-",
            Star | StarEqual => "*",
            Slash | SlashEqual => "/",
            Percent | PercentEqual => "%",
            Ampersand | AmpersandAmpersand | AmpersandEqual => "&",
            Pipe | PipePipe | PipeEqual => "|",
            Caret | CaretEqual => "^",
            LeftShift | LeftShiftEqual => "<<",
            RightShift | RightShiftEqual => ">>",
            EqualEqual => "==",
            BangEqual => "!=",
            LessThan => "<",
            LessThanEqual => "<=",
            GreaterThan => ">",
            GreaterThanEqual => ">=",
            _ => "",
        };
    }

    pub(module) const fn folded_address(self: &Self, b: &ir::CoreBody, base: u32) ir::PlaceId {
        let r = *self.sx_coal.at(base as usize);
        let d = *self.sx_inline.at(r as usize);
        if d == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let rv = b.rvalue(d);
        if rv.kind != ir::RV_REF && rv.kind != ir::RV_ADDR {
            return ir::IR_NONE;
        }
        return rv.a;
    }

    pub(module) fn agg_has_array_field(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                continue;
            }
            let op = b.operand(opid);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                continue;
            }
            let y = self.rty_y(b, op.ty);
            if y.kind == TypeKind::TYPE_ARRAY {
                return true;
            }
        }
        return false;
    }

    pub(module) fn vec_ty(self: &Self, b: &ir::CoreBody, t: TypeId, n: &mut i64, bt: &mut BuiltinType) bool {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if !y.is_vec() {
            return false;
        }
        *n = self.mg.arr_len(rm, &y);
        if y.kind == TypeKind::TYPE_SIMD {
            let mut em = rm;
            let mut et = y.as_data.arr.elem;
            let _ = self.mg.resolve(rm, y.as_data.arr.elem, &mut em, &mut et);
            *bt = self.p().module_ast_const(em).type_at(et).builtin();
        }
        return *n > 0;
    }

    pub(module) fn vec_rv(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let k = rv.kind;
        let unary = k == ir::RV_UNARY && (rv.b == tt::TokenType::Minus as u32 || rv.b == tt::TokenType::Tilde as u32);
        return k == ir::RV_SIMD || (k == ir::RV_BINARY || unary || k == ir::RV_CAST && rv.b == ir::CAST_NUMERIC) && rv.target != TYPE_NONE && self.rty_y(
            b,
            rv.target,
        ).kind == TypeKind::TYPE_SIMD;
    }

    pub(module) fn peel_refs_in(self: &Self, rm: &mut ModuleId, rt: &mut TypeId, fallback: bool) u32 {
        let mut levels: u32 = 0;
        while levels < 4 {
            let y = *self.p().module_ast_const(*rm).type_at(*rt);
            if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            let mut nm = *rm;
            let mut nt = y.as_data.elem;
            if self.mg.resolve(*rm, y.as_data.elem, &mut nm, &mut nt) {
                *rm = nm;
                *rt = nt;
            } else if fallback {
                *rt = y.as_data.elem;
            } else {
                break;
            }
            levels += 1;
        }
        return levels;
    }

    pub(module) fn peel_refs(self: &Self, rm: &mut ModuleId, rt: &mut TypeId) u32 {
        return self.peel_refs_in(rm, rt, false);
    }

    pub(module) fn bin_op_ty(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, rm: &mut ModuleId, rt: &mut TypeId) bool {
        let op = b.operand(opid);
        *rm = b.module;
        *rt = op.ty;
        self.rty(b, op.ty, rm, rt);
        let y = *self.p().module_ast_const(*rm).type_at(*rt);
        if y.kind == TypeKind::TYPE_REFERENCE {
            let em = *rm;
            let mut nm = em;
            let mut nt = y.as_data.elem;
            if self.mg.resolve(em, y.as_data.elem, &mut nm, &mut nt) {
                *rm = nm;
                *rt = nt;
                return true;
            }
        }
        return false;
    }

    pub(module) fn arith_fn(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, bt: &mut BuiltinType) str<'static> {
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let _ = self.bin_op_ty(b, rv.a, &mut rm, &mut rt);
        let t = rv.c as tt::TokenType;
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return "";
        }
        *bt = y.builtin();
        if t != tt::TokenType::LeftShift && t != tt::TokenType::RightShift && t != tt::TokenType::LeftShiftEqual && t != tt::TokenType::RightShiftEqual {
            let ty = self.rty_y(b, rv.target);
            if ty.kind == TypeKind::TYPE_BUILTIN {
                *bt = ty.builtin();
            }
        }
        let op = switch t {
            Plus | PlusEqual => "add",
            Minus | MinusEqual => "sub",
            Star | StarEqual => "mul",
            Slash | SlashEqual => "div",
            Percent | PercentEqual => "rem",
            LeftShift | LeftShiftEqual => "shl",
            RightShift | RightShiftEqual => "shr",
            _ => "",
        };
        if op == "rem" && (*bt == BuiltinType::BT_F32 || *bt == BuiltinType::BT_F64) {
            return mbe::if_s(*bt == BuiltinType::BT_F32, "fmodf", "fmod");
        }
        let signed = int_signed(*bt);
        let narrow = *bt == BuiltinType::BT_U8 || *bt == BuiltinType::BT_U16;
        if op.len() == 0 || !signed && !bt_is_unsigned(*bt) {
            return "";
        }
        if op == "add" || op == "sub" || op == "mul" || op == "shl" && (signed || narrow) {
            return op;
        }
        let ro = b.operand(rv.b);
        if ro.kind == ir::OP_CONST {
            let c = b.constant(ro.data);
            let mut v: i64 = 0;
            if c.kind == ir::CK_INT && c.int_value(self.const_src(b, &c), &mut v) {
                if op == "div" || op == "rem" {
                    if v != 0 && !(signed && v == -1) {
                        return "";
                    }
                } else if v >= 0 && v < self.int_bits(*bt) {
                    return "";
                }
            }
        }
        return op;
    }

    pub(module) const fn int_bits(self: &Self, bt: BuiltinType) i64 {
        return switch bt {
            BT_I8 | BT_U8 => 8,
            BT_I16 | BT_U16 => 16,
            BT_I32 | BT_U32 => 32,
            BT_ISIZE | BT_USIZE => lay::target_for(self.p().arch).ptr as i64 * 8,
            _ => 64,
        };
    }

    pub(module) const fn const_src<'a>(self: &Self, b: &ir::CoreBody, c: &ir::Constant) str<'a> {
        let m = if c.item.node != NODE_NONE {
            c.item.module
        } else {
            b.module
        };
        return self.p().modules.at(m as usize).source.as_str();
    }

    pub(module) const fn int_suffix(self: &Self, bt: BuiltinType) str<'static> {
        if bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_U16 || bt == BuiltinType::BT_U32 || bt == BuiltinType::BT_USIZE && lay::target_for(
            self.p().arch,
        ).ptr == 4 {
            return "U";
        }
        return mbe::if_s(bt_is_unsigned(bt), "ULL", "LL");
    }

    pub(module) fn is_f32(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        return self.int_builtin(b, t) == BuiltinType::BT_F32;
    }

    pub(module) fn int_builtin(self: &Self, b: &ir::CoreBody, t: TypeId) BuiltinType {
        if t == TYPE_NONE {
            return BT_VOID;
        }
        let y = self.rty_y(b, t);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return BT_VOID;
        }
        return y.builtin();
    }

    pub(module) fn recv_inst(self: &Self, b: &ir::CoreBody, t: TypeId, tgt: DefId, rpm: &mut ModuleId) TyInstance {
        let mut cm = b.module;
        let mut cur = t;
        let mut guard = 0;
        while cur != TYPE_NONE && guard < 8 {
            let mut rm = cm;
            let mut rt = cur;
            if !self.mg.resolve(cm, cur, &mut rm, &mut rt) {
                break;
            }
            cm = rm;
            cur = rt;
            let a = self.p().module_ast_const(cm);
            let y = *a.type_at(cur);
            if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                cur = y.as_data.elem;
                guard += 1;
                continue;
            }
            let mut it = TyInstance {};
            if a.targs_of(cur, &mut it) && it.module == tgt.module && it.decl == tgt.node {
                *rpm = cm;
                return it;
            }
            break;
        }
        return TyInstance { decl: NODE_NONE };
    }

    pub(package) const fn fn_ret_ty(self: &Self, m: ModuleId, fnid: NodeId) TypeId {
        let a = self.p().module_ast_const(m);
        let rs = a.ext(fnid).function.returns;
        if rs.len != 1 {
            return TYPE_NONE;
        }
        let r0 = a.list(rs)[0];
        let tn = a.slot_type_node(r0);
        return a.type_of(tn);
    }

    pub(module) fn const_operand_i64(self: &Self, b: &ir::CoreBody, opid: ir::OperandId, out: &mut i64, depth: u32) bool {
        if depth > 8 || opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            if c.kind == ir::CK_BOOL {
                *out = c.val;
                return true;
            }
            return c.kind == ir::CK_INT && c.int_value(self.const_src(b, &c), out);
        }
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 || *self.sx_inline.at(pl.base as usize) == ir::IR_NONE {
            return false;
        }
        return self.const_rvalue_i64(b, *self.sx_inline.at(pl.base as usize), out, depth + 1);
    }

    fn const_rvalue_i64(self: &Self, b: &ir::CoreBody, rid: ir::RvalueId, out: &mut i64, depth: u32) bool {
        if depth > 8 {
            return false;
        }
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
            return self.const_operand_i64(b, rv.a, out, depth + 1);
        }
        if rv.kind == ir::RV_UNARY && rv.b as u8 == tt::TokenType::Bang as u8 {
            let mut a: i64 = 0;
            if self.const_operand_i64(b, rv.a, &mut a, depth + 1) {
                *out = (a == 0) as i64;
                return true;
            }
            return false;
        }
        if rv.kind != ir::RV_BINARY {
            return false;
        }
        let mut a: i64 = 0;
        let mut c: i64 = 0;
        if !self.const_operand_i64(b, rv.a, &mut a, depth + 1) || !self.const_operand_i64(b, rv.b, &mut c, depth + 1) {
            return false;
        }
        let t = rv.c as tt::TokenType;
        if t == tt::TokenType::EqualEqual {
            *out = (a == c) as i64;
        } else if t == tt::TokenType::BangEqual {
            *out = (a != c) as i64;
        } else if t == tt::TokenType::LessThan {
            *out = (a < c) as i64;
        } else if t == tt::TokenType::LessThanEqual {
            *out = (a <= c) as i64;
        } else if t == tt::TokenType::GreaterThan {
            *out = (a > c) as i64;
        } else if t == tt::TokenType::GreaterThanEqual {
            *out = (a >= c) as i64;
        } else if t == tt::TokenType::AmpersandAmpersand {
            *out = (a != 0 && c != 0) as i64;
        } else if t == tt::TokenType::PipePipe {
            *out = (a != 0 || c != 0) as i64;
        } else {
            return false;
        }
        return true;
    }

    pub(module) const fn assert_helpers_claim(self: &mut Self, bit: u8) bool {
        if (self.assert_helpers & bit) != 0u8 {
            return false;
        }
        self.assert_helpers |= bit;
        return true;
    }

    pub(module) fn push_global_arg(self: &mut Self, o: &mut String) {
        let g = self.p().prelude_lookup("Global", true);
        self.mg.mark_used(g.mid);
        self.mg.need_name(fnv("Global"), false);
        o.push_str("(Global *)&");
        self.sentinel(1, o);
    }

    pub(module) fn aux_mark(self: &mut Self, key: u64, own: ModuleId) {
        self.sh_aux_k.push(key);
        self.sh_aux_e.push(self.aux.len() as u32);
        self.aux_own.push(own);
    }

    pub(module) fn hdr_dep(self: &mut Self, own: ModuleId, name: str) {
        self.hdr_k.push(own);
        self.hdr_h.push(fnv(name));
    }

    pub(package) fn aux_replay(self: &mut Self, key: u64, own: ModuleId, text: str) {
        if key != 0 && !self.assert_helpers_claim((key >> 1) as u8) {
            return;
        }
        self.aux.push_str(text);
        self.aux_mark(key, own);
    }

    pub(module) fn user_type(self: &Self, m: ModuleId, t: TypeId, depth: u32) bool {
        if depth > 16 || t == TYPE_NONE {
            return true;
        }
        let a = self.p().module_ast_const(m);
        let y = *a.type_at(t);
        let k = y.kind;
        if k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_NEVER || k == TypeKind::TYPE_CONST || k == TypeKind::TYPE_CONST_EXPR {
            return false;
        }
        if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
            return self.user_type(m, y.as_data.elem, depth + 1);
        }
        if k == TypeKind::TYPE_ARRAY {
            return self.user_type(m, y.as_data.arr.elem, depth + 1);
        }
        if k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM {
            return !self.std_module(y.module);
        }
        if k == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            if !self.std_module(it.module) {
                return true;
            }
            for i in 0..it.n {
                if self.user_type(m, it.args[i as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        return true;
    }

    const fn std_module(self: &Self, m: ModuleId) bool {
        let pth = self.p().modules.at(m as usize).path.as_str();
        return pth.starts_with("std::") || pth.starts_with("__std::");
    }

    fn place_writable_c(self: &Self, b: &ir::CoreBody, place: ir::PlaceId) bool {
        let pl = b.place(place);
        let d = b.local(pl.base);
        if d.storage == ir::LS_STATIC_REF {
            return false;
        }
        let mut derefs: u32 = 0;
        for i in 0..pl.proj_len {
            if b.proj(pl.proj_start + i).kind == ir::PJ_DEREF {
                if i != 0 {
                    return false;
                }
                derefs += 1;
            }
        }
        if derefs == 0 {
            return true;
        }
        let y = self.rty_y(b, d.ty);
        return (y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER) && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
    }

    pub(module) fn ref_cast_needed(self: &mut Self, b: &ir::CoreBody, target: TypeId, place: ir::PlaceId) bool {
        if target == TYPE_NONE {
            return false;
        }
        let mut tm = b.module;
        let mut tt9 = target;
        self.rty(b, target, &mut tm, &mut tt9);
        let ty = *self.p().module_ast_const(tm).type_at(tt9);
        if ty.kind != TypeKind::TYPE_REFERENCE && ty.kind != TypeKind::TYPE_POINTER {
            return true;
        }
        if ty.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && !self.place_writable_c(b, place) {
            return true;
        }
        let mut em = tm;
        let mut et = ty.as_data.elem;
        let _ = self.mg.resolve(tm, ty.as_data.elem, &mut em, &mut et);
        let ek = self.p().module_ast_const(em).type_at(et).kind;
        if ek == TypeKind::TYPE_ARRAY && !self.mg.ptr_wraps(em, et) {
            return true;
        }
        let mut pm = b.module;
        let mut pt = b.place(place).ty;
        self.rty(b, pt, &mut pm, &mut pt);
        return em != pm || et != pt || self.mg.ptr_wraps(em, et);
    }

    pub(module) fn closure_has_array_cap(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        if rv.b == 0 {
            return false;
        }
        let cf = *self.p().module_ast_const(rv.item.module).closure_fact_ref(rv.item.node).unwrap();
        for i in 0..rv.b {
            let op = b.operand(b.oper_arg((rv.a + i) as usize));
            let by_ref = ((cf.mut_caps | cf.ref_caps) >> i as u64 & 1u64) != 0;
            if !by_ref && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.rty_y(b, op.ty).kind == TypeKind::TYPE_ARRAY {
                return true;
            }
        }
        return false;
    }

    pub(module) fn param_has_method_bound(self: &Self, m: ModuleId, gp: NodeId) bool {
        if gp == NODE_NONE {
            return true;
        }
        let a = self.p().module_ast_const(m);
        if a.at_const(gp).kind != NodeKind::NODE_GENERIC_PARAM {
            return true;
        }
        let bs = a.ext(gp).generic_param.bounds;
        for i in 0..bs.len {
            let bd = a.resolution_def(a.list(bs)[i as usize]);
            if bd.node == NODE_NONE || !self.p().is_prelude_item(bd, "Copy") && !self.p().is_prelude_item(bd, "Send") && !self.p().is_prelude_item(
                bd,
                "Sync",
            ) {
                return true;
            }
        }
        for w in 0..a.where_bounds.len() {
            let wb = *a.where_bounds.at(w);
            if a.resolution(a.at_const(wb.pred).as_data.where_predicate.ty) == gp {
                let wbs = a.at_const(wb.pred).as_data.where_predicate.bounds;
                for i in 0..wbs.len {
                    let bd = a.resolution_def(a.list(wbs)[i as usize]);
                    if bd.node == NODE_NONE || !self.p().is_prelude_item(bd, "Copy") && !self.p().is_prelude_item(
                        bd,
                        "Send",
                    ) && !self.p().is_prelude_item(bd, "Sync") {
                        return true;
                    }
                }
            }
        }
        return false;
    }
}

pub(module) fn ap_name(l: u32, o: &mut String) {
    o.push_str("__sc_ap");
    o.push_u64(l);
}

pub(module) fn split_views(s: &mut String, views: &Vector<usize>) {
    let mut k = views.len();
    while k != 0 {
        k -= 2;
        let a0 = views[k];
        let a1 = views[k + 1];
        let mut plain = true;
        for j in a0..a1 {
            let c = s.as_str().byte_at(j);
            if !(c >= 48 && c <= 57 || c >= 65 && c <= 90 || c >= 97 && c <= 122 || c == 95 || c == 46) {
                plain = false;
            }
        }
        let mut t = String::new();
        if !plain {
            t.push_str(")");
        }
        t.push_str(".ptr, ");
        if !plain {
            t.push_str("(");
        }
        t.push_str(s.as_str().slice(a0, a1));
        if !plain {
            t.push_str(")");
        }
        t.push_str(".len");
        s.insert_str(a1, &t);
        if !plain {
            s.insert_str(a0, "(");
        }
    }
}

pub(module) const fn ident_in(nm: str, v: &Map<u64, u64>) bool {
    return v.contains_key(&fnv(nm));
}

fn collect_ident_hashes(s: str, out: &mut Vector<u64>) {
    let mut i = 0 as usize;
    while i < s.len() {
        let c = s.byte_at(i);
        if c >= 48 && c <= 57 || c >= 65 && c <= 90 || c >= 97 && c <= 122 || c == 95 {
            let start = i;
            while i < s.len() {
                let d = s.byte_at(i);
                if d >= 48 && d <= 57 || d >= 65 && d <= 90 || d >= 97 && d <= 122 || d == 95 {
                    i += 1;
                } else {
                    break;
                }
            }
            out.push(fnv(s.slice(start, i)));
        } else {
            i += 1;
        }
    }
}

pub(package) const STR_LIT_MAX: usize = 4095;

pub(package) fn push_c_str_view(lit: str, dst: &mut String) {
    dst.push_str("{ (const uint8_t *)");
    dst.push_str(lit);
    dst.push_str(", sizeof(");
    dst.push_str(lit);
    dst.push_str(") - 1 }");
}

pub(package) fn push_c_str_data(bytes: str, dst: &mut String) {
    if bytes.len() > STR_LIT_MAX {
        dst.push_str("{ (const uint8_t[]){");
        push_c_byte_list(bytes, dst);
        dst.push_str("}, ");
        dst.push_u64(bytes.len() as u64);
        dst.push_str(" }");
        return;
    }
    let mut lit = String::from_str("\"");
    push_c_escaped(bytes, &mut lit);
    lit.push_str("\"");
    push_c_str_view(&lit, dst);
}

pub(module) fn push_c_byte_list(bytes: str, dst: &mut String) {
    for i in 0..bytes.len() + 1 {
        dst.push_str(mbe::if_s(i % 32 == 0, "\n    ", " "));
        if i == bytes.len() {
            dst.push_str("0\n");
        } else {
            dst.push_u64(bytes.byte_at(i));
            dst.push_str(",");
        }
    }
}

pub(package) fn str_const_bytes(raw: str, form: i64, tmp: &mut String, out: &mut String) {
    tok::str_const_bytes(raw, form, tmp, out);
}

pub(package) fn push_c_float_bits(v: u64, single: bool, dst: &mut String) {
    let mb: u32 = if single {
        23
    } else {
        52
    };
    let eb: u32 = if single {
        8
    } else {
        11
    };
    let sfx = pick(single, "f", "");
    let neg = (v >> mb + eb & 1) != 0;
    let ef = (v >> mb & (1u64 << eb) - 1) as i64;
    let m = v & (1u64 << mb) - 1;
    dst.push_str(
        if neg {
            "(-"
        } else {
            "("
        },
    );
    if ef == (1i64 << eb) - 1 {
        if m == 0 {
            dst.format_into("__builtin_inf{}()", sfx);
        } else {
            dst.format_into("__builtin_nan{}{}(\"0x", pick((m >> mb - 1 & 1) == 0, "s", ""), sfx);
            dst.push_hex(m & (1u64 << mb - 1) - 1, false);
            dst.push_str("\")");
        }
    } else {
        let digits = (mb + 3) / 4;
        dst.push_str(
            if ef == 0 {
                "0x0."
            } else {
                "0x1."
            },
        );
        let f = m << digits * 4 - mb;
        let mut k = digits;
        while k > 0 {
            k -= 1;
            let d = (f >> 4 * k & 0xF) as u8;
            dst.push_byte(
                if d < 10 {
                    b'0' + d
                } else {
                    b'a' + d - 10
                },
            );
        }
        let bias: i64 = (1i64 << eb - 1) - 1;
        dst.format_into(
            "p{}{}",
            if ef == 0 {
                1 - bias
            } else {
                ef - bias
            },
            sfx,
        );
    }
    dst.push_str(")");
}

pub(package) fn push_c_float_lit(txt: str, single: bool, dst: &mut String) {
    let n = txt.len();
    let mut t = txt;
    let mut sfx = "";
    if n > 3 && txt.slice(n - 3, n) == "f32" {
        t = txt.slice(0, n - 3);
        sfx = "f";
    } else if n > 3 && txt.slice(n - 3, n) == "f64" {
        t = txt.slice(0, n - 3);
    } else if single {
        sfx = pick(float_marked(txt), "f", ".0f");
    }
    for i in 0..t.len() {
        if t[i] != b'_' {
            dst.push_byte(t[i]);
        }
    }
    dst.push_str(sfx);
}

pub(package) fn push_c_number(txt: str, dst: &mut String) {
    let n = txt.len();
    if n > 2 && txt.byte_at(0) == 48 && (txt.byte_at(1) == 111 || txt.byte_at(1) == 98) {
        let shift: u64 = pick(txt.byte_at(1) == 111, 3u64, 1u64);
        let mut v: u64 = 0;
        let mut i: usize = 2;
        while i < n {
            let ch = txt.byte_at(i);
            if ch != 95 {
                if ch < 48 || ch > 55 {
                    break;
                }
                v = v << shift | (ch - 48) as u64;
            }
            i += 1;
        }
        dst.push_str("0x");
        dst.push_hex(v, false);
        return;
    }
    let hex = n > 2 && txt.byte_at(0) == 48 && (txt.byte_at(1) == 120 || txt.byte_at(1) == 88);
    let mut i: usize = 0;
    while i < n {
        let ch = txt.byte_at(i);
        let body = ch >= 48 && ch <= 57 || ch == 95 || ch == 46 || i < 2 && (ch == 120 || ch == 98 || ch == 111) || hex && (ch >= 97 && ch <= 102 || ch >= 65 && ch <= 70) || !hex && (ch == 101 || ch == 69 || ch == 43 || ch == 45);
        if !body {
            break;
        }
        if ch != 95 {
            dst.push_byte(ch);
        }
        i += 1;
    }
}

pub(package) const ASSERT_SRC_MAX: usize = 1000;

pub(module) fn push_assert_src(txt: str, mode: u8, dst: &mut String) {
    let mut n = txt.len();
    if n > ASSERT_SRC_MAX {
        n = ASSERT_SRC_MAX;
        while n > 0 && (txt.byte_at(n) & 0xC0) == 0x80 {
            n -= 1;
        }
    }
    if mode == ESC_C {
        push_c_escaped(txt.slice(0, n), dst);
    } else {
        push_fmt_escaped(txt.slice(0, n), mode == ESC_FMT, dst);
    }
    if n < txt.len() {
        dst.push_str("...");
    }
}

pub(module) const ESC_C: u8 = 0;
pub(module) const ESC_FMT: u8 = 1;
pub(module) const ESC_TEXT: u8 = 2;

pub(module) fn push_fmt_escaped(txt: str, pct: bool, dst: &mut String) {
    for i in 0..txt.len() {
        let b = txt.byte_at(i);
        if b == 37 && pct {
            dst.push_str("%%");
        } else if b == 34 {
            dst.push_str("\\\"");
        } else if b == 92 {
            dst.push_str("\\\\");
        } else if b == 10 {
            dst.push_str("\\n");
        } else if b < 32 {
            dst.push_str(" ");
        } else {
            dst.push_byte(b);
        }
    }
}

pub(package) fn push_c_asm_str(raw: str, dst: &mut String) {
    let tk = if raw.len() != 0 && raw.byte_at(0) == b'M' {
        tt::TokenType::MatchertextLiteral
    } else {
        tt::TokenType::StringLiteral
    };
    let mut tmp = String::new();
    let mut bytes = String::new();
    str_const_bytes(raw, tk as i64, &mut tmp, &mut bytes);
    dst.push_str("\"");
    push_c_escaped(&bytes, dst);
    dst.push_str("\"");
}

pub(package) fn asm_bytes(raw: str, dst: &mut String) {
    let tk = if raw.len() != 0 && raw.byte_at(0) == b'M' {
        tt::TokenType::MatchertextLiteral
    } else {
        tt::TokenType::StringLiteral
    };
    let mut tmp = String::new();
    str_const_bytes(raw, tk as i64, &mut tmp, dst);
}

pub(package) fn push_c_escaped(txt: str, dst: &mut String) {
    for i in 0..txt.len() {
        push_c_escaped_byte(txt.byte_at(i), dst);
    }
}

fn push_c_escaped_byte(b: u8, dst: &mut String) {
    if b == 34 {
        dst.push_str("\\\"");
    } else if b == 92 {
        dst.push_str("\\\\");
    } else if b == 10 {
        dst.push_str("\\n");
    } else if b == 13 {
        dst.push_str("\\r");
    } else if b == 9 {
        dst.push_str("\\t");
    } else if b >= 32 && b <= 126 {
        dst.push_byte(b);
    } else {
        dst.push_str("\\");
        dst.push_byte(48 + (b >> 6 & 7));
        dst.push_byte(48 + (b >> 3 & 7));
        dst.push_byte(48 + (b & 7));
    }
}

pub(module) const fn float_marked(t: str) bool {
    for i in 0..t.len() {
        let ch = t.byte_at(i);
        if ch == b'.' || ch == b'e' || ch == b'E' || ch == b'p' || ch == b'P' {
            return true;
        }
    }
    return false;
}

pub(module) fn clone_sfx_of(fs: cf::CpuFeatureSet, build: cf::CpuFeatureSet, dst: &mut String) {
    dst.push_str("__fs");
    let ws: [u64; 2] = [fs.w[0] & ~build.w[0], fs.w[1] & ~build.w[1]];
    for w in ws {
        for k in 0..16 {
            dst.push_byte("0123456789abcdef"[(w >> (60 - 4 * k) as u64 & 15) as usize]);
        }
    }
}

pub(module) const fn def_fp(d: DefId) u64 {
    return (0xcbf29ce484222325u64 ^ (d.module as u64 << 32 | d.node as u64)).wrapping_mul(1099511628211u64);
}

pub(module) const fn int_signed(bt: BuiltinType) bool {
    return bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE;
}

// Per-local mask-fusion state tracked by `lf_scan` (`u` lane scalar type, lane count `n`, and plan).
pub(module) struct LfMask {
    pub(package) state: u8,
    pub(package) u: BuiltinType,
    pub(package) n: i64,
    pub(package) pl: sp::Plan,
}

pub(module) const fn lf_none() LfMask {
    return LfMask { state: LF_NONE, u: BT_VOID, n: 0, pl: sp::Plan { form: sp::PF_SCALAR } };
}

pub(module) const LF_NONE: u8 = 0;
pub(module) const LF_LANES: u8 = 1;
pub(module) const LF_BITS: u8 = 2;

pub(module) const fn tok_op(t: tt::TokenType) u32 {
    return switch t {
        Plus => ir::OP_ADD,
        Minus => ir::OP_SUB,
        Star => ir::OP_MUL,
        Slash => ir::OP_DIV,
        Percent => ir::OP_REM,
        Ampersand => ir::OP_AND,
        Pipe => ir::OP_OR,
        Caret => ir::OP_XOR,
        LeftShift => ir::OP_SHL,
        RightShift => ir::OP_SHR,
        _ => ir::OP_COUNT,
    };
}

pub(module) const fn lane_mask_bt(bt: BuiltinType) BuiltinType {
    return switch bt {
        BT_I8 | BT_U8 => BT_U8,
        BT_I16 | BT_U16 => BT_U16,
        BT_I32 | BT_U32 | BT_F32 => BT_U32,
        _ => BT_U64,
    };
}
