// Core IR to LIR. The C emitter calls `body` after it renders a function or closure body, with its
// substitutions still bound, so the lowering reads every type, layout and symbol the C path read.
// A scalar local whose address the body never takes becomes SSA values (Braun et al., "Simple and
// Efficient Construction of Static Single Assignment Form", CC 2013, with the whole CFG known: a
// phi is a parameter of its block, and the trivial ones go at the end); any other local is a stack
// slot, or the memory a parameter or the result points at. Checks become branches to one cold
// `panic` block per message and location. Aggregates pass as pointers to copies the callee owns,
// an aggregate result through a pointer the caller passes last.
import lir::ir as *;
import ast::ast as *;
import emit::cemit as cbe;
import emit::mangle as mbe;
import ir::core as irc;
import ir::cpu_features as cf;
import ir::inline as inl;
import ir::interp as iri;
import ir::layout as lay;
import lexer::token as tok;
import lexer::token_type as tt;
import module::loader as loader;
import target::table as tgt;
import target::intrin as intrin;
import utils::names as nm;
import utils::opt_report as optr;
import std::float as fl;
import lir::verify as lv;
import lir::print as lp;
import lir::eval as le;
import lir::ct as lct;
import stdlib;
import ir::print as irp;
import bindgen::bindgen as bg;
import typechecker::render as rnd;
import std::parallel::sync as psync;

/// The byte that holds the level of `simd_levels` the native copies run at: 0 (the build's features) until
/// the registry's constructor sets it (`driver::emit::native_registry`).
const SIMD_LV: str = "__sc_simd_lv";
// The prefix of a body's counter symbol under `counts`, before the body's own name: no symbol a source
// names holds the dot.
const COUNTER_PREFIX: str = "__sc_bc.";
// The prefix of a `likely`/`unlikely` site's counter symbol under `branch_hints`.
const BH_PREFIX: str = "__sc_bh.";

// A block a profile shows running at most once per this many entries of its function is unlikely
// (`Lower::profile_blocks`).
const PROF_COLD: u64 = 64;

// Value classes of a type.
const VC_ZST: u8 = 0; // no storage: unit, void, never, zero-sized
const VC_SCALAR: u8 = 1;
const VC_MEM: u8 = 2;

// A type as the lowering sees it.
struct TyI {
    pub(package) cls: u8,
    pub(package) mty: u8, // the machine type of a scalar
    pub(package) size: u32,
    pub(package) align: u32,
}

extend TyI as Copy {}

// Local kinds.
const LK_VAR: u8 = 0; // SSA variable `var`
const LK_MEM: u8 = 1; // memory at `addr` (a slot address, a parameter, the result pointer)
// `share_plan` takes at most SHARE_MAX locals.
const SHARE_MAX: usize = 64;
const LK_ZST: u8 = 2;
const LK_STATIC: u8 = 3; // an item's storage: `addr` filled on first use
const LK_CAP: u8 = 4; // a closure capture: env field `var` (its offset); by pointer when `byref`
// The member lists `Lower::give_fields` keeps: one per nesting level of the callers.
const FIELD_LISTS: usize = 16;

struct LInfo {
    pub(package) kind: u8,
    pub(package) byref: bool,
    pub(package) ti: TyI,
    pub(package) var: u32,
    pub(package) addr: Value,
}

extend LInfo as Copy {}

// A phi: a parameter of core block `blk` for variable `var`; its operands, one per predecessor
// of `blk`, from `ops` in `phi_ops`.
struct Phi {
    pub(package) blk: u32,
    pub(package) var: u32,
    pub(package) ty: u8,
    pub(package) ops: u32,
    pub(package) nops: u32,
    pub(package) repl: Value, // the value it is replaced by, VNONE while live
}

extend Phi as Copy {}

// A draft edge: to LIR block `to`; from core block `src` into core block `dst` (NONE for an edge
// inside one core block's chain or into a panic block).
struct DEdge {
    pub(package) to: u32,
    pub(package) src: u32,
    pub(package) dst: u32,
}

extend DEdge as Copy {}

// The draft value of phi `k`.
const PHI_TAG: u32 = 0x40000000;

/// A body the lowering refused: its symbol and the reason.
pub(package) struct LFail {
    pub(package) sym: String,
    pub(package) why: str<'static>,
}

/// A test function lowered: its symbol and its declaration, for the CTFE comparison.
pub(package) struct LTest {
    pub(package) sym: String,
    pub(package) m: ModuleId,
    pub(package) node: NodeId,
}

// The step budgets of the evaluator check: CTFE's per test (`probe_tests`) and the evaluator's
// (`ctfe_agrees`). The evaluator takes up to 1.4x CTFE's steps for a run both finish.
const CTFE_PROBE_STEPS: u32 = 1 << 18;
const EVAL_STEPS: u64 = 1 << 21;
// `Lower::frozen` enters at most FROZEN_DEPTH nested aggregates.
const FROZEN_DEPTH: u32 = 8;
// A preemption tick's cold path runs once in 2048 ticks. The counter holds the ticks left in its high
// 11 bits (a count of 2048 wraps to 0): a tick takes TICK_STEP off, and the cold path runs when the
// counter is 0, which a subtraction and one branch on its result test.
const TICK_SHIFT: u64 = 21;
const TICK_STEP: u64 = 1 << TICK_SHIFT;

/// How CTFE ended test `(m, node)`: its trap kind (`ir::interp::IT_TRAP_*`), the message, and the
/// line and column of the test's statement that trapped.
pub(package) struct CtfeRes {
    pub(package) m: ModuleId,
    pub(package) node: NodeId,
    pub(package) kind: u8,
    pub(package) msg: String, // a copy: the trap's text lives in the interpreter's memory, which the next run reuses
    pub(package) line: u32,
    pub(package) col: u32,
    pub(package) ffi: bool, // the run stopped at an extern function CTFE does not model
    pub(package) panics: bool, // `@test(should_panic)`
}

/// Run each test `(m, node)` of `tests` under CTFE, before the function syntax is released.
pub(package) fn probe_tests(pk: *const loader::Package, tests: &Vector<u64>, panics: &Vector<bool>) Vector<CtfeRes> {
    let mut out = Vector::<CtfeRes>::with_capacity(tests.len());
    if tests.len() == 0 {
        return out;
    }
    let mut it = iri::interp_new(pk);
    // Every module is typed: the conformance and method lookups memoize, as the emission's do.
    it.all_typed = true;
    // Of the math and std tests CTFE finishes in its default budget, 18 of 626 take more steps; a run to
    // that budget costs 8x more.
    it.max_steps = CTFE_PROBE_STEPS;
    for i in 0..tests.len() {
        let m = (tests[i] >> 32) as ModuleId;
        let n = tests[i] as NodeId;
        let k = it.probe_test(m, n);
        let mut r = CtfeRes {
            m: m,
            node: n,
            kind: k,
            msg: String::from_str(it.trap),
            line: 0,
            col: 0,
            ffi: it.ffi,
            panics: panics[i],
        };
        if k != iri::IT_TRAP_NONE {
            line_col(unsafe (*pk).modules.at(m as usize).source.as_str(), it.trap_span.start, &mut r.line, &mut r.col);
        }
        out.push(r);
    }
    return out;
}

/// The lowering of one emitter's bodies into its package.
pub(package) struct Lower {
    pub(package) pkg: Package,
    pub(package) fails: Vector<LFail>,
    pub(package) tests: Vector<LTest>,
    /// The function symbols lowered since the last `claim`.
    pend: Vector<u32>,
    pend_c: str<'static>, // what in them no object defines (a C header's constant, an intrinsic), else empty
    pend_dyn: Vector<u64>, // what they add to `Package::dyn_used`
    pend_name: String, // the C name `pend_c` is about
    fails_seen: usize, // `fails` at the last claim
    /// The units a C chunk without a LIR body landed in, which do not compile, and why.
    pub(package) conly: Vector<u32>,
    pub(package) conly_why: Vector<String>,
    /// The CTFE outcome of each test (`probe_tests`) the check compares the evaluator's with.
    pub(package) ctfe: Vector<CtfeRes>,
    /// The build wraps on integer overflow (a profile without overflow checks).
    pub(package) wrap: bool,
    /// Accesses of typed places carry their type tags (`MEM_TBAA`, `-fstrict-aliasing`).
    pub(package) strict: bool,
    /// Each body counts the executions of each of its Core IR blocks (`-fblock-counts`): `ctr`,
    /// `count_block`.
    pub(package) counts: bool,
    /// Each `likely`/`unlikely` hint counts runtime hits and misses (`-fbranch-hint-check`).
    pub(package) branch_hints: bool,
    /// In-process statistical CPU sampler (`-fsample-profile`): `main` calls `__sc_sp_init` and `atexit(__sc_sp_dump)`.
    pub(package) sample_profile: bool,
    /// Upgrade Relaxed atomic loads (and CAS failure loads) to Acquire (`-frelaxed-acquire` / `-fno-weak-relaxed-atomics`).
    pub(package) relaxed_acquire: bool,
    /// Module id of `std::rt::counts` (-1 when absent): skipped by `count_block` so the runtime never counts itself.
    pub(package) rt_counts_mod: i32,
    /// Module id of `std::rt::branch_hints` (-1 when absent): skipped by branch-hint instrumentation.
    pub(package) rt_branch_hints_mod: i32,
    /// Module id of `std::rt::sampler` (-1 when absent): skipped by block-count and branch-hint instrumentation.
    pub(package) rt_sampler_mod: i32,
    /// The training runs' block counts by function (`SC_PROFILE_USE`, `profile_parse`): a block they never
    /// entered, of a function that ran, is unlikely (`profile_blocks`).
    pub(package) prof: Map<u64, Vector<u64>>,
    /// The file `SC_PROFILE_USE` names does not read.
    pub(package) prof_bad: bool,
    /// Bodies lowered and refused.
    pub(package) nbodies: u64,
    err: str<'static>,
    dump: String, // `SC_LIR_DUMP`: the body (or refusal reason) whose refusal prints its Core IR
    dbg: bool, // lowering the body `dump` names: report where it fails
    // ---- per body ----
    ctr: u32, // the body's counter symbol under `counts`, else NONE
    m: ModuleId,
    file: u32,
    fids: Vector<u32>, // per module, its source's file id (`file_of`; NONE: not yet)
    b: Body,
    li: Vector<LInfo>,
    cc: LCaches,
    // The classes of the types that name a parameter, per set of bindings (`env_of`: the bindings and the
    // macro mode, by content, as an id into `tg_envs`): an instance body asks for each of its types many
    // times, under a few sets (`ty`). `tg_gen` and `tg_mg` name the mangler state `tg_env` was found for.
    tg: Vector<Map<u64, TyI>>,
    tg_ids: Map<u64, Vector<u32>>,
    tg_envs: Vector<Vector<mbe::MSub>>,
    tg_mac: Vector<bool>,
    tg_gen: u64,
    tg_mg: usize,
    tg_env: u32,
    // The function symbols whose item's attributes a reference stated (`ref_attrs`).
    attr_seen: Set<u32>,
    fenum: EnumL, // the shape the last `decl_fields` of an enum placed
    // Per local of the body, whether a `TM_DROP` drops it (`share_plan`): its drop runs after its
    // `ST_STORAGE_DEAD`, which drop elaboration puts before the drop.
    dropped: Vector<bool>,
    // `placed`'s members, a stack: each query appends its own above its callers' and truncates back.
    lms: Vector<lay::MemberAt>,
    bm: ModuleId, // the module of the body being lowered: the pool grounded member types go to
    fl_depth: u32, // the nesting of `fields_layout`
    pmty: u8, // `arg_mode`: the machine type of the parameter's scalar type, T_NONE when unknown
    psgn: bool, // `arg_mode`: the parameter's scalar type is signed
    ind_m: ModuleId, // `arg_mode` of an indirect call: the callee's type, in `ind_m`; TYPE_NONE for a
    ind_t: TypeId, // direct call
    binds: Vector<mbe::MSub>, // scratch: a generic callee's bindings
    td: Tidy, // scratch of `tidy`
    lays: Map<u64, u32>, // the body's layout records by content hash
    var_ty: Vector<u8>,
    spc: u32, // the safepoint counter's variable, NONE without one
    tick_val: Value, // last `tick(true)` result (proven 0 or 1), VNONE when none
    defs: Map<u64, Value>,
    cv: Vector<u64>, // per variable: view << 32 | its value at the current point, valid in view `view`
    view: u32, // the run of blocks lowered last, each the one predecessor of the next
    rpo: Vector<u32>, // per core block (and the virtual entry, 0): its position in `order` plus one
    idom: Vector<u32>, // per core block (and the virtual entry): its immediate dominator
    hdr_before: Vector<u32>, // per position: the loop headers (a predecessor not before them) before it
    wpos: Vector<Vector<u32>>, // per variable: the positions of the blocks that write it, ascending
    phis: Vector<Phi>,
    phi_ops: Vector<Value>,
    lblk: Vector<u32>, // per core block: its LIR block, NONE when unreachable
    npred: Vector<u32>, // per core block (and the virtual entry): predecessor range in `preds`
    preds: Vector<u32>,
    sat: Vector<u32>, // per core block: successor range in `sl` (`cfg`), unreachable blocks too
    sl: Vector<u32>,
    // The body's branch hints (`likely`, `unlikely`): value << 1 | 1 for a likely value, 0 for an unlikely one.
    hints: Vector<u64>,
    edges: Vector<DEdge>,
    cur: u32, // the core block being lowered (`virt` in the entry block)
    virt: u32,
    panics: Map<u64, u32>,
    pan_list: Vector<u64>, // block << 32 | message, with the location in `pan_loc`
    pan_loc: Vector<u32>,
    sym_map: Map<u32, u32>,
    zeros: Map<u32, Value>, // per type: its zero in the entry block
    loc: u32, // the location of the statement being lowered
    loc_m: ModuleId, // `loc_at`'s last module and line index there
    loc_line: u32,
    ret_ptr: Value, // the result memory of an aggregate or multi-value result
    env: Value, // a closure's env pointer
    noret: bool,
    scratch: Vector<u32>,
    sbuf: String,
    escaped: Vector<bool>, // per local: its address escapes
    fresh: u32, // the local whose storage the block's last statement makes live (NONE: none)
    order: Vector<u32>, // the reachable core blocks in reverse postorder
    opt: bool, // the LIR optimizer runs on the body (`loader::Package::lir_opt`)
    ret_off: Vector<u32>, // per result of a multi-value body: its offset in the result memory
    str_len: u64, // the length of the string `str_data` placed last
    hint: TyI, // the type an untyped constant operand takes: its destination's
    upack: Map<u32, u64>, // per untyped local a call fills: its layout (NONE: zero-sized) << 32 | its offsets in `uoffs`
    uoffs: Vector<u32>,
    ls: LScratch, // the bodies' scratch the lowering reuses
    lent: bool, // it holds a cache set `swap_caches` gave it, to give back at the next call
    rep_fn: String, // current function symbol name for `--opt-report`
    rep_batch: Vector<optr::Entry>,
    bh_fn: String, // current function symbol name for `-fbranch-hint-check`
    bh_seq: u32, // per-function ordinal of `likely`/`unlikely` sites
    bh_skip: bool, // true inside `std::rt::branch_hints` and internal helpers
    // Reused scratch for `ref_sig` (avoids per-symbol Body/Map/Vector allocations).
    rs_pts: Vector<TypeId>,
    rs_rts: Vector<TypeId>,
    rs_ptys: Vector<u32>,
    rs_body: Body,
    rs_lays: Map<u64, u32>,
    rs_offs: Vector<u32>,
    // Cached prelude DefIds for `str`, `Slice`, `SliceMut`, `Vector` (avoids per-param map probes).
    pre_defs_init: bool,
    str_def_mod: ModuleId,
    str_def_node: NodeId,
    slice_def_mod: ModuleId,
    slice_def_node: NodeId,
    slicemut_def_mod: ModuleId,
    slicemut_def_node: NodeId,
    vec_def_mod: ModuleId,
    vec_def_node: NodeId,
}

extend Lower {
    pub(package) fn new(ptr_bytes: u32, wrap: bool) Lower {
        return Lower {
            pkg: Package::new(ptr_bytes),
            wrap: wrap,
            rt_counts_mod: -1,
            rt_branch_hints_mod: -1,
            rt_sampler_mod: -1,
            ctr: NONE,
            dump: stdlib::get_env("SC_LIR_DUMP").unwrap_or(String::new()),
            b: Body::new(),
            cc: LCaches::new(),
            tg_env: NONE,
            ind_t: TYPE_NONE,
            spc: NONE,
            tick_val: VNONE,
            loc_line: NONE,
            ret_ptr: VNONE,
            env: VNONE,
            fresh: NONE,
            hint: TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 },
            rs_body: Body::new(),
            str_def_node: NODE_NONE,
            slice_def_node: NODE_NONE,
            slicemut_def_node: NODE_NONE,
            vec_def_node: NODE_NONE,
        };
    }

    // The package and a module's syntax: the emitter only reads them, so they outlive its borrows.
    const fn p(c: &cbe::CEmit) &'static loader::Package {
        return unsafe &*c.pkg;
    }

    const fn ast(c: &cbe::CEmit, m: ModuleId) &'static Ast {
        return Lower::p(c).module_syntax(m);
    }

    // The file id of module `m`'s source, added once.
    fn file_of(self: &mut Self, c: &cbe::CEmit, m: ModuleId) u32 {
        // Each step adds one module's entry.
        while self.fids.len() <= m as usize {
            self.fids.push(NONE);
        }
        if self.fids[m as usize] == NONE {
            self.fids[m as usize] = self.pkg.add_file(&Lower::p(c).modules.at(m as usize).file);
        }
        return self.fids[m as usize];
    }

    // The cache key of concrete type `(m, t)`: a final id alone, the same type in every module
    // (`Ast::type_at`); a provisional one with its module.
    const fn tkey(c: &cbe::CEmit, m: ModuleId, t: TypeId) u64 {
        if (t & TYPE_PROV) == 0 && Lower::ast(c, m).gt.p != null {
            return 1u64 << 63 | t as u64;
        }
        return m as u64 << 32 | t as u64;
    }

    const fn ptr_int(self: &Self) u8 {
        return ast::pick(self.pkg.ptr_bytes == 8, T_I64, T_I32);
    }

    const fn fail(self: &mut Self, why: str<'static>) bool {
        if self.err.len() == 0 {
            self.err = why;
        }
        return false;
    }

    // ---- Types ----

    // The type `(m, t)` under the active substitutions.
    fn ty(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, out: &mut TyI) bool {
        if t == TYPE_NONE {
            *out = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
            return true;
        }
        let key = Lower::tkey(c, m, t);
        switch self.cc.tcache.get(&key) {
            Some(v) => {
                *out = *v;
                return true;
            },
            None => {},
        }
        // A type naming a parameter means what the bindings in place make it (`tg`).
        let env = self.env_of(c);
        switch self.tg[env as usize].get(&key) {
            Some(v) => {
                *out = *v;
                return true;
            },
            None => {},
        }
        if !self.ty_raw(c, m, t, out) {
            return false;
        }
        if Lower::same_in_every_body(c, m, t) {
            self.cc.tcache.insert(key, *out);
        } else if self.env_of(c) == env {
            self.tg.index_mut(env as usize).insert(key, *out);
        }
        return true;
    }

    // The id of the bindings in place and the macro mode (`tg_envs`), by content: found again only when the
    // mangler's bindings changed (`Mangler::subs_gen`).
    fn env_of(self: &mut Self, c: &cbe::CEmit) u32 {
        let mg = ((&c.mg) as *const mbe::Mangler) as usize;
        let gen = c.mg.subs_gen();
        if gen == self.tg_gen && mg == self.tg_mg && self.tg_env != NONE {
            return self.tg_env;
        }
        let subs = &c.mg.subs;
        let mac = c.mg.macro_on;
        let mut h = 0xCBF29CE484222325u64 ^ mac as u64;
        for i in 0..subs.len() {
            let s = subs[i];
            h = (h ^ s.pm as u64 << 48 ^ s.pnode as u64 << 16 ^ s.lim as u64).wrapping_mul(0x100000001B3);
            h = (h ^ s.am as u64 << 32 ^ s.at as u64).wrapping_mul(0x100000001B3);
        }
        let mut id = NONE;
        if let Some(ids) = self.tg_ids.get(&h) {
            for j in 0..ids.len() {
                let e = &self.tg_envs[ids[j] as usize];
                let mut same = self.tg_mac[ids[j] as usize] == mac && e.len() == subs.len();
                for i in 0..subs.len() {
                    if !same {
                        break;
                    }
                    let (x, y) = (e[i], subs[i]);
                    same = x.pm == y.pm && x.pnode == y.pnode && x.am == y.am && x.at == y.at && x.lim == y.lim;
                }
                if same {
                    id = ids[j];
                    break;
                }
            }
        }
        if id == NONE {
            id = self.tg_envs.len() as u32;
            self.tg_envs.push(mbe::subs_copy(subs));
            self.tg_mac.push(mac);
            self.tg.push(Map::<u64, TyI>::new());
            if let Some(ids) = self.tg_ids.get_mut(&h) {
                ids.push(id);
            } else {
                let mut v = Vector::<u32>::new();
                v.push(id);
                self.tg_ids.insert(h, v);
            }
        }
        self.tg_gen = gen;
        self.tg_mg = mg;
        self.tg_env = id;
        return id;
    }

    // Whether type `(m, t)` means one thing in every body: a concrete type other than a closure with
    // captures, whose environment holds the types the enclosing instance binds (one closure type, the
    // closure node's, in every instance).
    fn same_in_every_body(c: &mut cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let a = Lower::ast(c, m);
        if !a.type_concrete(t) {
            return false;
        }
        let y = *a.type_at(t);
        if y.kind != TypeKind::TYPE_FUNCTION || y.fn_sig() {
            return true;
        }
        let mut tys = Vector::<TypeId>::new();
        let mut by_ref: u64 = 0;
        return !Lower::ast(c, y.module).closure_env(y.as_data.decl, &mut tys, &mut by_ref);
    }

    fn ty_raw(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, out: &mut TyI) bool {
        let mut rm = m;
        let mut rt = t;
        let mut env: usize = 0;
        if !c.mg.resolve_env(m, t, &mut rm, &mut rt, &mut env) {
            rm = m;
            rt = t;
            env = c.mg.subs.len();
        }
        let y = *Lower::ast(c, rm).type_at(rt);
        let pb = self.pkg.ptr_bytes;
        let ptr = TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb };
        if y.kind == TypeKind::TYPE_BUILTIN {
            let bt = y.builtin();
            *out = if bt == BuiltinType::BT_VOID {
                TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 }
            } else if bt == BuiltinType::BT_C32 {
                TyI { cls: VC_MEM, mty: T_NONE, size: 8, align: 4 }
            } else if bt == BuiltinType::BT_C64 {
                TyI { cls: VC_MEM, mty: T_NONE, size: 16, align: 8 }
            } else if bt == BuiltinType::BT_VALIST {
                let vb = tgt::callconv_of(Lower::p(c).build_target, Lower::p(c).arch).va_list_bytes as u32;
                TyI { cls: VC_MEM, mty: T_NONE, size: vb, align: pb }
            } else {
                let mt = self.builtin_mty(bt);
                TyI { cls: VC_SCALAR, mty: mt, size: type_bytes(mt, pb), align: type_bytes(mt, pb) }
            };
            return true;
        }
        if y.kind == TypeKind::TYPE_NEVER {
            *out = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            *out = ptr;
            return true;
        }
        if y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_SLICE {
            *out = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * pb, align: pb };
            return true;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let mut tys = Vector::<TypeId>::new();
            let mut by_ref: u64 = 0;
            if !y.fn_sig() && Lower::ast(c, y.module).closure_env(y.as_data.decl, &mut tys, &mut by_ref) {
                let h0 = c.mg.hide_from(env, rm, rt);
                let ok = self.mem_ty(c, rm, rt, out);
                c.mg.unhide(h0);
                return ok;
            }
            *out = ptr;
            return true;
        }
        if y.kind == TypeKind::TYPE_SIMD || y.kind == TypeKind::TYPE_MASK {
            let n = c.mg.arr_len(rm, &y);
            if n < 1 {
                return self.fail("vector-lanes");
            }
            if y.kind == TypeKind::TYPE_MASK {
                let mt = if n <= 8 {
                    T_I8
                } else if n <= 16 {
                    T_I16
                } else if n <= 32 {
                    T_I32
                } else {
                    T_I64
                };
                *out = TyI { cls: VC_SCALAR, mty: mt, size: type_bytes(mt, pb), align: type_bytes(mt, pb) };
                return true;
            }
            let mut el = TyI { cls: 0 };
            if !self.ty(c, rm, y.as_data.arr.elem, &mut el) || el.cls != VC_SCALAR || el.mty == T_PTR || is_vec(el.mty) {
                return self.fail("vector-lane-type");
            }
            let vt = vec_type(el.mty, n as u32);
            let lo = c.mg.layout_sub(rm, rt);
            if vt == T_NONE || !lo.ok {
                return self.fail("vector-type");
            }
            *out = TyI { cls: VC_SCALAR, mty: vt, size: lo.size as u32, align: lo.align as u32 };
            return true;
        }
        let bi = Lower::bare(c, rm, rt);
        if bi != 0 {
            let n = (bi & ~ast::ENUM_INT_SIGNED) as u32;
            *out = TyI {
                cls: VC_SCALAR,
                mty: ast::pick(n == 1, T_I8, ast::pick(n == 2, T_I16, T_I32)),
                size: n,
                align: n,
            };
            return true;
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            // A C value (`@layout`): the scalar its header's typedef names, which C passes as that scalar
            // (a struct of it may travel otherwise: Microsoft x64), else memory of its layout, whose
            // leaves are unknown.
            if !self.mem_ty(c, rm, rt, out) {
                return false;
            }
            let k = Lower::p(c).opaque_cls.get(&(y.module as u64 << 32 | y.as_data.decl as u64));
            let cl = if k.is_some() {
                *k.unwrap()
            } else {
                bg::SC_NONE
            };
            let n = out.size;
            // A vector (`arm_neon.h`'s `int8x16_t`, `immintrin.h`'s `__m256`) of 2 or more lanes.
            let el = switch cl {
                bg::SC_V8 => T_I8,
                bg::SC_V16 => T_I16,
                bg::SC_V32 => T_I32,
                bg::SC_V64 => T_I64,
                bg::SC_VF32 => T_F32,
                bg::SC_VF64 => T_F64,
                _ => T_NONE,
            };
            let eb = ast::pick(el == T_NONE, 0u32, type_bytes(el, pb));
            let mt = if cl == bg::SC_INT && n <= 8 && (n & n - 1) == 0 {
                ast::pick(n == 8, T_I64, ast::pick(n == 4, T_I32, ast::pick(n == 2, T_I16, T_I8)))
            } else if cl == bg::SC_F32 && n == 4 {
                T_F32
            } else if cl == bg::SC_F64 && n == 8 {
                T_F64
            } else if eb != 0 && n >= 2 * eb && n / eb <= 64 && (n & n - 1) == 0 {
                vec_type(el, n / eb)
            } else {
                T_NONE
            };
            if mt != T_NONE && is_vec(mt) {
                // A register type's own alignment (`@value`): a vector lives in memory between uses.
                *out = TyI { cls: VC_SCALAR, mty: mt, size: n, align: out.align };
            } else if mt != T_NONE && out.align == n {
                *out = TyI { cls: VC_SCALAR, mty: mt, size: n, align: n };
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE {
            return self.mem_ty(c, rm, rt, out);
        }
        self.debug_ty(c, "type", rm, rt);
        return self.fail("type");
    }

    fn mem_ty(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, out: &mut TyI) bool {
        let mut lo = c.mg.layout_sub(rm, rt);
        let y = *Lower::ast(c, rm).type_at(rt);
        let fun = y.kind == TypeKind::TYPE_FUNCTION;
        if !lo.ok && y.kind == TypeKind::TYPE_ARRAY && !lo.big {
            // The layout engine sizes no `dyn` element: the element's class, repeated.
            let n = c.mg.arr_len(rm, &y);
            let mut ei = TyI { cls: 0 };
            if n < 0 || !self.ty(c, rm, y.as_data.arr.elem, &mut ei) {
                return false;
            }
            lo = lay::Layout { ok: true, size: n as u64 * ei.size as u64, align: ei.align };
        } else if !lo.ok && (!lo.unbound || fun) && !lo.big {
            // The layout engine sizes no `void` member (C erases one), nor a closure environment
            // capturing a parameter: the members' own layout.
            lo = self.fields_layout(c, rm, rt);
        }
        if !lo.ok || lo.size > 0x7FFFFFFF {
            self.debug_ty(c, "layout", rm, rt);
            return self.fail("layout");
        }
        if lo.size == 0 {
            *out = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: lo.align as u32 };
            return true;
        }
        *out = TyI { cls: VC_MEM, mty: T_NONE, size: lo.size as u32, align: lo.align as u32 };
        return true;
    }

    const fn builtin_mty(self: &Self, bt: BuiltinType) u8 {
        if bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_CHAR || bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_U8 {
            return T_I8;
        }
        if bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_U16 {
            return T_I16;
        }
        if bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_U32 {
            return T_I32;
        }
        if bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_U64 {
            return T_I64;
        }
        if bt == BuiltinType::BT_ISIZE || bt == BuiltinType::BT_USIZE {
            return self.ptr_int();
        }
        return ast::pick(bt == BuiltinType::BT_F32, T_F32, T_F64);
    }

    // The resolved type `(m, t)`.
    fn resolved(c: &cbe::CEmit, m: ModuleId, t: TypeId, rm: &mut ModuleId, rt: &mut TypeId) Ty {
        *rm = m;
        *rt = t;
        if !c.mg.resolve(m, t, rm, rt) {
            *rm = m;
            *rt = t;
        }
        return *Lower::ast(c, *rm).type_at(*rt);
    }

    // Whether `(m, t)` is a signed integer (an integer vector's lanes, a char not).
    fn signed(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = t;
        let mut y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_SIMD {
            y = Lower::resolved(c, rm, y.as_data.arr.elem, &mut rm, &mut rt);
        }
        if y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE {
            let bi = Lower::bare(c, rm, rt);
            return bi == 0 || (bi & ast::ENUM_INT_SIGNED) != 0;
        }
        if y.kind != TypeKind::TYPE_BUILTIN {
            return false;
        }
        let bt = y.builtin();
        return bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE;
    }

    // `lay::bare_int` of resolved `(rm, rt)` when it is a payload-less enum (an instance's declaration's),
    // else 0.
    fn bare(c: &cbe::CEmit, rm: ModuleId, rt: TypeId) u8 {
        let y = *Lower::ast(c, rm).type_at(rt);
        let mut d = DefId { module: y.module, node: y.as_data.decl };
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            d = DefId { module: it.module, node: it.decl };
        } else if y.kind != TypeKind::TYPE_ENUM {
            return 0;
        }
        let da = Lower::ast(c, d.module);
        if da.at_const(d.node).kind != NodeKind::NODE_ENUM || da.enum_has_payload(d.node) {
            return 0;
        }
        return lay::bare_int(Lower::p(c), d.module, d.node);
    }

    // The builtin of `(m, t)`, BT_VOID for another kind.
    fn builtin(c: &cbe::CEmit, m: ModuleId, t: TypeId) BuiltinType {
        if t == TYPE_NONE {
            return BT_VOID;
        }
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return BT_VOID;
        }
        return y.builtin();
    }

    // The name of the aggregate declaration of resolved `(rm, rt)` (an instance's generic one), "" else.
    fn agg_name(c: &cbe::CEmit, rm: ModuleId, rt: TypeId) str<'static> {
        let y = *Lower::ast(c, rm).type_at(rt);
        let mut dm = rm;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
        } else {
            return "";
        }
        let a = Lower::ast(c, dm);
        let n = a.at_const(dn);
        if n.kind != NodeKind::NODE_STRUCT && n.kind != NodeKind::NODE_ENUM {
            return "";
        }
        let sp = a.at_const(a.ext_name(dn)).as_data.name.text;
        return Lower::p(c).modules.at(dm as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
    }

    // Whether `(m, t)` is std's `Int<128>` or `UInt<128>`.
    fn int128(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let (gm, gt) = self.grounded(c, m, t);
        return c.mg.c128_kind(gm, gt) != 0;
    }

    // Whether `(m, t)` is `va_list` on System V AMD64, where C defines `va_list` as a 1-element array
    // (`struct __va_list_tag[1]`) that decays to a pointer when passed as a function parameter.
    fn is_sysv_valist(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        return Lower::builtin(c, m, t) == BuiltinType::BT_VALIST && tgt::callconv_of(
            Lower::p(c).build_target,
            Lower::p(c).arch,
        ).name == "sysv";
    }

    // The layout record of memory type `ti` of `(m, t)` in the body's pool: its size, alignment and,
    // up to 64 bytes, its scalar leaves.
    // The signature type of a parameter of memory class `ti` of `(m, t)`: an array (and SysV AMD64
    // `va_list`) passes as a pointer to its elements, any other aggregate as itself.
    fn param_sig(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI) u32 {
        if Lower::is_array(c, m, t) || Lower::is_sysv_valist(c, m, t) {
            return T_PTR;
        }
        return AGG | self.layout_of(c, m, t, ti);
    }

    // The signature code of a parameter of `(m, t)` of class `ti`, which is not zero-sized.
    fn param_code(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI) u32 {
        if ti.cls == VC_SCALAR {
            return sig_code(ti.mty, Lower::signed(c, m, t));
        }
        return self.param_sig(c, m, t, ti);
    }

    // The signature code of the results `rts` of module `m` (several: `pack`ed): T_NONE when none takes
    // space, NONE when one has no class.
    fn rets_code(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, rts: &Vector<TypeId>) u32 {
        if rts.len() > 1 {
            let lt = self.pack(c, m, rts);
            if lt == NONE {
                return ast::pick(self.err.len() != 0, NONE, T_NONE);
            }
            return AGG | lt;
        }
        if rts.len() == 0 {
            return T_NONE;
        }
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, rts[0], &mut ti) {
            return NONE;
        }
        if ti.cls == VC_SCALAR {
            return ret_code(c, m, rts[0], ti.mty);
        }
        if ti.cls == VC_MEM {
            return AGG | self.layout_of(c, m, rts[0], ti);
        }
        return T_NONE;
    }

    // Record on function symbol `k` the signature `entry` gives non-generic function `f` of module `m`
    // (`Package::decls`): a backend that types a function's address (wasm) reads it when the package
    // holds no body of the function, as when the per-TU cache replays the unit that defines it.
    fn ref_sig(self: &mut Self, c: &mut cbe::CEmit, k: u32, m: ModuleId, f: NodeId) bool {
        self.ref_attrs(c, k, m, f);
        if self.pkg.syms[k as usize].sig != NONE {
            return true;
        }
        let a = Lower::ast(c, m);
        let fd = a.ext(f).function;
        let mut pts = replace(&mut self.rs_pts, Vector::<TypeId>::new());
        let mut rts = replace(&mut self.rs_rts, Vector::<TypeId>::new());
        let mut ptys = replace(&mut self.rs_ptys, Vector::<u32>::new());
        let mut rbody = replace(&mut self.rs_body, Body::empty());
        let mut rlays = replace(&mut self.rs_lays, Map::<u64, u32>::new());
        let mut roffs = replace(&mut self.rs_offs, Vector::<u32>::new());
        pts.truncate(0);
        for i in 0..fd.params.len {
            pts.push(a.type_of(a.list(fd.params)[i as usize]));
        }
        rts.truncate(0);
        for i in 0..fd.returns.len {
            let rn = a.list(fd.returns)[i as usize];
            let n = a.at_const(rn);
            rts.push(a.type_of(ast::pick(n.kind == NodeKind::NODE_PARAMETER, n.as_data.parameter.ty, rn)));
        }
        let variadic = fd.is_variadic();
        // A body of its own: the layouts go to its pool, and `pack` leaves the current body's result
        // offsets.
        rbody.clear();
        rlays.clear_keeping(KEEP_SLOTS);
        roffs.truncate(0);
        let cur = replace(&mut self.b, rbody);
        let lays = replace(&mut self.lays, rlays);
        let offs = replace(&mut self.ret_off, roffs);
        ptys.truncate(0);
        let mut ok = true;
        for i in 0..pts.len() {
            let mut ti = TyI { cls: 0 };
            ok = ok && self.ty(c, m, pts[i], &mut ti);
            if ok && ti.cls != VC_ZST {
                ptys.push(self.param_code(c, m, pts[i], ti));
            }
        }
        let ret = if ok {
            self.rets_code(c, m, &rts)
        } else {
            NONE
        };
        if ret != NONE {
            self.b.sig = self.b.signature(ptys[0..ptys.len()], ptys.len() as u32, variadic, ret);
        }
        let d = replace(&mut self.b, cur);
        self.rs_lays = replace(&mut self.lays, lays);
        self.rs_offs = replace(&mut self.ret_off, offs);
        self.rs_pts = pts;
        self.rs_rts = rts;
        self.rs_ptys = ptys;
        if ret == NONE {
            self.rs_body = d;
            return false;
        }
        self.pkg.decls.push(d.compact());
        self.rs_body = d;
        self.pkg.syms.index_mut(k as usize).sig = self.pkg.decls.len() as u32 - 1;
        return true;
    }

    // Whether `bt` is an integer type, `char` included.
    const fn is_int_bt(bt: BuiltinType) bool {
        return bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE || bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_U16 || bt == BuiltinType::BT_U32 || bt == BuiltinType::BT_U64 || bt == BuiltinType::BT_USIZE || bt == BuiltinType::BT_CHAR;
    }

    // Whether `(m, t)` resolves to `str`.
    fn is_str(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        return y.kind == TypeKind::TYPE_STRUCT && Lower::decl_name(c, y.module, y.as_data.decl) == "str";
    }

    // Whether `(m, t)` resolves to an array.
    fn is_array(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = TYPE_NONE;
        return t != TYPE_NONE && Lower::resolved(c, m, t, &mut rm, &mut rt).kind == TypeKind::TYPE_ARRAY;
    }

    // The layout record of aggregate `(m, t)`. The calling conventions classify one of at most 64 bytes by
    // its leaves: one whose leaves are unknown (an opaque type that is no scalar, nesting past 32) keeps
    // none, which `abi::unknown_class` reads.
    fn layout_of(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI) u32 {
        // Taken from `lo_leaves` and given back: a nested call finds it empty and makes its own.
        let mut leaves = replace(&mut self.ls.lo_leaves, Vector::<(u32, u8)>::new());
        leaves.truncate(0);
        if ti.size <= 64 {
            // A concrete aggregate's leaves are the same in every body: found once.
            let (gm, gt) = self.grounded(c, m, t);
            let key = Lower::tkey(c, gm, gt);
            if let Some(v) = self.cc.lcache.get(&key) {
                let at = (*v >> 32) as usize;
                leaves.extend_from_slice(self.cc.lpool[at..at + (*v & 0xFFFFFFFF) as usize]);
            } else {
                if !self.leaves(c, m, t, 0, &mut leaves, 0) {
                    leaves.truncate(0);
                }
                if self.err.len() == 0 && Lower::same_in_every_body(c, gm, gt) {
                    self.cc.lcache.insert(key, self.cc.lpool.len() as u64 << 32 | leaves.len() as u64);
                    self.cc.lpool.extend_copy(&leaves);
                }
            }
        }
        let r = self.layout(ti.size, log2(ti.align), &leaves);
        self.ls.lo_leaves = leaves;
        return r;
    }

    // The body's layout record of `size` bytes aligned to `1 << al_log2` with `leaves`: one record per
    // distinct layout.
    fn layout(self: &mut Self, size: u32, al_log2: u32, leaves: &Vector<(u32, u8)>) u32 {
        let mut h = size as u64 << 8 | al_log2 as u64;
        for k in 0..leaves.len() {
            h = (h ^ (leaves[k].0 as u64 << 8 | leaves[k].1 as u64)).wrapping_mul(0x100000001B3u64);
        }
        if let Some(at) = self.lays.get(&h) {
            let l = (*at) as usize;
            let mut same = self.b.pool[l] == size && self.b.pool[l + 1] == al_log2 && self.b.pool[l + 2] as usize == leaves.len();
            for k in 0..leaves.len() {
                same = same && self.b.pool[l + 3 + 2 * k] == leaves[k].0 && self.b.pool[l + 4 + 2 * k] == leaves[k].1 as u32;
            }
            if same {
                return *at;
            }
        }
        let at = self.b.layout(size, al_log2, leaves[0..leaves.len()]);
        if !self.lays.contains_key(&h) {
            self.lays.insert(h, at);
        }
        return at;
    }

    // Add `(off, mty)` to `out` unless already present: unions and enums repeat overlapping leaves.
    fn push_leaf(out: &mut Vector<(u32, u8)>, off: u32, mty: u8) {
        for k in 0..out.len() {
            if out[k].0 == off && out[k].1 == mty {
                return;
            }
        }
        out.push((off, mty));
    }

    // The leaves of a C record of layout `lay` (`bindgen::SC_REC`) at byte `off` into `out`, when the
    // header's size and alignment are the declared ones `ti`.
    fn rec_leaves(lay: str, ti: TyI, off: u32, out: &mut Vector<(u32, u8)>) bool {
        let mut it = lay.split(" ");
        let size = it.next().unwrap_or("").parse_u64().unwrap_or(0);
        let align = it.next().unwrap_or("").parse_u64().unwrap_or(0);
        if size != ti.size as u64 || align != ti.align as u64 {
            return false;
        }
        // Each step takes one leaf token from `lay`.
        while let Some(w) = it.next() {
            let at = w.slice(0, w.len() - 1).parse_u64().unwrap_or(0) as u32;
            let mty = switch w.byte_at(w.len() - 1) {
                b'b' => T_I8,
                b'h' => T_I16,
                b'w' => T_I32,
                b'q' => T_I64,
                b'f' => T_F32,
                b'd' => T_F64,
                _ => T_PTR,
            };
            Lower::push_leaf(out, off + at, mty);
        }
        return true;
    }

    // The scalar leaves of `(m, t)` at byte `off` into `out` (struct fields, array elements, every
    // variant of an enum and member of a union, deduplicated by `(off, mty)`); false when unknown or
    // nesting past 32.
    fn leaves(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        t: TypeId,
        off: u32,
        out: &mut Vector<(u32, u8)>,
        depth: u32,
    ) bool {
        if depth > 32 {
            return false;
        }
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, t, &mut ti) {
            return false;
        }
        if ti.cls == VC_ZST {
            return true;
        }
        if ti.cls == VC_SCALAR {
            Lower::push_leaf(out, off, ti.mty);
            return true;
        }
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if (depth == 0 || self.pkg.ptr_bytes == 4) && ti.size == 16 && self.int128(c, rm, rt) {
            // `i128` and `u128` pass as C's 128-bit integer (`abi::int128`), as every C signature spells
            // them (`Mangler::param_ctype`); on wasm32, single-field aggregates wrapping `i128`/`u128`
            // unwrap to `T_I128` per Basic C ABI (`wasmabi::pass`), while 64-bit targets pass aggregates
            // holding one as their 16-byte-aligned 8-byte limbs.
            Lower::push_leaf(out, off, T_I128);
            return true;
        }
        if y.kind == TypeKind::TYPE_BUILTIN {
            // c32, c64: two floats; va_list: pointers.
            let bt = y.builtin();
            let ft = ast::pick(bt == BuiltinType::BT_C32, T_F32, T_F64);
            if bt == BuiltinType::BT_C32 || bt == BuiltinType::BT_C64 {
                Lower::push_leaf(out, off, ft);
                Lower::push_leaf(out, off + ti.size / 2, ft);
                return true;
            }
            for k in 0..ti.size / self.pkg.ptr_bytes {
                Lower::push_leaf(out, off + k * self.pkg.ptr_bytes, T_PTR);
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_SLICE {
            Lower::push_leaf(out, off, T_PTR);
            Lower::push_leaf(
                out,
                off + self.pkg.ptr_bytes,
                ast::pick(y.kind == TypeKind::TYPE_DYN, T_PTR, self.ptr_int()),
            );
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let n = c.mg.arr_len(rm, &y);
            let mut el = TyI { cls: 0 };
            if n < 0 || !self.ty(c, rm, y.as_data.arr.elem, &mut el) || el.size == 0 {
                return el.size == 0 && n >= 0;
            }
            for k in 0..n as u32 {
                if !self.leaves(c, rm, y.as_data.arr.elem, off + k * el.size, out, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            let key = y.module as u64 << 32 | y.as_data.decl as u64;
            let k = Lower::p(c).opaque_cls.get(&key);
            if k.is_some() && *k.unwrap() == bg::SC_REC {
                return Lower::rec_leaves(Lower::p(c).opaque_lay.get(&key).unwrap().as_str(), ti, off, out);
            }
            // A C register tuple (`bindgen::SC_VTUPLE`): its 128-bit vectors.
            if k.is_none() || *k.unwrap() != bg::SC_VTUPLE || ti.size % 16 != 0 {
                return false;
            }
            for q in 0..ti.size / 16 {
                Lower::push_leaf(out, off + 16 * q, vec_type(T_I8, 16));
            }
            return true;
        }
        // Structs, unions, tuples, enums with payloads and closure envs: each member at its offset, in
        // offset order (the calling conventions classify the leaves by offset; `fields_of` lists members in
        // declared order).
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return false;
        }
        fl.sort_stable_in_place_by(|x: &FieldAt, y: &FieldAt| (x.off > y.off) as i32 - (x.off < y.off) as i32);
        for k in 0..fl.len() {
            let f = fl[k];
            if f.t == TYPE_NONE {
                // An enum's tag or a capture by reference: its scalar alone.
                assert(f.mty != T_NONE, "lir: a member without a type is a scalar");
                Lower::push_leaf(out, off + f.off, f.mty);
            } else if !self.leaves(c, f.m, f.t, off + f.off, out, depth + 1) {
                return false;
            }
        }
        self.give_fields(fl);
        return true;
    }

    // ---- Members ----

    // Every member of aggregate `(rm, rt)` with its offset and type: a struct's or union's fields, a
    // tuple's members, a closure env's captures, an enum's tag then every variant's payload members.
    fn fields_of(self: &mut Self, c: &mut cbe::CEmit, rm0: ModuleId, rt0: TypeId, out: &mut Vector<FieldAt>) bool {
        // Grounded first: an instance's arguments may read the bindings in place (`Float<{E + 2}, ..>`
        // inside `Float<E, ..>`'s instance), which binding the instance's own parameters would shadow.
        let (rm, rt) = self.grounded(c, rm0, rt0);
        // A concrete aggregate's members are the same in every body.
        let key = Lower::tkey(c, rm, rt);
        if let Some(v) = self.cc.fcache.get(&key) {
            let at = (*v >> 32) as usize;
            for k in 0..(*v & 0xFFFFFFFF) as usize {
                out.push(self.cc.fpool[at + k]);
            }
            return true;
        }
        let n0 = out.len();
        if !self.fields_of_i(c, rm, rt, out) {
            return false;
        }
        if Lower::same_in_every_body(c, rm, rt) {
            self.cc.fcache.insert(key, self.cc.fpool.len() as u64 << 32 | (out.len() - n0) as u64);
            for k in n0..out.len() {
                self.cc.fpool.push(out[k]);
            }
            // An enum's shape, which its `decl_fields` placed last (the members' own came before).
            if Lower::is_enum(c, rm, rt) {
                self.cc.ecache.insert(key, self.fenum);
            }
        }
        return true;
    }

    // An empty member list for `fields_of`, whose buffer `give_fields` took back from an earlier one (a
    // nested caller's too).
    fn take_fields(self: &mut Self) Vector<FieldAt> {
        let mut v = self.ls.fls.pop().unwrap_or(Vector::<FieldAt>::new());
        v.truncate(0);
        return v;
    }

    fn give_fields(self: &mut Self, v: Vector<FieldAt>) {
        if self.ls.fls.len() < FIELD_LISTS {
            self.ls.fls.push(v);
        }
    }

    // Whether type `(rm, rt)` is an enum or an instance of one.
    fn is_enum(c: &cbe::CEmit, rm: ModuleId, rt: TypeId) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        if y.kind == TypeKind::TYPE_ENUM {
            return true;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *Lower::ast(c, rm).instance(y.as_data.inst);
        return Lower::ast(c, it.module).at_const(it.decl).kind == NodeKind::NODE_ENUM;
    }

    fn fields_of_i(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, out: &mut Vector<FieldAt>) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        if y.kind == TypeKind::TYPE_FUNCTION {
            let a = Lower::ast(c, y.module);
            let cf = switch a.closure_fact_ref(y.as_data.decl) {
                Some(cf) => *cf,
                None => {
                    return false;
                },
            };
            let caps = a.caps_slice(&cf);
            let cn = c.mg.push_closure_subs(rm, &y);
            let mut off: u32 = 0;
            for k in 0..cf.ncaps {
                let ct = caps[k as usize].ty;
                let mut ti = TyI { cls: 0 };
                if !self.ty(c, y.module, ct, &mut ti) {
                    if cn != 0 {
                        c.mg.pop_subs(cn);
                    }
                    return false;
                }
                if ti.cls == VC_ZST {
                    continue;
                }
                let byref = ((cf.mut_caps | cf.ref_caps) >> k as u64 & 1) != 0;
                let mut fm = y.module;
                let mut ft = TYPE_NONE;
                if !byref {
                    ft = ct;
                    if !c.mg.ground(y.module, ct, y.module, &mut ft) {
                        let _ = c.mg.resolve(y.module, ct, &mut fm, &mut ft);
                    }
                }
                let sz = ast::pick(byref, self.pkg.ptr_bytes, ti.size);
                let al = ast::pick(byref, self.pkg.ptr_bytes, ti.align);
                off = round_up(off, al);
                out.push(
                    FieldAt {
                        m: fm,
                        t: ft,
                        off: off,
                        idx: k,
                        node: NODE_NONE,
                        variant: NODE_NONE,
                        mty: ast::pick(byref, T_PTR, T_NONE),
                    },
                );
                off += sz;
            }
            if cn != 0 {
                c.mg.pop_subs(cn);
            }
            return true;
        }
        let mut dm = rm;
        let mut dn = NODE_NONE;
        let mut nb: usize = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
            nb = c.mg.push_generics(dm, Lower::ast(c, dm).ext(dn).aggregate.generics, rm, &it);
        } else {
            return false;
        }
        let ok = self.decl_fields(c, dm, dn, out);
        c.mg.pop_subs(nb);
        return ok;
    }

    // `fields_of` for declaration `(dm, dn)`, its generic parameters bound: the members in declared order
    // (drop order and operand order read it), each at its offset in layout order.
    fn decl_fields(self: &mut Self, c: &mut cbe::CEmit, dm: ModuleId, dn: NodeId, out: &mut Vector<FieldAt>) bool {
        let a = Lower::ast(c, dm);
        let n = a.at_const(dn);
        let ms = a.ext(dn).aggregate.members;
        if n.kind == NodeKind::NODE_ENUM {
            if !a.enum_has_payload(dn) {
                return false;
            }
            // The variants `enum_place` stacks, each from its base (none for a niche enum).
            let b0 = self.lms.len();
            let mut bases = Vector::<u32>::new();
            let mut el = EnumL { ok: false };
            if !self.enum_place(c, dm, dn, &mut el, &mut bases, true) {
                self.lms.truncate(b0);
                return false;
            }
            if el.niche.kind == lay::NK_NONE {
                let tag_t = ast::pick(a.enum_tag_is_byte(dn), T_I8, T_I32);
                out.push(
                    FieldAt {
                        m: dm,
                        t: TYPE_NONE,
                        off: 0,
                        idx: 0xFFFFFFFF,
                        node: NODE_NONE,
                        mty: tag_t,
                        variant: NODE_NONE,
                    },
                );
            }
            for i in 0..ms.len {
                let vid = a.list(ms)[i as usize];
                let pl = a.at_const(vid).as_data.variant.payload;
                let base = if bases.len() != 0 {
                    bases[i as usize]
                } else {
                    let mut size: u64 = 0;
                    let mut al: u64 = 1;
                    self.placed(c, dm, pl, true, c.mg.lay.payload_prefix(dm, dn, pl), false, false, &mut size, &mut al)
                };
                if base == NONE {
                    self.lms.truncate(b0);
                    return false;
                }
                for k in 0..pl.len {
                    let pid = a.list(pl)[k as usize];
                    let (gm, gt) = self.grounded(c, dm, a.member_ty(pid));
                    let off = el.payload_off + self.placed_off(base, k);
                    out.push(FieldAt { m: gm, t: gt, off: off, idx: k, node: pid, variant: vid });
                }
                if bases.len() == 0 {
                    self.lms.truncate(base as usize);
                }
            }
            self.lms.truncate(b0);
            self.fenum = el;
            return true;
        }
        let is_union = a.ext_agg(dn).is_union;
        let is_tuple = a.ext_agg(dn).is_tuple;
        let packed = a.attr_of(dn, AttrKind::ATTR_PACKED) != null;
        let mut size: u64 = 0;
        let mut al: u64 = 1;
        let base = self.placed(
            c,
            dm,
            ms,
            is_tuple,
            c.mg.lay.ordered_prefix(dm, dn),
            packed,
            is_union,
            &mut size,
            &mut al,
        );
        if base == NONE {
            return false;
        }
        let mut idx: u32 = 0;
        for i in 0..ms.len {
            let fid = a.list(ms)[i as usize];
            if !is_tuple && a.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let (gm, gt) = self.grounded(c, dm, a.member_ty(fid));
            out.push(
                FieldAt {
                    m: gm,
                    t: gt,
                    off: self.placed_off(base, i),
                    idx: idx,
                    node: fid,
                    packed: packed,
                    variant: NODE_NONE,
                },
            );
            idx += 1;
        }
        self.lms.truncate(base as usize);
        return true;
    }

    // The members of `list` of declaration module `dm` (fields alone unless `all`: a tuple's members or a
    // payload's) at their offsets in layout order (`lay::sort_members` with the declaration's `prefix`,
    // `lay::place_members`; alignment 1 when `packed`, offset 0 in a union), stacked on `lms` from the
    // returned base; their extent and alignment into `size` and `al`. NONE when a member type has no
    // class. The caller truncates `lms` to the base.
    fn placed(
        self: &mut Self,
        c: &mut cbe::CEmit,
        dm: ModuleId,
        list: NodeList,
        all: bool,
        prefix: u32,
        packed: bool,
        is_union: bool,
        size: &mut u64,
        al: &mut u64,
    ) u32 {
        let base = self.lms.len();
        let a = Lower::ast(c, dm);
        for i in 0..list.len {
            let mid = a.list(list)[i as usize];
            if !all && a.at_const(mid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let mt = a.member_ty(mid);
            let mut ti = TyI { cls: 0 };
            // A member's class may lay out other aggregates, which stack above these and truncate back.
            if mt == TYPE_NONE || !self.ty(c, dm, mt, &mut ti) {
                self.lms.truncate(base);
                let _ = self.fail("field-type");
                return NONE;
            }
            self.lms.push(lay::MemberAt { pos: i, size: ti.size, align: ast::pick(packed, 1u64, ti.align), off: 0 });
        }
        lay::sort_members(&mut self.lms, base, prefix);
        if !lay::place_members(&mut self.lms, base, is_union, size, al) {
            self.lms.truncate(base);
            let _ = self.fail("aggregate-size");
            return NONE;
        }
        return base as u32;
    }

    // The offset of the member at position `pos` among those `placed` stacked from `base`.
    fn placed_off(self: &Self, base: u32, pos: u32) u32 {
        for k in base as usize..self.lms.len() {
            if self.lms[k].pos == pos {
                return self.lms[k].off as u32;
            }
        }
        assert(false, "lir: a member `placed` did not place");
        return 0;
    }

    // The shape of payload enum `(dm, dn)` (its generic parameters bound).
    fn enum_shape(self: &mut Self, c: &mut cbe::CEmit, dm: ModuleId, dn: NodeId, out: &mut EnumL) bool {
        let mut none = Vector::<u32>::new();
        return self.enum_place(c, dm, dn, out, &mut none, false);
    }

    // `enum_shape`; with `keep`, each variant's payload members stay stacked on `lms` (`placed`), variant
    // k's from `bases[k]` (none for a niche enum), and the caller truncates `lms`.
    fn enum_place(
        self: &mut Self,
        c: &mut cbe::CEmit,
        dm: ModuleId,
        dn: NodeId,
        out: &mut EnumL,
        bases: &mut Vector<u32>,
        keep: bool,
    ) bool {
        let a = Lower::ast(c, dm);
        let ms = a.ext(dn).aggregate.members;
        let mut ns = NODE_NONE;
        let mut nn = NODE_NONE;
        let nk = c.mg.niche(dm, dn, &mut ns, &mut nn);
        if nk.kind != lay::NK_NONE {
            let mt = a.member_ty(a.list(a.at_const(ns).as_data.variant.payload)[0]);
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, dm, mt, &mut ti) {
                return self.fail("payload-type");
            }
            *out = EnumL {
                ok: true,
                payload_off: 0,
                tag: T_NONE,
                size: round_up(ti.size, ti.align),
                align: ti.align,
                niche: nk,
                some: ns,
                none: nn,
                vm: dm,
            };
            return true;
        }
        let mut usize9: u32 = 0;
        let mut ualign: u32 = 1;
        for i in 0..ms.len {
            let pl = a.at_const(a.list(ms)[i as usize]).as_data.variant.payload;
            let mut size: u64 = 0;
            let mut al: u64 = 1;
            let base = self.placed(
                c,
                dm,
                pl,
                true,
                c.mg.lay.payload_prefix(dm, dn, pl),
                false,
                false,
                &mut size,
                &mut al,
            );
            if base == NONE {
                return false;
            }
            if keep {
                bases.push(base);
            } else {
                self.lms.truncate(base as usize);
            }
            let off = round_up(size as u32, al as u32);
            usize9 = ast::pick(off > usize9, off, usize9);
            ualign = ast::pick(al as u32 > ualign, al as u32, ualign);
        }
        let tag: u32 = ast::pick(a.enum_tag_is_byte(dn), 1u32, 4u32);
        out.ok = true;
        out.payload_off = round_up(tag, ualign);
        out.tag = ast::pick(tag == 1, T_I8, T_I32);
        out.align = ast::pick(ualign > tag, ualign, tag);
        out.size = round_up(out.payload_off + usize9, out.align);
        return true;
    }

    // The offset and type of member `pj` (a PJ_FIELD) of aggregate `(rm, rt)`, after a downcast to
    // `variant` (NODE_NONE: none).
    fn member(
        self: &mut Self,
        c: &mut cbe::CEmit,
        rm: ModuleId,
        rt: TypeId,
        pj: irc::Projection,
        variant: NodeId,
        out: &mut FieldAt,
    ) bool {
        // A concrete aggregate's members, found before: read in place.
        let (gm, gt) = self.grounded(c, rm, rt);
        if let Some(v) = self.cc.fcache.get(&Lower::tkey(c, gm, gt)) {
            let at = (*v >> 32) as usize;
            if member_in(self.cc.fpool[at..at + (*v & 0xFFFFFFFF) as usize], pj, variant, out) {
                return true;
            }
            return self.fail("member");
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            if self.dbg {
                eprint("member-of: kind {} err {}\n", Lower::ast(c, rm).type_at(rt).kind as u32, self.err);
            }
            return self.fail("member-of");
        }
        let hit = member_in(&fl, pj, variant, out);
        self.give_fields(fl);
        if hit {
            return true;
        }
        return self.fail("member");
    }

    // The offset and machine type of a field named `name` of aggregate `(rm, rt)` (`ptr`, `len`,
    // `data`, `cap`); false when it has none.
    fn named_field(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, name: str, out: &mut FieldAt) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        if y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_SLICE {
            let second = name == "len" || name == "vt";
            *out = FieldAt {
                m: rm,
                t: TYPE_NONE,
                off: ast::pick(second, self.pkg.ptr_bytes, 0u32),
                mty: ast::pick(name == "len", self.ptr_int(), T_PTR),
                variant: NODE_NONE,
                node: NODE_NONE,
            };
            return name == "ptr" || name == "len" || name == "data" || name == "vt";
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return false;
        }
        let mut dm = rm;
        if y.kind == TypeKind::TYPE_INSTANCE {
            dm = Lower::ast(c, rm).instance(y.as_data.inst).module;
        } else if y.kind == TypeKind::TYPE_STRUCT {
            dm = y.module;
        }
        let a = Lower::ast(c, dm);
        let src = Lower::p(c).modules.at(dm as usize).source.as_str();
        for k in 0..fl.len() {
            let f = fl[k];
            if f.node == NODE_NONE || a.at_const(f.node).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let sp = a.at_const(a.at_const(f.node).as_data.field.name).as_data.name.text;
            if src.slice(sp.start as usize, sp.end as usize) == name {
                *out = f;
                self.give_fields(fl);
                return true;
            }
        }
        self.give_fields(fl);
        return false;
    }
}

// A member of an aggregate: its type `(m, t)` (TYPE_NONE: a tag or pointer of machine type `mty`),
// its byte offset, its index, its declaration node and, in an enum, its variant.
struct FieldAt {
    pub(package) m: ModuleId,
    pub(package) t: TypeId,
    pub(package) off: u32,
    pub(package) idx: u32,
    pub(package) node: NodeId,
    pub(package) variant: NodeId,
    pub(package) mty: u8,
    pub(package) packed: bool,
}

extend FieldAt as Copy {}

const FIELD_NONE: FieldAt = FieldAt {
    m: 0,
    t: TYPE_NONE,
    off: 0,
    idx: 0,
    node: NODE_NONE,
    variant: NODE_NONE,
    mty: T_NONE,
    packed: false,
};

/// The facts of concrete types a lowering keeps for every body (each key a type `tkey` names, or an enum
/// declaration): the same in every lowering of the build, so the shards of a parallel emission pass sets
/// on to each other (`Lower::swap_caches`, through the driver's pooled task contexts).
pub(package) struct LCaches {
    tcache: Map<u64, TyI>, // the classes of concrete types
    fcache: Map<u64, u64>, // the members of concrete aggregates (`fields_of`): start << 32 | count in `fpool`
    fpool: Vector<FieldAt>,
    ecache: Map<u64, EnumL>, // the shapes of concrete payload enums (`enum_of`, `fields_of`)
    // The register leaves of concrete aggregates (`layout_of`): start << 32 | count in `lpool`.
    lcache: Map<u64, u64>,
    lpool: Vector<(u32, u8)>,
    // Per concrete referent (shared << 48 | module << 32 | type), its `owned_fields`: start << 32 | count
    // in `opool` (`owned_of`); per concrete type (module << 32 | type), whether it is `frozen`.
    ocache: Map<u64, u64>,
    opool: Vector<u32>,
    zcache: Map<u64, bool>,
    // Per enum declaration (module << 32 | node), its greatest discriminant (`tag_bound`).
    bcache: Map<u64, u32>,
    // The bodies' scratch of the lowering that gave the set back (`Lower::swap_caches`): the next one to
    // take the set reuses its buffers, not a shard's empty ones.
    parked: Parked,
}

// The buffers `Lower::swap_caches` hands on with a cache set: emptied at each body, so any lowering can
// take them between bodies. `cv` stays: its entries hold the lowering's own view numbers.
struct Parked {
    pub(package) b: Body,
    pub(package) td: Tidy,
    pub(package) li: Vector<LInfo>,
    pub(package) phis: Vector<Phi>,
    pub(package) phi_ops: Vector<Value>,
    pub(package) defs: Map<u64, Value>,
    pub(package) panics: Map<u64, u32>,
    pub(package) sym_map: Map<u32, u32>,
    pub(package) lays: Map<u64, u32>,
    pub(package) zeros: Map<u32, Value>,
    pub(package) upack: Map<u32, u64>,
    pub(package) ls: LScratch,
}

extend LCaches {
    pub(package) const fn new() LCaches {
        return LCaches { parked: Parked { b: Body::empty() } };
    }
}

extend Lower {
    /// Exchange this lowering's caches with set `cc`. The calls come in pairs, a task's start and its end:
    /// at the start the lowering also takes the bodies' scratch the set parks, at the end it parks its own
    /// there, so the scratch goes on with the set.
    pub(package) fn swap_caches(self: &mut Self, cc: &mut LCaches) {
        if self.lent {
            self.trade();
        }
        let mine = replace(&mut self.cc, LCaches::new());
        self.cc = replace(cc, mine);
        if !self.lent {
            self.trade();
        }
        self.lent = !self.lent;
    }

    // Exchange the bodies' scratch with the one the cache set parks.
    fn trade(self: &mut Self) {
        let pk = &mut self.cc.parked;
        self.b = replace(&mut pk.b, replace(&mut self.b, Body::empty()));
        self.td = replace(&mut pk.td, replace(&mut self.td, Tidy::new()));
        self.li = replace(&mut pk.li, replace(&mut self.li, Vector::<LInfo>::new()));
        self.phis = replace(&mut pk.phis, replace(&mut self.phis, Vector::<Phi>::new()));
        self.phi_ops = replace(&mut pk.phi_ops, replace(&mut self.phi_ops, Vector::<Value>::new()));
        self.defs = replace(&mut pk.defs, replace(&mut self.defs, Map::<u64, Value>::new()));
        self.panics = replace(&mut pk.panics, replace(&mut self.panics, Map::<u64, u32>::new()));
        self.sym_map = replace(&mut pk.sym_map, replace(&mut self.sym_map, Map::<u32, u32>::new()));
        self.lays = replace(&mut pk.lays, replace(&mut self.lays, Map::<u64, u32>::new()));
        self.zeros = replace(&mut pk.zeros, replace(&mut self.zeros, Map::<u32, Value>::new()));
        self.upack = replace(&mut pk.upack, replace(&mut self.upack, Map::<u32, u64>::new()));
        self.ls = replace(&mut pk.ls, replace(&mut self.ls, LScratch::new()));
    }
}

// A lowering's reused buffers of the steps of one body (`call_term`, `cfg`, `share_plan`, `entry`, `finish`,
// `body_i`, `layout_of`, `aggregate`), each emptied or refilled where it is used.
struct LScratch {
    pub(package) lmap: Vector<u32>, // `Body::compact_lines`'s scratch
    // `call_term`'s and `emit_call`'s buffers, reused from call to call.
    pub(package) ct_args: Vector<Value>,
    pub(package) ct_tys: Vector<u32>,
    pub(package) ct_name: String,
    pub(package) ct_all: Vector<Value>,
    // `cfg`'s: the blocks in postorder, the search's stack, the blocks seen, the edges as `to << 32 | from`.
    pub(package) cf_post: Vector<u32>,
    pub(package) cf_stack: Vector<u64>,
    pub(package) cf_seen: Vector<bool>,
    pub(package) cf_pairs: Vector<u64>,
    // `returns_past`'s: the blocks its walk reached, and whether it reached each (all false between walks).
    pub(package) rp_work: Vector<u32>,
    pub(package) rp_seen: Vector<bool>,
    pub(package) sh_out: Vector<u32>, // `share_plan`'s result
    pub(package) sh_scratch: ShareScratch,
    // `entry`'s: the signature's parameter codes, the entry block's parameter types, their locals, the
    // result types.
    pub(package) en_ptys: Vector<u32>,
    pub(package) en_etys: Vector<u8>,
    pub(package) en_pl: Vector<u32>,
    pub(package) en_tys: Vector<TypeId>,
    // `finish`'s: per phi its parameter, the live phis as `block << 32 | phi`, an edge's arguments.
    pub(package) fi_pidx: Vector<u32>,
    pub(package) fi_byblk: Vector<u64>,
    pub(package) fi_args: Vector<Value>,
    pub(package) bi_mem: Vector<bool>, // `body_i`'s: per local, whether it needs memory (`scan`)
    pub(package) lo_leaves: Vector<(u32, u8)>, // `layout_of`'s
    pub(package) fls: Vector<Vector<FieldAt>>, // member lists given back (`take_fields`)
    pub(package) ag_ord: Vector<u64>, // `aggregate`'s members as `offset << 32 | index`
}

extend LScratch {
    const fn new() LScratch {
        return LScratch {};
    }
}

// `Lower::share_plan`'s scratch, reused from body to body: per local its candidate index and its markers;
// the candidates; per block the candidates live at its entry, those its markers keep and start; per
// candidate the ones it meets; the groups' first locals and members.
struct ShareScratch {
    pub(package) ci: Vector<u32>,
    pub(package) seen: Vector<u8>,
    pub(package) cands: Vector<u32>,
    pub(package) live_in: Vector<u64>,
    pub(package) keep: Vector<u64>,
    pub(package) born: Vector<u64>,
    pub(package) conf: Vector<u64>,
    pub(package) heads: Vector<u32>,
    pub(package) members: Vector<u64>,
}

extend ShareScratch {
    const fn new() ShareScratch {
        return ShareScratch {};
    }
}

struct EnumL {
    pub(package) ok: bool,
    pub(package) payload_off: u32,
    pub(package) tag: u8,
    pub(package) size: u32,
    pub(package) align: u32,
    /// The niche (`lay::Niche`): no tag, the payload's niche word holding its `none` value is `none`;
    /// `some` and `none` are the two variants.
    pub(package) niche: lay::Niche,
    pub(package) some: NodeId,
    pub(package) none: NodeId,
    pub(package) vm: ModuleId, // the module of `some` and `none`
}

extend EnumL as Copy {}

// Whether body `b` may change the header of view parameter `l`: it assigns the binding or a field of it
// (a call result included), borrows either mutably or as a raw address (`&mut a`, a `&mut self` method
// of the view), or a closure captures the binding (a capture by reference names the place itself). An
// element store goes through the header's pointer, not into the header.
const fn header_written(b: &irc::CoreBody, l: u32) bool {
    for k in 0..b.blocks_len() {
        let bb = b.block_ref(k as u32);
        for si in bb.stmt_start..bb.stmt_start + bb.stmt_len {
            let s = b.stmt_ref(si);
            if s.kind != irc::ST_ASSIGN {
                continue;
            }
            if header_place(b, l, s.place) {
                return true;
            }
            let rv = b.rvalue_ref(s.rvalue);
            if (rv.kind == irc::RV_REF && rv.b == 1 || rv.kind == irc::RV_ADDR) && header_place(b, l, rv.a) {
                return true;
            }
            if rv.kind == irc::RV_CLOSURE {
                for q in 0..rv.b {
                    let op = b.operand(b.oper_arg((rv.a + q) as usize));
                    if op.kind != irc::OP_CONST && header_place(b, l, op.data) {
                        return true;
                    }
                }
            }
        }
        let t = &bb.term;
        if t.kind == irc::TM_CALL {
            for i in 0..t.dests_len {
                if header_place(b, l, b.dest_arg((t.dests_start + i) as usize)) {
                    return true;
                }
            }
        }
    }
    return false;
}

// Whether place `pl` of `b` is local `l` or a field of it: its header, not an element.
const fn header_place(b: &irc::CoreBody, l: u32, pl: u32) bool {
    let p = b.place(pl);
    return p.base == l && (p.proj_len == 0 || b.proj(p.proj_start).kind == irc::PJ_FIELD);
}

/// `v` rounded up to a multiple of `a`.
pub(package) const fn round_up(v: u32, a: u32) u32 {
    if a <= 1 {
        return v;
    }
    return (v + a - 1) / a * a;
}

/// The log2 of power of two `a`.
pub(package) const fn log2(a: u32) u32 {
    let mut n: u32 = 0;
    while n < 31 && 1u32 << n < a {
        n += 1;
    }
    return n;
}

// A place: SSA variable `var`, memory at `addr`, a value `val` (a folded constant), or no storage.
const PR_VAR: u8 = 0;
const PR_MEM: u8 = 1;
const PR_VAL: u8 = 2;
const PR_ZST: u8 = 3;

struct PlaceRef {
    pub(package) kind: u8,
    pub(package) var: u32,
    pub(package) addr: Value,
    pub(package) m: ModuleId,
    pub(package) t: TypeId,
    pub(package) ti: TyI,
    pub(package) packed: bool,
    pub(package) in_union: bool, // a union member holds it: another member's type may view its bytes
    pub(package) secret: bool, // inside a `Secret`: a read of it is an `O_SECRET` (`lir::ct`)
}

extend PlaceRef as Copy {}

extend Lower {
    // ---- Building ----

    fn inst(self: &mut Self, op: u8, ty: u8, aux: u16, a: u32, b: u32, c: u32) Value {
        return self.b.emit(Inst { op: op, ty: ty, aux: aux, a: a, b: b, c: c }, self.loc);
    }

    fn iconst(self: &mut Self, ty: u8, v: u64) Value {
        let bits = type_bits(ty, self.pkg.ptr_bytes);
        let u = if bits >= 64 {
            v
        } else {
            v & (1u64 << bits as u64) - 1
        };
        return self.inst(O_ICONST, ty, 0, u as u32, (u >> 32) as u32, VNONE);
    }

    fn fconst(self: &mut Self, ty: u8, bits: u64) Value {
        return self.inst(O_FCONST, ty, 0, bits as u32, (bits >> 32) as u32, VNONE);
    }

    fn load(self: &mut Self, ty: u8, addr: Value, off: u32, packed: bool) Value {
        return self.load_tagged(ty, addr, off, packed, 0);
    }

    fn store(self: &mut Self, v: Value, addr: Value, off: u32, packed: bool) {
        self.store_tagged(v, addr, off, packed, 0);
    }

    // `load` with access flags `tag` (`tag_of`).
    fn load_tagged(self: &mut Self, ty: u8, addr: Value, off: u32, packed: bool, tag: u16) Value {
        let al = ast::pick(packed, 0u16, log2(type_align(ty, self.pkg.ptr_bytes)) as u16);
        let (a, o) = self.fold_addr(addr, off);
        return self.inst(O_LOAD, ty, al | tag, a, VNONE, o);
    }

    // `load_tagged` of a value that is at most `bound` (MEM_RANGE; none when VNONE).
    fn load_bounded(self: &mut Self, ty: u8, addr: Value, off: u32, packed: bool, tag: u16, bound: u32) Value {
        if bound == VNONE {
            return self.load_tagged(ty, addr, off, packed, tag);
        }
        let al = ast::pick(packed, 0u16, log2(type_align(ty, self.pkg.ptr_bytes)) as u16);
        let (a, o) = self.fold_addr(addr, off);
        return self.inst(O_LOAD, ty, al | tag | MEM_RANGE, a, bound, o);
    }

    fn store_tagged(self: &mut Self, v: Value, addr: Value, off: u32, packed: bool, tag: u16) {
        let ty = self.vty(v);
        let al = ast::pick(packed, 0u16, log2(type_align(ty, self.pkg.ptr_bytes)) as u16);
        let (a, o) = self.fold_addr(addr, off);
        let _ = self.inst(O_STORE, T_NONE, al | tag, a, v, o);
    }

    // Whether resolved `(m, t)` is a Super-C enum (not an `extern "C"` enum, which C may alias with its
    // underlying integer type).
    const fn is_sc_enum(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_ENUM {
            return !Lower::ast(c, y.module).ext_agg(y.as_data.decl).is_extern;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *Lower::ast(c, rm).instance(y.as_data.inst);
        let a = Lower::ast(c, it.module);
        return a.at_const(it.decl).kind == NodeKind::NODE_ENUM && !a.ext_agg(it.decl).is_extern;
    }

    // The type tag (`MEM_TBAA`) of an access of type `ty` to a typed place, none in a union member or
    // without `-fstrict-aliasing`.
    const fn tag_of(self: &Self, ty: u8, in_union: bool) u16 {
        return ast::pick(self.strict && !in_union, tbaa_of(ty) << MEM_TBAA_SHIFT, 0u16);
    }

    // `tag_of` with Super-C type `(m, t)`: gives `bool` `TBAA_BOOL` and 1-byte Super-C enums `TBAA_ENUM`.
    const fn tag_of_type(self: &Self, c: &cbe::CEmit, ty: u8, m: ModuleId, t: TypeId, in_union: bool) u16 {
        if !self.strict || in_union {
            return 0;
        }
        if ty == T_I8 {
            if Lower::builtin(c, m, t) == BuiltinType::BT_BOOL {
                return TBAA_BOOL << MEM_TBAA_SHIFT;
            }
            if Lower::is_sc_enum(c, m, t) {
                return TBAA_ENUM << MEM_TBAA_SHIFT;
            }
            return 0;
        }
        return tbaa_of(ty) << MEM_TBAA_SHIFT;
    }

    // Address `addr` + `off` with a constant `ptradd` behind `addr` folded into the offset: its base, and
    // the two offsets' sum when it fits.
    const fn fold_addr(self: &Self, addr: Value, off: u32) (Value, u32) {
        if (addr & (VPARAM | VFLAG)) != 0 || addr == VNONE {
            return (addr, off);
        }
        let d = self.b.insts[addr as usize];
        if d.op != O_PTRADD || d.b != VNONE || d.c > 0xFFFFFFFF - off {
            return (addr, off);
        }
        return (d.a, d.c + off);
    }

    fn ptradd(self: &mut Self, base0: Value, ix: Value, scale: u32, off0: u32) Value {
        let (base, off) = self.fold_addr(base0, off0);
        if ix != VNONE && (ix & (VPARAM | VFLAG)) == 0 && self.b.insts[ix as usize].op == O_ICONST {
            // A constant index (sign-extended from its type) at or above zero: its bytes join the offset
            // when they fit.
            let k = self.b.insts[ix as usize].b as u64 << 32 | self.b.insts[ix as usize].a as u64;
            let top = 1u64 << (type_bits(self.vty(ix), self.pkg.ptr_bytes) - 1) as u64;
            // Inside a slot, only an element inside it: a bounds check guards the access of another.
            let mut room: u64 = 0xFFFFFFFF;
            if (base & (VPARAM | VFLAG)) == 0 && self.b.insts[base as usize].op == O_SLOTADDR {
                room = self.b.slots[self.b.insts[base as usize].a as usize].size;
            }
            if k < top && k < 0xFFFFFFFF && off as u64 <= room && (k + 1) * scale as u64 <= room - off as u64 {
                return self.ptradd(base, VNONE, 0, off + (k * scale as u64) as u32);
            }
        }
        if ix == VNONE && off == 0 {
            return base;
        }
        if ix != VNONE && scale == 0 {
            return self.ptradd(base, VNONE, 0, off);
        }
        // The language's addresses stay in their objects (PTR_INBOUNDS).
        if ix != VNONE && scale > PTR_SCALE as u32 {
            let s = self.iconst(self.ptr_int(), scale);
            let k = self.arith(O_MUL, ix, s);
            return self.inst(O_PTRADD, T_PTR, 1 | PTR_INBOUNDS, base, k, off);
        }
        return self.inst(O_PTRADD, T_PTR, scale as u16 | PTR_INBOUNDS, base, ix, off);
    }

    fn arith(self: &mut Self, op: u8, x: Value, y: Value) Value {
        return self.inst(op, self.vty(x), 0, x, y, VNONE);
    }

    fn icmp(self: &mut Self, cond: u16, x: Value, y: Value) Value {
        return self.inst(O_ICMP, T_I8, cond, x, y, VNONE);
    }

    // Copy a value of memory type `ti` from `src` to `dst` in units of its alignment (8 bytes at most),
    // each load (`load_side`) or each store volatile: one access per unit, in order.
    fn volatile_copy(self: &mut Self, dst: Value, src: Value, ti: TyI, load_side: bool) {
        let mut u: u32 = 8;
        while u > ti.align || ti.size % u != 0 {
            u = u / 2;
        }
        let ty = ast::pick(u == 8, T_I64, ast::pick(u == 4, T_I32, ast::pick(u == 2, T_I16, T_I8)));
        let al = log2(u) as u16;
        let lv = ast::pick(load_side, MEM_VOLATILE, 0u16);
        let sv = MEM_VOLATILE - lv;
        for i in 0..ti.size / u {
            let x = self.inst(O_LOAD, ty, al | lv, src, VNONE, i * u);
            let _ = self.inst(O_STORE, T_NONE, al | sv, dst, x, i * u);
        }
    }

    // Inline assembly (`O_ASM`): each output goes through its place's address, or a temporary slot
    // for a value local (written back after); each input is its value. The texts become messages.
    fn asm_stmt(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue) bool {
        let src = Lower::p(c).modules.at(rv.item.module as usize).source.as_str();
        let d = b.asms[rv.item.node as usize];
        let mut t = String::new();
        if d.template.end > d.template.start {
            cbe::asm_bytes(src.slice(d.template.start as usize, d.template.end as usize), &mut t);
        }
        // Pure `mrs %0, tpidrro_el0` with a single 64-bit `=r` output and no clobbers lowers to `O_SYS`
        // `SYS_TPIDRRO`, keeping the enclosing function leaf and shrink-wrappable on arm64.
        if d.nout == 1 && d.nin == 0 && d.nclob == 0 && t.as_str() == "mrs %0, tpidrro_el0" {
            let cs = b.asm_spans[d.cons as usize];
            let mut s = String::new();
            cbe::asm_bytes(src.slice(cs.start as usize, cs.end as usize), &mut s);
            let op = b.operand(b.oper_arg(rv.a as usize));
            if s.as_str() == "=r" && (op.kind == irc::OP_COPY || op.kind == irc::OP_MOVE) {
                let mut p = PlaceRef { kind: 0 };
                if self.place(c, b, op.data, &mut p) && p.kind != PR_ZST && p.ti.cls == VC_SCALAR && p.ti.mty == T_I64 {
                    let v = self.inst(O_SYS, T_I64, SYS_TPIDRRO, VNONE, VNONE, VNONE);
                    return self.write(c, p, v);
                }
            }
        }
        // Assembly may read any memory and pass it on (`DYN_OUT`).
        self.dyn_use(DYN_OUT);
        let rec = self.b.pool.len() as u32;
        let tm = self.b.ref_msg(self.pkg.add_message(&t));
        self.b.pool.push(tm);
        self.b.pool.push(d.nout);
        self.b.pool.push(d.nin);
        self.b.pool.push(d.nclob);
        for k in 0..d.nout + d.nin + d.nclob {
            let cs = b.asm_spans[(d.cons + k) as usize];
            let mut s = String::new();
            cbe::asm_bytes(src.slice(cs.start as usize, cs.end as usize), &mut s);
            let m = self.b.ref_msg(self.pkg.add_message(&s));
            if k == d.nout {
                // The output types come after the output constraints: their slots, filled below.
                self.b.pool.resize_default(self.b.pool.len() + d.nout as usize);
            }
            self.b.pool.push(m);
        }
        if d.nin + d.nclob == 0 {
            self.b.pool.resize_default(self.b.pool.len() + d.nout as usize);
        }
        let mut vals = Vector::<Value>::new();
        let mut backs = Vector::<(PlaceRef, Value, u8)>::new();
        for k in 0..d.nout {
            let op = b.operand(b.oper_arg((rv.a + k) as usize));
            if op.kind != irc::OP_COPY && op.kind != irc::OP_MOVE {
                return self.fail("asm-out");
            }
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, op.data, &mut p) {
                return false;
            }
            if p.kind == PR_ZST || p.ti.cls != VC_SCALAR || p.ti.mty == T_I128 || is_vec(p.ti.mty) {
                return self.fail("asm-out-type");
            }
            self.b.pool[(rec + 4 + d.nout + k) as usize] = p.ti.mty;
            if p.kind == PR_MEM && !p.packed {
                vals.push(p.addr);
                continue;
            }
            let a = self.new_slot(p.ti);
            let cs = b.asm_spans[(d.cons + k) as usize];
            if src.slice(cs.start as usize, cs.end as usize).contains("+") {
                let cur = self.read(c, p);
                if cur == VNONE {
                    return false;
                }
                self.store(cur, a, 0, false);
            }
            vals.push(a);
            backs.push((p, a, p.ti.mty));
        }
        for k in 0..d.nin {
            let opid = b.oper_arg((rv.a + d.nout + k) as usize);
            let mut vi = TyI { cls: 0 };
            if !self.ty(c, b.module, Lower::op_ty(b, opid), &mut vi) {
                return false;
            }
            if vi.cls != VC_SCALAR || vi.mty == T_I128 || is_vec(vi.mty) {
                return self.fail("asm-in-type");
            }
            let v = self.operand(c, b, opid);
            if v == VNONE {
                return false;
            }
            vals.push(v);
        }
        let at = self.b.pool_list(vals[0..vals.len()]);
        let _ = self.inst(O_ASM, T_NONE, 0, at, vals.len() as u32, rec);
        for k in 0..backs.len() {
            let (p, a, ty) = backs[k];
            let v = self.load(ty, a, 0, false);
            if !self.write(c, p, v) {
                return false;
            }
        }
        return true;
    }

    // IN_VOLATILE_STORE(p, v): `v` written where `p` points with volatile accesses. A zero-sized value
    // has no bytes to write.
    fn volatile_store(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue) bool {
        let vop = b.oper_arg((rv.a + 1) as usize);
        let mut vi = TyI { cls: 0 };
        if !self.ty(c, b.module, Lower::op_ty(b, vop), &mut vi) {
            return false;
        }
        if vi.cls == VC_ZST {
            return true;
        }
        let a = self.operand(c, b, b.oper_arg(rv.a as usize));
        if a == VNONE {
            return false;
        }
        if vi.cls == VC_MEM {
            let src = self.operand_addr(c, b, vop, vi);
            if src == VNONE {
                return false;
            }
            self.volatile_copy(a, src, vi, false);
            return true;
        }
        let v = self.operand(c, b, vop);
        if v == VNONE {
            return false;
        }
        let al = log2(type_align(vi.mty, self.pkg.ptr_bytes)) as u16;
        let _ = self.inst(O_STORE, T_NONE, al | MEM_VOLATILE, a, v, 0);
        return true;
    }

    // IN_NT_STORE(p, v): `v` written where `p` points with a non-temporal hint.
    fn nt_store(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue) bool {
        let vop = b.oper_arg((rv.a + 1) as usize);
        let mut vi = TyI { cls: 0 };
        if !self.ty(c, b.module, Lower::op_ty(b, vop), &mut vi) {
            return false;
        }
        if vi.cls == VC_ZST {
            return true;
        }
        let a = self.operand(c, b, b.oper_arg(rv.a as usize));
        if a == VNONE {
            return false;
        }
        if vi.cls == VC_MEM {
            let src = self.operand_addr(c, b, vop, vi);
            if src == VNONE {
                return false;
            }
            if vi.size >= 16 && (vi.size & 15) == 0 && vi.align >= 16 {
                let vt = vec_type(T_I64, 2);
                let mut off: u32 = 0;
                while off < vi.size {
                    let v = self.inst(O_LOAD, vt, 4, src, VNONE, off);
                    let _ = self.inst(O_STORE, T_NONE, 4 | MEM_NONTEMPORAL, a, v, off);
                    off += 16;
                }
            } else {
                self.memcpy(a, src, vi.size);
            }
            return true;
        }
        let v = self.operand(c, b, vop);
        if v == VNONE {
            return false;
        }
        let al = log2(type_align(vi.mty, self.pkg.ptr_bytes)) as u16;
        let _ = self.inst(O_STORE, T_NONE, al | MEM_NONTEMPORAL, a, v, 0);
        return true;
    }

    // Peel `O_PTRADD` chains to classify a pointer's root allocation:
    // `(kind, id, const_off, has_dyn)` where kind 1 = stack slot, 2 = global symbol, 3 = entry param, 0 = other.
    const fn ptr_root(self: &Self, mut v: Value) (u8, u32, i64, bool) {
        let mut off: i64 = 0;
        let mut dyn_off = false;
        let mut steps: u32 = 0;
        while steps < 16 {
            steps += 1;
            if v == VNONE {
                return (0, 0, off, true);
            }
            if (v & VPARAM) != 0 {
                if (v & PHI_TAG) != 0 || self.b.blocks.len() == 0 {
                    return (0, v, off, true);
                }
                let pid = v & ~VPARAM;
                let e0 = self.b.blocks[0];
                if pid >= e0.param_start && pid < e0.param_start + e0.param_len as u32 {
                    return (3, pid, off, dyn_off);
                }
                return (0, v, off, true);
            }
            if (v & VFLAG) != 0 || v as usize >= self.b.insts.len() {
                return (0, v, off, true);
            }
            let t = self.b.insts[v as usize];
            if t.op == O_SLOTADDR {
                return (1, t.a, off, dyn_off);
            }
            if t.op == O_SYMADDR {
                return (2, t.a, off, dyn_off);
            }
            if t.op == O_PTRADD {
                off += t.c as i32;
                if t.b != VNONE {
                    dyn_off = true;
                }
                v = t.a;
                continue;
            }
            return (0, v, off, true);
        }
        return (0, v, off, true);
    }

    fn memcpy(self: &mut Self, dst: Value, src: Value, n: u32) {
        if n == 0 || dst == src {
            return;
        }
        let (kd, id, od, dd) = self.ptr_root(dst);
        let (ks, is_, os, ds) = self.ptr_root(src);
        let disjoint = kd == 1 && ks == 1 && id != is_ || kd == 2 && ks == 2 && id != is_ || kd == 1 && (ks == 2 || ks == 3) || ks == 1 && (kd == 2 || kd == 3) || kd != 0 && kd == ks && id == is_ && !dd && !ds && (od >= os && od - os >= n as i64 || os > od && os - od >= n as i64);
        let flags: u16 = if disjoint {
            0u16
        } else {
            MEM_OVERLAP
        };
        let k = self.iconst(self.ptr_int(), n);
        let _ = self.inst(O_MEMCPY, T_NONE, flags, dst, src, k);
    }

    // Whether the niche enum at `addr` of niche `k` is `some`: its niche word is not its `none` value.
    fn niche_some(self: &mut Self, k: lay::Niche, addr: Value) Value {
        let ty = niche_int(k);
        let w = self.load(ty, addr, k.off, false);
        let z = self.iconst(ty, k.none);
        return self.icmp(C_NE, w, z);
    }

    fn memset0(self: &mut Self, dst: Value, n: u32) {
        if n == 0 {
            return;
        }
        let z = self.iconst(T_I8, 0);
        let k = self.iconst(self.ptr_int(), n);
        let _ = self.inst(O_MEMSET, T_NONE, 0, dst, z, k);
    }

    // The type of draft value `v`.
    const fn vty(self: &Self, v: Value) u8 {
        if (v & VPARAM) != 0 && (v & PHI_TAG) != 0 {
            return self.phis[(v & ~(VPARAM | PHI_TAG)) as usize].ty;
        }
        return self.b.type_of(v);
    }

    // Convert integer `v` to integer type `to`: sign or zero extend (`signed`), or truncate.
    fn int_to(self: &mut Self, v: Value, to: u8, signed: bool) Value {
        let from = self.vty(v);
        if from == to {
            return v;
        }
        if from == T_PTR || to == T_PTR {
            let op = ast::pick(from == T_PTR, O_PTRTOINT, O_INTTOPTR);
            let mid = ast::pick(from == T_PTR, self.ptr_int(), self.ptr_int());
            if from == T_PTR {
                let x = self.inst(O_PTRTOINT, mid, 0, v, VNONE, VNONE);
                return self.int_to(x, to, signed);
            }
            let x = self.int_to(v, mid, signed);
            return self.inst(op, T_PTR, 0, x, VNONE, VNONE);
        }
        let fb = type_bits(from, self.pkg.ptr_bytes);
        let tb = type_bits(to, self.pkg.ptr_bytes);
        if tb < fb {
            return self.inst(O_TRUNC, to, 0, v, VNONE, VNONE);
        }
        if tb == fb {
            return self.inst(O_BITCAST, to, 0, v, VNONE, VNONE);
        }
        return self.inst(ast::pick(signed, O_SEXT, O_ZEXT), to, 0, v, VNONE, VNONE);
    }

    // A new LIR block of no parameters.
    fn block(self: &mut Self) u32 {
        let none: []u8 = [];
        return self.b.add_block(none);
    }

    fn edge(self: &mut Self, to: u32, src: u32, dst: u32) u32 {
        self.edges.push(DEdge { to: to, src: src, dst: dst });
        return self.edges.len() as u32 - 1;
    }

    // Continue in a new block after a branch to `other` taken when `cond` is not 0 (`taken`) or 0.
    fn split(self: &mut Self, cond: Value, other: u32, taken: bool) {
        let next = self.block();
        let eo = self.edge(other, NONE, NONE);
        let en = self.edge(next, NONE, NONE);
        let _ = if taken {
            self.inst(O_BR, T_NONE, 0, cond, eo, en)
        } else {
            self.inst(O_BR, T_NONE, 0, cond, en, eo)
        };
        self.b.begin(next);
    }

    // Trap with `msg` when `fail` is not 0.
    fn check(self: &mut Self, fail: Value, msg: str) {
        let pb = self.panic_block(msg);
        self.split(fail, pb, true);
    }

    // The cold block that panics with `msg` at the current location: one per message and location.
    fn panic_block(self: &mut Self, msg: str) u32 {
        let mid = self.pkg.add_message(msg);
        let key = mid as u64 << 32 | self.loc as u64;
        switch self.panics.get(&key) {
            Some(k) => {
                return *k;
            },
            None => {},
        }
        let k = self.block();
        self.b.blocks.index_mut(k as usize).flags = BLOCK_COLD;
        self.panics.insert(key, k);
        self.pan_list.push(k as u64 << 32 | mid as u64);
        self.pan_loc.push(self.loc);
        return k;
    }

    // The body's number of the package symbol named `name`, made a function or data symbol when new.
    fn sym(self: &mut Self, name: str, kind: u8) u32 {
        let s = self.pkg.symbol(name, kind);
        return self.sym_of(s);
    }

    // The body's number of package symbol `s`.
    fn sym_of(self: &mut Self, s: u32) u32 {
        switch self.sym_map.get(&s) {
            Some(k) => {
                return *k;
            },
            None => {},
        }
        self.b.syms.push(s);
        let k = self.b.syms.len() as u32 - 1;
        self.sym_map.insert(s, k);
        return k;
    }

    fn symaddr(self: &mut Self, name: str, kind: u8) Value {
        let k = self.sym(name, kind);
        return self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
    }

    // Symbol `name` is a C library's (`Sym.ext`).
    fn mark_ext(self: &mut Self, name: str) {
        let s = self.pkg.find_symbol(name);
        self.pkg.syms.index_mut(s as usize).ext = true;
    }

    // C function `name` takes a `Secret` (`Sym.sec`): no body may call it or take its address (`lir::ct`).
    fn mark_sec(self: &mut Self, name: str) {
        let s = self.pkg.symbol(name, SK_FUNC);
        self.pkg.syms.index_mut(s as usize).sec = true;
    }

    // A call of `name` with `args` of types `tys` (each a type code or AGG | layout) and result `ret`.
    fn call_sym(self: &mut Self, name: str, args: []Value, tys: []u32, ret: u32) Value {
        let sg = self.b.signature(tys, tys.len() as u32, false, ret);
        let at = self.b.pool_list(args);
        let k = self.sym(name, SK_FUNC);
        let rty = ast::pick((ret & AGG) != 0, T_NONE, ret as u8);
        return self.inst(O_CALL, rty, args.len() as u16, k, sg, at);
    }

    // The zero of type `ty`: the entry block's for a variable's type, else one here.
    fn zero(self: &mut Self, ty: u8) Value {
        switch self.zeros.get(&(ty as u32)) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        return self.zero_here(ty);
    }

    const fn fail_v(self: &mut Self, why: str<'static>) Value {
        let _ = self.fail(why);
        return VNONE;
    }

    // ---- SSA variables ----

    const fn dkey(blk: u32, var: u32) u64 {
        return blk as u64 << 32 | var as u64;
    }

    fn write_var(self: &mut Self, var: u32, v: Value) {
        self.defs.insert(Lower::dkey(self.cur, var), v);
        self.cv[var as usize] = self.view as u64 << 32 | v as u64;
        // Blocks are lowered in order, so the positions stay ascending.
        let r = self.rpo[self.cur as usize];
        let wp = self.wpos.index_mut(var as usize);
        if wp.len() == 0 || wp[wp.len() - 1] != r {
            wp.push(r);
        }
    }

    // Whether `var` enters merge block `blk` as it leaves its immediate dominator `d`: no block between
    // them in order is a loop header or writes `var`. A path from `d` to `blk` without a back edge only
    // passes such blocks, and one with a back edge passes a loop header between them.
    fn through_idom(self: &Self, var: u32, d: u32, blk: u32) bool {
        let rd = self.rpo[d as usize];
        let rb = self.rpo[blk as usize];
        if self.hdr_before[rb as usize + 1] != self.hdr_before[rd as usize + 1] {
            return false;
        }
        let wp = &self.wpos[var as usize];
        let i = switch wp.binary_search(&rd) {
            Ok(i) => i + 1,
            Err(i) => i,
        };
        return i == wp.len() || wp[i] >= rb;
    }

    // Start a view: the values cached in the views before are not valid in it.
    const fn new_view(self: &mut Self) {
        if self.view == 0xFFFFFFFF {
            for i in 0..self.cv.len() {
                self.cv[i] = 0;
            }
            self.view = 0;
        }
        self.view += 1;
    }

    // The value of `var` at the end of core block `blk` (at the current point when it is the block
    // being lowered): its last write, else through a single predecessor, else a phi.
    fn read_var(self: &mut Self, var: u32, blk: u32) Value {
        if blk == self.cur && (self.cv[var as usize] >> 32) as u32 == self.view {
            return self.cv[var as usize] as u32;
        }
        self.scratch.truncate(0);
        let mut k = blk;
        let mut v = VNONE;
        // A chain of single predecessors visits each block at most once.
        for _ in 0..self.lblk.len() + 2 {
            switch self.defs.get(&Lower::dkey(k, var)) {
                Some(x) => {
                    v = *x;
                    break;
                },
                None => {},
            }
            if k == self.virt {
                v = self.zero(self.var_ty[var as usize]);
                break;
            }
            let p0 = self.npred[k as usize];
            let np = self.npred[k as usize + 1] - p0;
            if np == 1 {
                self.scratch.push(k);
                k = self.preds[p0 as usize];
                continue;
            }
            if np == 0 {
                v = self.zero(self.var_ty[var as usize]);
                break;
            }
            if self.through_idom(var, self.idom[k as usize], k) {
                self.scratch.push(k);
                k = self.idom[k as usize];
                continue;
            }
            self.phis.push(Phi { blk: k, var: var, ty: self.var_ty[var as usize], ops: 0, nops: 0, repl: VNONE });
            v = VPARAM | PHI_TAG | self.phis.len() as u32 - 1;
            self.defs.insert(Lower::dkey(k, var), v);
            break;
        }
        for i in 0..self.scratch.len() {
            self.defs.insert(Lower::dkey(self.scratch[i], var), v);
        }
        if blk == self.cur {
            self.cv[var as usize] = self.view as u64 << 32 | v as u64;
        }
        return v;
    }

    // `v` after the phis replaced so far.
    const fn find(self: &Self, v: Value) Value {
        let mut x = v;
        // Each step follows a replacement made earlier: at most one per phi.
        for _ in 0..self.phis.len() + 1 {
            if (x & VPARAM) == 0 || (x & PHI_TAG) == 0 || x == VNONE {
                return x;
            }
            let r = self.phis[(x & ~(VPARAM | PHI_TAG)) as usize].repl;
            if r == VNONE {
                return x;
            }
            x = r;
        }
        return x;
    }
}

// How a call argument passes (`arg_mode`), the adjustments the C emitter makes at a call.
const AM_VAL: u8 = 0;
const AM_DEREF: u8 = 1; // the parameter takes the value the reference operand points at
const AM_REF: u8 = 2; // the parameter takes the operand's address
const AM_BOX: u8 = 3; // a Box operand passes its payload pointer
const AM_BOXREF: u8 = 4; // a reference to a Box passes the Box's payload pointer
const AM_F64: u8 = 5; // an f32 operand widens to the f64 parameter
const AM_WIDE: u8 = 6; // a wide literal into a scalar parameter passes its low limb
const AM_ZST_REF: u8 = 7; // a zero-sized operand by reference: the sentinel
const AM_VARARG: u8 = 8; // past a variadic callee's parameters: C's default promotions

extend Lower {
    /// Lower `b`, the body of symbol `name`: a closure's when `cnode` names its node in module `cm`.
    /// A refusal goes to `fails`.
    pub(package) fn body(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        name: str,
        cm: ModuleId,
        cnode: NodeId,
        noret: bool,
    ) bool {
        self.nbodies += 1;
        let s0 = self.pkg.find_symbol(name);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true; // an emission of a body already lowered
        }
        let cd = c.collect_demand;
        let ro = c.mg.rec_on;
        // A native build compiles what the body calls, which the C may have inlined away; a check of the
        // LIR leaves the C untouched. The TU cache journals what the rendering demanded, or the lowering's
        // demands where the body renders no C.
        c.collect_demand = cd && Lower::p(c).native;
        c.mg.rec_on = ro && !c.renders(b.module);
        self.err = "";
        self.dbg = self.dump.len() != 0 && self.dump.as_str() == name;
        let rep = Lower::p(c).opt_rep;
        if rep != null && unsafe (*rep).on {
            self.rep_fn.clear();
            self.rep_fn.push_str(name);
            self.rep_batch.truncate(0);
        }
        if self.branch_hints {
            self.bh_fn.clear();
            self.bh_fn.push_str(name);
            self.bh_seq = 0;
            self.bh_skip = b.module as i32 == self.rt_branch_hints_mod || b.module as i32 == self.rt_sampler_mod || name.starts_with(
                "__sc_bh_",
            ) || name.starts_with("__sc_sp_");
        } else {
            self.bh_skip = true;
        }
        let ok = self.body_i(c, b, name, cm, cnode, noret);
        if rep != null && unsafe (*rep).on {
            if ok {
                unsafe (*rep).push_batch(&mut self.rep_batch);
            } else {
                self.rep_batch.truncate(0);
            }
        }
        c.collect_demand = cd;
        c.mg.rec_on = ro;
        if !ok {
            self.fails.push(LFail { sym: String::from_str(name), why: self.err });
            if self.dbg || self.dump.len() != 0 && self.dump.as_str() == self.err {
                eprint("lir: refused {}: {}\n{}", name, self.err, irp::print_body(b).as_str());
            }
            return false;
        }
        self.tidy();
        // The statements whose instructions the tidy removed leave their locations.
        self.b.compact_lines(&mut self.ls.lmap);
        let s = if s0 != NONE {
            s0
        } else {
            self.pkg.symbol(name, SK_FUNC)
        };
        let _ = self.pkg.define(s, &self.b);
        self.pend.push(s);
        if self.ctr != NONE && self.pkg.syms[self.ctr as usize].def == NONE {
            let nb: []u8 = [];
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(self.ctr, 8 * (self.lblk.len() as u32).max(1), 3, false, nb, nr);
            self.pend.push(self.ctr);
        }
        if cnode == NODE_NONE {
            self.item_attrs(c, s, b.owner.module, b.owner.node);
        }
        // A test without parameters runs in the CTFE comparison.
        let oa = Lower::ast(c, b.owner.module);
        if cnode == NODE_NONE && b.owner.node != NODE_NONE && b.args == 0 && oa.attr_of(
            b.owner.node,
            AttrKind::ATTR_TEST,
        ) != null {
            self.tests.push(LTest { sym: String::from_str(name), m: b.owner.module, node: b.owner.node });
        }
        return true;
    }

    fn reset(self: &mut Self, m: ModuleId) {
        self.m = m;
        self.ctr = NONE;
        self.b.clear();
        self.li.truncate(0);
        self.var_ty.truncate(0);
        self.spc = NONE;
        self.tick_val = VNONE;
        self.defs.clear_keeping(KEEP_SLOTS);
        self.phis.truncate(0);
        self.phi_ops.truncate(0);
        self.lblk.truncate(0);
        self.npred.truncate(0);
        self.preds.truncate(0);
        self.hints.truncate(0);
        self.edges.truncate(0);
        self.panics.clear_keeping(KEEP_SLOTS);
        self.pan_list.truncate(0);
        self.pan_loc.truncate(0);
        self.sym_map.clear_keeping(KEEP_SLOTS);
        self.zeros.clear_keeping(KEEP_SLOTS);
        self.lays.clear_keeping(KEEP_SLOTS);
        self.loc = 0;
        self.ret_ptr = VNONE;
        self.env = VNONE;
        self.opt = false;
        self.upack.clear_keeping(KEEP_SLOTS);
        self.uoffs.truncate(0);
    }

    fn body_i(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        name: str,
        cm: ModuleId,
        cnode: NodeId,
        noret: bool,
    ) bool {
        self.reset(b.module);
        self.opt = Lower::p(c).lir_opt;
        self.bm = b.module;
        self.noret = noret;
        self.file = self.file_of(c, b.module);
        let oa = Lower::ast(c, b.owner.module);
        // A naked function's code is its assembly: the generators read its `O_ASM`s alone.
        self.b.naked = cnode == NODE_NONE && b.owner.node != NODE_NONE && (oa.unsafe_claims(b.owner.node) & UNSAFE_NAKED) != 0;
        self.b.tail_call = cnode == NODE_NONE && b.owner.node != NODE_NONE && oa.attr_of(
            b.owner.node,
            AttrKind::ATTR_TAIL_CALL,
        ) != null;
        // `@associative_math` on the function (its closures' bodies too): its float operations reassociate.
        self.b.fmath = ast::pick(
            b.owner.node != NODE_NONE && oa.attr_of(b.owner.node, AttrKind::ATTR_ASSOCIATIVE_MATH) != null,
            FM_ASSOC,
            0u8,
        );
        // `@constant_time` on the function (its closures' bodies too): `lir::ct` checks the body.
        self.b.ct = b.owner.node != NODE_NONE && oa.attr_of(b.owner.node, AttrKind::ATTR_CONSTANT_TIME) != null;
        // A function with more features than the build's (`@target_feature`, a run-time copy): its own
        // registers and instructions.
        self.b.cpu = c.body_cpu();
        // Prover-discharged body flags (`BF_TOTAL` -> `PF_TOTAL`) and `ensures` return-summary seeds.
        self.b.pflags = ast::pick((b.body_flags & irc::BF_TOTAL) != 0, PF_TOTAL, 0u8);
        self.b.seed_ret_flags = b.ret_flags;
        self.b.seed_ret_rel = b.ret_rel;
        self.b.seed_ret_lo = b.ret_lo;
        self.b.seed_ret_hi = b.ret_hi;
        // Captures: the trailing argument locals of a closure body, read through its env.
        let mut ncaps: u32 = 0;
        let mut nparams = b.args;
        let mut byref_caps: u64 = 0;
        if cnode != NODE_NONE {
            let cf = switch Lower::ast(c, cm).closure_fact_ref(cnode) {
                Some(cf) => *cf,
                None => {
                    return self.fail("closure-fact");
                },
            };
            ncaps = cf.ncaps;
            nparams = cf.nparams;
            byref_caps = cf.mut_caps | cf.ref_caps;
            if b.args != nparams + ncaps {
                return self.fail("closure-args");
            }
        }
        let cap_base = b.returns + nparams;
        // Which locals need memory (a projection other than through a pointer, an address taken), and
        // which have their address escape (then no result is written straight into them).
        let n = b.locals_len();
        let mut mem = replace(&mut self.ls.bi_mem, Vector::<bool>::new());
        fill(&mut mem, n, false);
        self.escaped.truncate(0);
        self.escaped.resize_default(n);
        if !self.scan(c, b, &mut mem) || !self.untyped(c, b) {
            self.ls.bi_mem = mem;
            return false;
        }
        for l in 0..n {
            let d = b.local(l as u32);
            let mut info = LInfo { kind: LK_MEM, byref: false, ti: TyI { cls: VC_ZST }, var: NONE, addr: VNONE };
            if d.storage == irc::LS_STATIC_REF {
                info.kind = LK_STATIC;
                if !self.ty(c, b.module, d.ty, &mut info.ti) {
                    self.ls.bi_mem = mem;
                    return false;
                }
            } else if ncaps != 0 && l as u32 >= cap_base && l as u32 < cap_base + ncaps {
                info.kind = LK_CAP;
                info.byref = (byref_caps >> (l as u32 - cap_base) as u64 & 1) != 0;
                if !self.ty(c, b.module, d.ty, &mut info.ti) {
                    self.ls.bi_mem = mem;
                    return false;
                }
            } else if d.ty == TYPE_NONE && self.upack.contains_key(&(l as u32)) {
                // An untyped local a call of several results fills: the results' memory.
                let lt = (*self.upack.get(&(l as u32)).unwrap() >> 32) as u32;
                if lt == NONE {
                    info.kind = LK_ZST;
                    info.ti = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
                } else {
                    info.ti = TyI {
                        cls: VC_MEM,
                        mty: T_NONE,
                        size: self.b.pool[lt as usize],
                        align: 1u32 << self.b.pool[lt as usize + 1],
                    };
                }
            } else {
                if !self.ty(c, b.module, d.ty, &mut info.ti) {
                    if self.dbg {
                        eprint("lir-debug local {} of {}\n", l, b.locals_len());
                    }
                    self.ls.bi_mem = mem;
                    return false;
                }
                if info.ti.cls == VC_ZST {
                    info.kind = LK_ZST;
                } else if info.ti.cls == VC_SCALAR && !mem[l] && !(b.returns > 1 && l as u32 < b.returns) {
                    info.kind = LK_VAR;
                    info.var = self.var_ty.len() as u32;
                    self.var_ty.push(info.ti.mty);
                }
            }
            self.li.push(info);
        }
        self.ls.bi_mem = mem;
        if !self.cfg(b) {
            return false;
        }
        if !self.entry(c, b, ncaps, nparams, cap_base, cnode == NODE_NONE && self.variadic(c, b)) {
            return false;
        }
        let skip_ctr = self.m as i32 == self.rt_counts_mod || self.m as i32 == self.rt_sampler_mod || name.starts_with(
            "__sc_bc_",
        ) || name.starts_with("__sc_sp_") || name.starts_with("__sc_rt_bc_") || name == "sc_runtime__posix_thread_tramp" || name == "sc_runtime__thread_tramp";
        self.ctr = if self.counts && !skip_ctr {
            self.pkg.symbol(format("{}{}", COUNTER_PREFIX, name).as_str(), SK_DATA)
        } else {
            NONE
        };
        let mut e0: usize = 0;
        for k in 0..self.order.len() {
            let blk = self.order[k];
            // A block whose one predecessor is the block lowered last continues its view, and the LIR
            // block that one ended in when its `jmp` is the one edge to it.
            let p0 = self.npred[blk as usize];
            let next = self.npred[blk as usize + 1] - p0 == 1 && self.preds[p0 as usize] == self.cur;
            if !next {
                self.new_view();
            }
            let joined = next && self.join_last(blk, e0);
            e0 = self.edges.len();
            self.cur = blk;
            if !joined {
                self.b.begin(self.lblk[blk as usize]);
            }
            if self.ctr != NONE {
                self.count_block(blk);
            }
            if !self.lower_block(c, b, blk) {
                return false;
            }
        }
        if self.prof.len() != 0 {
            self.profile_blocks(name);
        }
        return self.finish(name);
    }

    // The blocks the training runs entered at most once per PROF_COLD entries of function `name` (never,
    // too), of a function that ran, are unlikely: the optimizer's estimate makes them rare, so the layout
    // puts them last and the inliner leaves their calls (LLVM's and RyuJIT's profile-guided block weights).
    // A profile of each Core IR block only, of as many as the body has.
    fn profile_blocks(self: &mut Self, name: str) {
        let nb = self.lblk.len();
        let v = switch self.prof.get(&fnv(name)) {
            Some(v) => v.clone(),
            None => Vector::<u64>::new(),
        };
        if v.len() != nb || nb == 0 {
            return;
        }
        let mut ran = false;
        for k in 0..nb {
            ran = ran || v[k] != 0;
        }
        if !ran {
            return;
        }
        let nlb = self.b.blocks.len();
        self.b.counts.truncate(0);
        self.b.counts.resize_default(nlb);
        let mut mapped = Vector::<bool>::new();
        mapped.resize_default(nlb);
        for k in 0..nb {
            let lb = self.lblk[k];
            if lb != NONE && lb as usize < nlb {
                self.b.counts[lb as usize] = v[k];
                mapped[lb as usize] = true;
                if v[k] * PROF_COLD <= v[0] {
                    self.b.blocks.index_mut(lb as usize).flags |= BLOCK_UNLIKELY;
                }
            }
        }
        let mut cur_c = v[0];
        for lb in 0..nlb {
            if mapped[lb] {
                cur_c = self.b.counts[lb];
            } else if (self.b.blocks[lb].flags & BLOCK_RARE) == 0 {
                self.b.counts[lb] = cur_c;
            }
        }
        self.profile_odds(&v);
    }

    // Each branch between Core IR blocks gets the odds of its edges (`BR_ODDS`) from counts `v` of the
    // blocks: an edge into a block of one predecessor ran as often as that block, and the other edge out
    // of a branch that begins its block ran the rest of that block's runs.
    fn profile_odds(self: &mut Self, v: &Vector<u64>) {
        // Per LIR block, the Core IR block it begins (NONE: one the lowering added).
        let mut core = Vector::<u32>::new();
        for _ in 0..self.b.blocks.len() {
            core.push(NONE);
        }
        for k in 0..self.lblk.len() {
            if self.lblk[k] != NONE {
                core[self.lblk[k] as usize] = k as u32;
            }
        }
        for lb in 0..self.b.blocks.len() {
            let bk = self.b.blocks[lb];
            if bk.len == 0 || self.b.insts[(bk.start + bk.len - 1) as usize].op != O_BR {
                continue;
            }
            let at = (bk.start + bk.len - 1) as usize;
            let t = self.b.insts[at];
            let (kt, kf) = (core[self.edges[t.b as usize].to as usize], core[self.edges[t.c as usize].to as usize]);
            let (ot, of) = (self.one_pred(kt), self.one_pred(kf));
            let src = if core[lb] != NONE {
                v[core[lb] as usize]
            } else {
                0
            };
            let (wt, wf) = if ot && of {
                (v[kt as usize], v[kf as usize])
            } else if ot && core[lb] != NONE && src >= v[kt as usize] {
                (v[kt as usize], src - v[kt as usize])
            } else if of && core[lb] != NONE && src >= v[kf as usize] {
                (src - v[kf as usize], v[kf as usize])
            } else {
                (0u64, 0u64)
            };
            if wt + wf != 0 {
                self.b.insts[at].aux = (wt * BR_ODDS as u64 / (wt + wf) + 1) as u16;
            }
        }
    }

    // Whether Core IR block `k` (NONE: none) has one predecessor.
    const fn one_pred(self: &Self, k: u32) bool {
        return k != NONE && self.npred[k as usize + 1] - self.npred[k as usize] == 1;
    }

    // One more execution of Core IR block `blk`, which begins here, in its word of the thread's counter
    // buffer (`__sc_bcr.main + __sc_bc_delta`, rewritten to `__sc_bcr.main` + offset in `count_registry`).
    fn count_block(self: &mut Self, blk: u32) {
        let td = self.symaddr("__sc_bc_delta", SK_TLS);
        let delta = self.load_tagged(self.ptr_int(), td, 0, false, TBAA_COUNT_DELTA << MEM_TBAA_SHIFT);
        let k = self.sym_of(self.ctr);
        let base = self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
        let p = self.inst(O_PTRADD, T_PTR, 1, base, delta, 0);
        let tag = TBAA_COUNT << MEM_TBAA_SHIFT;
        let off = blk * 8;
        let v = self.load_tagged(T_I64, p, off, false, tag);
        let w = self.arith(O_ADD, v, self.iconst(T_I64, 1));
        self.store_tagged(w, p, off, false, tag);
    }

    // Drop the `jmp` that ends the LIR block lowered last when it is the one edge (of those made since
    // `e0`, when the block lowered last began) to `blk`'s block, so `blk` continues that block. The
    // block left empty is not reached.
    fn join_last(self: &mut Self, blk: u32, e0: usize) bool {
        let lb = self.b.current();
        let to = self.lblk[blk as usize];
        if self.b.blocks[lb as usize].len == 0 || self.b.blocks[lb as usize].flags != self.b.blocks[to as usize].flags {
            return false;
        }
        let t = self.b.insts[self.b.insts.len() - 1];
        if t.op != O_JMP || self.edges[t.a as usize].to != to {
            return false;
        }
        for e in e0..self.edges.len() {
            if self.edges[e].to == to && e != t.a as usize {
                return false;
            }
        }
        self.b.pop();
        return true;
    }

    // Whether `b` is a function defined with a variadic tail.
    fn variadic(self: &Self, c: &cbe::CEmit, b: &irc::CoreBody) bool {
        if b.owner.node == NODE_NONE {
            return false;
        }
        let on = Lower::ast(c, b.owner.module).at_const(b.owner.node);
        return on.kind == NodeKind::NODE_FUNCTION && Lower::ast(c, b.owner.module).ext(b.owner.node).function.is_variadic();
    }

    // Mark in `mem` the locals that need memory and in `escaped` those whose address escapes.
    fn scan(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, mem: &mut Vector<bool>) bool {
        for p in 0..b.places_len() {
            let pl = b.place(p as u32);
            if pl.proj_len == 0 || mem[pl.base as usize] {
                continue;
            }
            let first = b.proj(pl.proj_start);
            if first.kind == irc::PJ_DEREF {
                continue;
            }
            // A field or an index through a pointer local reads the pointer.
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, b.module, b.local(pl.base).ty, &mut ti) {
                return false;
            }
            if !(ti.cls == VC_SCALAR && ti.mty == T_PTR) {
                mem[pl.base as usize] = true;
            }
        }
        for si in 0..b.stmts_len() {
            let s = b.stmt_ref(si as u32);
            if s.kind != irc::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue_ref(s.rvalue);
            if rv.kind == irc::RV_REF || rv.kind == irc::RV_ADDR || rv.kind == irc::RV_SLICE {
                self.take_addr(b, rv.a, mem);
            } else if rv.kind == irc::RV_CLOSURE && rv.b != 0 {
                let cf = switch Lower::ast(c, rv.item.module).closure_fact_ref(rv.item.node) {
                    Some(cf) => *cf,
                    None => {
                        return self.fail("closure-fact");
                    },
                };
                let by = cf.mut_caps | cf.ref_caps;
                for i in 0..rv.b {
                    let op = b.operand(b.oper_arg((rv.a + i) as usize));
                    if (by >> i as u64 & 1) != 0 && op.kind != irc::OP_CONST {
                        self.take_addr(b, op.data, mem);
                    }
                }
            } else if rv.kind == irc::RV_INTRINSIC && (rv.c == irc::IN_VA_START || rv.c == irc::IN_VA_END) {
                self.take_addr(b, s.place, mem);
            }
        }
        for bi in 0..b.blocks_len() {
            let t = &b.block_ref(bi as u32).term;
            if t.kind != irc::TM_CALL || t.callee.node == NODE_NONE {
                continue;
            }
            for i in 0..t.args_len {
                let opid = b.oper_arg((t.args_start + i) as usize);
                let op = b.operand(opid);
                if op.kind == irc::OP_CONST {
                    continue;
                }
                // An interface method resolves to its implementation at the call: either reference rule.
                let am = self.arg_mode(c, b, t.callee, i, opid);
                if am == AM_REF {
                    self.take_addr(b, op.data, mem);
                }
            }
        }
        return true;
    }

    const fn take_addr(self: &mut Self, b: &irc::CoreBody, pid: u32, mem: &mut Vector<bool>) {
        let pl = b.place(pid);
        if pl.proj_len == 0 || b.proj(pl.proj_start).kind != irc::PJ_DEREF {
            mem[pl.base as usize] = true;
            self.escaped[pl.base as usize] = true;
        }
    }

    // The reachable core blocks in reverse postorder (`order`), their LIR blocks and predecessors.
    fn cfg(self: &mut Self, b: &irc::CoreBody) bool {
        let nb = b.blocks_len();
        self.virt = nb as u32;
        self.lblk.resize_default(nb);
        for k in 0..nb {
            self.lblk[k] = NONE;
        }
        self.order.truncate(0);
        // The successors of every block, once.
        self.sat.truncate(0);
        self.sl.truncate(0);
        for k in 0..nb {
            self.sat.push(self.sl.len() as u32);
            Lower::succs(b, k as u32, &mut self.sl);
        }
        self.sat.push(self.sl.len() as u32);
        self.ls.cf_post.truncate(0);
        self.ls.cf_stack.truncate(0);
        fill(&mut self.ls.cf_seen, nb, false);
        self.ls.cf_seen[b.entry as usize] = true;
        self.ls.cf_stack.push(b.entry as u64 << 32);
        // Each block enters once and each edge is taken once.
        while self.ls.cf_stack.len() != 0 {
            let top = self.ls.cf_stack.len() - 1;
            let blk = (self.ls.cf_stack[top] >> 32) as u32;
            let next = self.ls.cf_stack[top] as u32;
            let e = self.sat[blk as usize] + next;
            if e < self.sat[blk as usize + 1] {
                self.ls.cf_stack[top] = blk as u64 << 32 | (next + 1) as u64;
                let s = self.sl[e as usize];
                if s as usize >= nb {
                    return self.fail("successor");
                }
                if !self.ls.cf_seen[s as usize] {
                    self.ls.cf_seen[s as usize] = true;
                    self.ls.cf_stack.push(s as u64 << 32);
                }
                continue;
            }
            self.ls.cf_post.push(blk);
            self.ls.cf_stack.truncate(top);
        }
        for k in 0..self.ls.cf_post.len() {
            self.order.push(self.ls.cf_post[self.ls.cf_post.len() - 1 - k]);
        }
        // Predecessors, each once, by block; the virtual entry block precedes the core entry.
        self.ls.cf_pairs.truncate(0);
        self.ls.cf_pairs.push(b.entry as u64 << 32 | self.virt as u64);
        for k in 0..self.order.len() {
            let blk = self.order[k];
            for e in self.sat[blk as usize]..self.sat[blk as usize + 1] {
                self.ls.cf_pairs.push(self.sl[e as usize] as u64 << 32 | blk as u64);
            }
        }
        self.ls.cf_pairs.sort();
        self.npred.resize_default(nb + 2);
        let mut j: usize = 0;
        for k in 0..nb + 2 {
            self.npred[k] = self.preds.len() as u32;
            while j < self.ls.cf_pairs.len() && (self.ls.cf_pairs[j] >> 32) as usize == k {
                let pr = self.ls.cf_pairs[j] as u32;
                if self.preds.len() as u32 == self.npred[k] || self.preds[self.preds.len() - 1] != pr {
                    self.preds.push(pr);
                }
                j += 1;
            }
        }
        self.dominators();
        return true;
    }

    // The positions, the immediate dominators (Cooper, Harvey and Kennedy) and the loop headers of the
    // reachable blocks.
    fn dominators(self: &mut Self) {
        let nb = self.lblk.len();
        let n = self.order.len();
        fill(&mut self.rpo, nb + 1, NONE);
        self.rpo[nb] = 0;
        for k in 0..n {
            self.rpo[self.order[k] as usize] = k as u32 + 1;
        }
        fill(&mut self.idom, nb + 1, NONE);
        self.idom[nb] = nb as u32;
        let mut changed = true;
        // Each pass fixes the dominator of one more block at least.
        for _ in 0..n + 1 {
            if !changed {
                break;
            }
            changed = false;
            for k in 0..n {
                let blk = self.order[k] as usize;
                let mut d = NONE;
                for q in self.npred[blk]..self.npred[blk + 1] {
                    let p = self.preds[q as usize];
                    if self.idom[p as usize] != NONE {
                        d = if d == NONE {
                            p
                        } else {
                            self.common_dom(p, d)
                        };
                    }
                }
                if d != self.idom[blk] {
                    self.idom[blk] = d;
                    changed = true;
                }
            }
        }
        fill(&mut self.hdr_before, n + 2, 0);
        for k in 0..n {
            let blk = self.order[k] as usize;
            let mut h: u32 = 0;
            for q in self.npred[blk]..self.npred[blk + 1] {
                if self.rpo[self.preds[q as usize] as usize] > k as u32 {
                    h = 1;
                }
            }
            self.hdr_before[k + 2] = self.hdr_before[k + 1] + h;
        }
    }

    // The nearest common dominator of `a` and `b`.
    const fn common_dom(self: &Self, a: u32, b: u32) u32 {
        let mut x = a;
        let mut y = b;
        // Each step moves one of them up the tree, to a smaller position.
        for _ in 0..2 * self.rpo.len() + 2 {
            if x == y {
                break;
            }
            if self.rpo[x as usize] > self.rpo[y as usize] {
                x = self.idom[x as usize];
            } else {
                y = self.idom[y as usize];
            }
        }
        return x;
    }

    // The successors of core block `blk`, appended to `out`.
    fn succs(b: &irc::CoreBody, blk: u32, out: &mut Vector<u32>) {
        let t = b.block(blk).term;
        if t.kind == irc::TM_SWITCH {
            for k in 0..t.sw_len {
                out.push(b.switch_pair((t.sw_start + k) as usize) as u32);
            }
        }
        if t.kind != irc::TM_RETURN && t.kind != irc::TM_UNREACHABLE && t.t0 != irc::IR_NONE {
            out.push(t.t0);
        }
    }
}

extend Lower {
    // `Body.refs` of parameter local `l`: a reference's referent bytes, exclusive (REF_NOALIAS) for a
    // `&mut` the body does not rebind, which the language makes the only path to them during the call,
    // read-only (REF_READONLY) for a `&T` the body does not rebind whose `T` holds no `UnsafeCell`
    // (`frozen`), which the language keeps unchanged during the call; 0 for any other parameter or a
    // referent of no known size.
    fn ref_of(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, l: u32) u32 {
        let mut rm = b.module;
        let mut rt = b.local(l).ty;
        let y = Lower::resolved(c, b.module, rt, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_REFERENCE {
            return 0;
        }
        let e = self.err;
        let mut ei = TyI { cls: 0 };
        if !self.ty(c, rm, y.as_data.elem, &mut ei) {
            self.err = e;
            return 0;
        }
        if ei.cls == VC_ZST || ei.size == 0 || ei.size > REF_BYTES {
            return 0;
        }
        let mt = y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
        let fixed = !b.local(l).is_mutable;
        return ei.size | if mt && fixed {
            REF_NOALIAS
        } else if !mt && fixed && self.frozen_top(c, rm, y.as_data.elem) {
            REF_READONLY
        } else {
            0u32
        };
    }

    // `Body.owned` of parameter `k` whose referent/value has type `(m, t)`: its `@owned` pointer fields
    // (`owned_fields`), whose buffers hold no `UnsafeCell` when `shared` (a `&T`).
    fn owned_of_type(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, k: u64, shared: bool) {
        // A concrete referent's fields are the same in every body: found once.
        let (gm, gt) = self.grounded(c, m, t);
        let key = Lower::tkey(c, gm, gt) ^ shared as u64 << 62;
        if let Some(v) = self.cc.ocache.get(&key) {
            let at = (*v >> 32) as usize;
            for x in at..at + (*v & 0xFFFFFFFF) as usize {
                self.b.owned.push(k << 32 | self.cc.opool[x] as u64);
            }
            return;
        }
        let mut offs = Vector::<u32>::new();
        self.owned_fields(c, m, t, 0, shared, FROZEN_DEPTH, &mut offs);
        for x in 0..offs.len() {
            self.b.owned.push(k << 32 | offs[x] as u64);
        }
        if Lower::same_in_every_body(c, gm, gt) {
            self.cc.ocache.insert(key, self.cc.opool.len() as u64 << 32 | offs.len() as u64);
            self.cc.opool.extend_copy(&offs);
        }
    }

    // Bitmask of pointer-sized offsets (`0..16`) holding `@owned` pointer fields of local type `(m, t)`.
    fn owned_slot_mask(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) u16 {
        let pb = self.pkg.ptr_bytes;
        if pb == 0 {
            return 0;
        }
        let (gm, gt) = self.grounded(c, m, t);
        let key = Lower::tkey(c, gm, gt);
        let mut mask: u16 = 0;
        if let Some(v) = self.cc.ocache.get(&key) {
            let at = (*v >> 32) as usize;
            for x in at..at + (*v & 0xFFFFFFFF) as usize {
                let off = self.cc.opool[x];
                if off % pb == 0 && off / pb < 16 {
                    mask |= 1u16 << (off / pb) as u16;
                }
            }
            return mask;
        }
        let mut offs = Vector::<u32>::new();
        self.owned_fields(c, m, t, 0, false, FROZEN_DEPTH, &mut offs);
        for x in 0..offs.len() {
            let off = offs[x];
            if off % pb == 0 && off / pb < 16 {
                mask |= 1u16 << (off / pb) as u16;
            }
        }
        if Lower::same_in_every_body(c, gm, gt) {
            self.cc.ocache.insert(key, self.cc.opool.len() as u64 << 32 | offs.len() as u64);
            self.cc.opool.extend_copy(&offs);
        }
        return mask;
    }

    // `Body.owned` of reference parameter local `l`, the body's parameter `k`: the `@owned` pointer fields
    // of its referent (`owned_fields`), whose buffers hold no `UnsafeCell` when `shared` (a `&T`).
    fn owned_of(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, l: u32, k: u64, shared: bool) {
        let mut rm = b.module;
        let mut rt = b.local(l).ty;
        let y = Lower::resolved(c, b.module, rt, &mut rm, &mut rt);
        self.owned_of_type(c, rm, y.as_data.elem, k, shared);
    }

    // Whether expression `e` of module `dm`'s struct invariant asserts `owns_array::<...>(self.<fname>, ...)`
    // Whether AST expr `e` is `self.<fname> == null` (or a conjunction containing it).
    const fn is_self_field_null(c: &cbe::CEmit, dm: ModuleId, e: NodeId, fname: str, depth: u32) bool {
        if e == NODE_NONE || (e & ast::NODE_BODY) != 0 || depth == 0 {
            return false;
        }
        let a = Lower::ast(c, dm);
        let n = a.at_const(e);
        if n.kind == NodeKind::NODE_BINARY {
            let b = n.as_binary();
            if b.op == tt::TokenType::AmpersandAmpersand {
                return Lower::is_self_field_null(c, dm, b.left, fname, depth - 1) || Lower::is_self_field_null(
                    c,
                    dm,
                    b.right,
                    fname,
                    depth - 1,
                );
            }
            if b.op == tt::TokenType::EqualEqual {
                let src = Lower::p(c).modules.at(dm as usize).source.as_str();
                let ln = a.at_const(b.left);
                let rn = a.at_const(b.right);
                let l_null = ln.kind == NodeKind::NODE_LITERAL && ln.as_literal().token_type == tt::TokenType::Null;
                let r_null = rn.kind == NodeKind::NODE_LITERAL && rn.as_literal().token_type == tt::TokenType::Null;
                let fld = if r_null {
                    b.left
                } else if l_null {
                    b.right
                } else {
                    NODE_NONE
                };
                if fld != NODE_NONE && (fld & ast::NODE_BODY) == 0 && a.at_const(fld).kind == NodeKind::NODE_MEMBER {
                    let md = a.at_const(fld).as_member();
                    if !md.path && md.object != NODE_NONE && md.member != NODE_NONE && a.at_const(md.object).kind == NodeKind::NODE_IDENTIFIER && a.at_const(
                        md.member,
                    ).kind == NodeKind::NODE_IDENTIFIER {
                        let osp = a.at_const(md.object).as_data.name.text;
                        let msp = a.at_const(md.member).as_data.name.text;
                        return src.slice(osp.start as usize, osp.end as usize) == "self" && src.slice(
                            msp.start as usize,
                            msp.end as usize,
                        ) == fname;
                    }
                }
            }
        }
        return false;
    }

    // Whether invariant expression `e` unconditionally asserts `owns_array(self.<fname>, ...)` or
    // `A::owns(self.<fname>, ...)` (a top-level `&&` conjunct, or guarded by `self.<fname> == null || ...`).
    // The prover verifies `owns` / `owns_array` as a linear separating ownership fact, giving
    // `self.<fname>` the same exclusivity as `@owned`.
    const fn inv_owns_field(c: &cbe::CEmit, dm: ModuleId, e: NodeId, fname: str, depth: u32) bool {
        if e == NODE_NONE || (e & ast::NODE_BODY) != 0 || depth == 0 {
            return false;
        }
        let a = Lower::ast(c, dm);
        let n = a.at_const(e);
        if n.kind == NodeKind::NODE_BINARY {
            let b = n.as_binary();
            if b.op == tt::TokenType::AmpersandAmpersand {
                return Lower::inv_owns_field(c, dm, b.left, fname, depth - 1) || Lower::inv_owns_field(
                    c,
                    dm,
                    b.right,
                    fname,
                    depth - 1,
                );
            }
            if b.op == tt::TokenType::PipePipe {
                if Lower::is_self_field_null(c, dm, b.left, fname, 4) && Lower::inv_owns_field(
                    c,
                    dm,
                    b.right,
                    fname,
                    depth - 1,
                ) {
                    return true;
                }
                if Lower::is_self_field_null(c, dm, b.right, fname, 4) && Lower::inv_owns_field(
                    c,
                    dm,
                    b.left,
                    fname,
                    depth - 1,
                ) {
                    return true;
                }
                return false;
            }
            return false;
        }
        if n.kind != NodeKind::NODE_CALL {
            return false;
        }
        let cd = n.as_data.call;
        if cd.args.len < 1 || (cd.args.start & ast::NODE_BODY) != 0 {
            return false;
        }
        let mut cal = cd.callee;
        if cal != NODE_NONE && (cal & ast::NODE_BODY) == 0 && a.at_const(cal).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            cal = a.at_const(cal).as_data.specialization.expression;
        }
        if cal == NODE_NONE || (cal & ast::NODE_BODY) != 0 {
            return false;
        }
        let src = Lower::p(c).modules.at(dm as usize).source.as_str();
        let def = a.resolution_def(cal);
        let mut ok_fn = if def.node != NODE_NONE {
            let h = Lower::p(c).prelude_lookup("owns_array", false);
            h.node != NODE_NONE && def.node == h.node && def.module == h.mid
        } else {
            Lower::p(c).modules.at(dm as usize).pkg == loader::PKG_STD && a.at_const(cal).kind == NodeKind::NODE_IDENTIFIER && {
                let csp = a.at_const(cal).as_data.name.text;
                src.slice(csp.start as usize, csp.end as usize) == "owns_array"
            }
        };
        if !ok_fn && a.at_const(cal).kind == NodeKind::NODE_MEMBER {
            let cmd = a.at_const(cal).as_member();
            if cmd.path && cmd.member != NODE_NONE && a.at_const(cmd.member).kind == NodeKind::NODE_IDENTIFIER {
                let csp = a.at_const(cmd.member).as_data.name.text;
                if src.slice(csp.start as usize, csp.end as usize) == "owns" {
                    ok_fn = def.node == NODE_NONE || Lower::ast(c, def.module).at_const(def.node).kind == NodeKind::NODE_FUNCTION && Lower::ast(
                        c,
                        def.module,
                    ).ext(def.node).function.is_spec();
                }
            }
        }
        if !ok_fn {
            return false;
        }
        let mut arg0 = a.list(cd.args)[0];
        if arg0 != NODE_NONE && (arg0 & ast::NODE_BODY) == 0 && a.at_const(arg0).kind == NodeKind::NODE_CAST {
            arg0 = a.at_const(arg0).as_data.cast.expression;
        }
        if arg0 == NODE_NONE || (arg0 & ast::NODE_BODY) != 0 || a.at_const(arg0).kind != NodeKind::NODE_MEMBER {
            return false;
        }
        let md = a.at_const(arg0).as_member();
        if md.path || md.object == NODE_NONE || (md.object & ast::NODE_BODY) != 0 || md.member == NODE_NONE || (md.member & ast::NODE_BODY) != 0 {
            return false;
        }
        if a.at_const(md.object).kind != NodeKind::NODE_IDENTIFIER || a.at_const(md.member).kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let osp = a.at_const(md.object).as_data.name.text;
        let msp = a.at_const(md.member).as_data.name.text;
        return src.slice(osp.start as usize, osp.end as usize) == "self" && src.slice(
            msp.start as usize,
            msp.end as usize,
        ) == fname;
    }

    // Whether field declaration `fnode` of struct `dn` in module `dm` is exclusively owned: marked `@owned`
    // or proven via `invariant owns_array(self.<field>, ...)`.
    const fn is_owned_field(c: &cbe::CEmit, dm: ModuleId, dn: NodeId, fnode: NodeId) bool {
        if fnode == NODE_NONE {
            return false;
        }
        let a = Lower::ast(c, dm);
        if a.attr_of(fnode, AttrKind::ATTR_OWNED) != null {
            return true;
        }
        if a.at_const(fnode).kind != NodeKind::NODE_FIELD {
            return false;
        }
        let (cs, ce) = a.contracts_of(dn);
        if cs == ce {
            return false;
        }
        let fsp = a.at_const(a.at_const(fnode).as_data.field.name).as_data.name.text;
        let fname = Lower::p(c).modules.at(dm as usize).source.as_str().slice(fsp.start as usize, fsp.end as usize);
        for ci in cs..ce {
            let rec = *a.contracts.at(ci as usize);
            if rec.kind == ast::CT_TYPE_INVARIANT && Lower::inv_owns_field(c, dm, rec.expr, fname, 16) {
                return true;
            }
        }
        return false;
    }

    // The `@owned` raw pointer fields of `(m, t)`, a struct or an instance of one, and of the structs it
    // holds by value, at most `depth` levels deep: `base` plus each one's offset into `out`; with
    // `frozen`, only those whose buffer holds no `UnsafeCell`.
    fn owned_fields(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        t: TypeId,
        base: u32,
        frozen: bool,
        depth: u32,
        out: &mut Vector<u32>,
    ) {
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        let (dm, dn) = if y.kind == TypeKind::TYPE_STRUCT {
            (y.module, y.as_data.decl)
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            (it.module, it.decl)
        } else {
            return;
        };
        if Lower::ast(c, dm).at_const(dn).kind != NodeKind::NODE_STRUCT || Lower::ast(c, dm).ext_agg(dn).is_union {
            return;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return;
        }
        for k in 0..fl.len() {
            let f = fl[k];
            if f.t == TYPE_NONE {
                continue;
            }
            if Lower::is_owned_field(c, dm, dn, f.node) {
                let mut pm = f.m;
                let mut pt = f.t;
                let py = Lower::resolved(c, f.m, f.t, &mut pm, &mut pt);
                if py.kind == TypeKind::TYPE_POINTER && (!frozen || self.frozen_top(c, pm, py.as_data.elem)) {
                    out.push(base + f.off);
                }
            } else if depth != 0 {
                self.owned_fields(c, f.m, f.t, base + f.off, frozen, depth - 1, out);
            }
        }
        self.give_fields(fl);
    }

    // `frozen` at FROZEN_DEPTH, once per type of one meaning in every body.
    fn frozen_top(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let (gm, gt) = self.grounded(c, m, t);
        let key = Lower::tkey(c, gm, gt);
        if let Some(z) = self.cc.zcache.get(&key) {
            return *z;
        }
        let z = self.frozen(c, m, t, FROZEN_DEPTH);
        if Lower::same_in_every_body(c, gm, gt) {
            self.cc.zcache.insert(key, z);
        }
        return z;
    }

    // Whether a value of `(m, t)` holds no `UnsafeCell`, conservatively: a scalar, a pointer or a
    // reference (its own bytes), a payload-free enum, or an array, a struct, an enum or an instance of one
    // whose members all are, at most `depth` aggregates deep (an `UnsafeCell` is not).
    fn frozen(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, depth: u32) bool {
        let mut rm = m;
        let mut rt = t;
        let mut y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        // Each step enters one array level: at most 8.
        for _ in 0..8 {
            if y.kind != TypeKind::TYPE_ARRAY {
                break;
            }
            let em = rm;
            y = Lower::resolved(c, em, y.as_data.arr.elem, &mut rm, &mut rt);
        }
        if y.kind == TypeKind::TYPE_BUILTIN {
            return y.builtin() != BuiltinType::BT_VOID && y.builtin() != BuiltinType::BT_VALIST;
        }
        if y.kind == TypeKind::TYPE_ENUM && !Lower::ast(c, y.module).enum_has_payload(y.as_data.decl) {
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            return true;
        }
        if depth == 0 || y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let d = if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            DefId { module: it.module, node: it.decl }
        } else {
            DefId { module: y.module, node: y.as_data.decl }
        };
        if Lower::p(c).is_prelude_item(d, "UnsafeCell") {
            return false;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return false;
        }
        let mut all = true;
        for k in 0..fl.len() {
            if fl[k].t != TYPE_NONE && !self.frozen(c, fl[k].m, fl[k].t, depth - 1) {
                all = false;
                break;
            }
        }
        self.give_fields(fl);
        return all;
    }

    fn ensure_pre_defs(self: &mut Self, c: &cbe::CEmit) {
        if self.pre_defs_init {
            return;
        }
        self.pre_defs_init = true;
        let p = Lower::p(c);
        let hs = p.prelude_lookup("str", true);
        self.str_def_mod = hs.mid;
        self.str_def_node = hs.node;
        let hsl = p.prelude_lookup("Slice", true);
        self.slice_def_mod = hsl.mid;
        self.slice_def_node = hsl.node;
        let hsm = p.prelude_lookup("SliceMut", true);
        self.slicemut_def_mod = hsm.mid;
        self.slicemut_def_node = hsm.node;
        let hv = p.prelude_lookup("Vector", true);
        self.vec_def_mod = hv.mid;
        self.vec_def_node = hv.node;
    }

    // `Body.refs` of aggregate parameter local `l`: REF_INNER | REF_NOALIAS for a by-value `[]mut T` the
    // body does not rebind. The language makes it the only path to its elements during the call (it is
    // not `Copy`, a call's arguments reach no storage a mutable one reaches, and building one from raw
    // parts is `unsafe`), when its element pointer is at offset 0. REF_INNER | REF_READONLY for a `[]T`
    // the body does not rebind whose `T` holds no `UnsafeCell` (`frozen`), or a `str` it does not rebind:
    // the language keeps its elements unchanged during the call (`str::from_raw`'s promise for a `str`).
    // 0 for any other.
    fn view_ref(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, l: u32) u32 {
        if b.local(l).is_mutable && header_written(b, l) {
            return 0;
        }
        let mut rm = b.module;
        let mut rt = b.local(l).ty;
        let y = Lower::resolved(c, b.module, rt, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_INSTANCE && y.kind != TypeKind::TYPE_STRUCT {
            return 0;
        }
        self.ensure_pre_defs(c);
        let text = y.kind == TypeKind::TYPE_STRUCT && self.str_def_node != NODE_NONE && y.as_data.decl == self.str_def_node && y.module == self.str_def_mod;
        if y.kind != TypeKind::TYPE_INSTANCE && !text {
            return 0;
        }
        let mut excl = false;
        if !text {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            excl = self.slicemut_def_node != NODE_NONE && it.decl == self.slicemut_def_node && it.module == self.slicemut_def_mod;
            if !excl && !(self.slice_def_node != NODE_NONE && it.decl == self.slice_def_node && it.module == self.slice_def_mod) {
                return 0;
            }
        }
        let mut f = FIELD_NONE;
        if !self.named_field(c, rm, rt, "ptr", &mut f) || f.off != 0 {
            return 0;
        }
        // The element type: the pointer's. Its size, when it has one, bounds the length (no object is larger
        // than `isize::MAX` bytes): REF_BYTES of a view.
        let mut pm = f.m;
        let mut pt = f.t;
        let py = Lower::resolved(c, f.m, f.t, &mut pm, &mut pt);
        let mut ei = TyI { cls: 0, mty: T_NONE, size: 0, align: 1 };
        let size = ast::pick(
            py.kind == TypeKind::TYPE_POINTER && self.ty(c, pm, py.as_data.elem, &mut ei) && ei.cls != VC_ZST && ei.size <= REF_BYTES,
            ei.size,
            0u32,
        );
        if excl {
            return REF_INNER | REF_NOALIAS | size;
        }
        return if py.kind == TypeKind::TYPE_POINTER && self.frozen_top(c, pm, py.as_data.elem) {
            REF_INNER | REF_READONLY | size
        } else {
            0u32
        };
    }

    // Merge unsigned `[lo, hi]` for parameter `pk_idx` field `(off, mty)` into `Body.field_ranges`.
    fn add_u_field_range(self: &mut Self, pk_idx: u64, off: u32, mty: u8, lo: u64, hi: u64) {
        let nhead = pk_idx << 40 | off as u64 << 8 | mty as u64 << 1;
        if self.b.field_ranges.len() != 0 {
            for x in 0..self.b.field_ranges.len() / 3 {
                if self.b.field_ranges[3 * x] == nhead {
                    let nlo = self.b.field_ranges[3 * x + 1].max(lo);
                    let nhi = self.b.field_ranges[3 * x + 2].min(hi);
                    if nlo <= nhi {
                        self.b.field_ranges[3 * x + 1] = nlo;
                        self.b.field_ranges[3 * x + 2] = nhi;
                    }
                    return;
                }
            }
        }
        self.b.field_ranges.push(nhead);
        self.b.field_ranges.push(lo);
        self.b.field_ranges.push(hi);
    }

    // Always seed `[0, isize::MAX / sizeof(T)]` in `Body.field_ranges` for slice (`[]T`, `[]mut T`,
    // `Slice<T>`, `SliceMut<T>`, `str`) and `Vector<T>` parameters (by value or reference) that do not
    // already carry `REF_INNER | REF_BYTES` in `Body.refs`, plus `cap` and `len <= cap` in `Body.field_rels`
    // for `Vector<T>`. Holds unconditionally because no valid object exceeds `isize::MAX` bytes.
    fn seed_len_range(self: &mut Self, c: &mut cbe::CEmit, pk_idx: u64, m: ModuleId, t: TypeId) {
        if pk_idx >= FREL_K_MASK {
            return;
        }
        let mut rm = m;
        let mut rt = t;
        let mut y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_REFERENCE {
            y = Lower::resolved(c, rm, y.as_data.elem, &mut rm, &mut rt);
        }
        if y.kind != TypeKind::TYPE_INSTANCE && y.kind != TypeKind::TYPE_SLICE && y.kind != TypeKind::TYPE_STRUCT {
            return;
        }
        let mut is_vec = false;
        let mut elem_size: u64 = 0;
        if y.kind == TypeKind::TYPE_SLICE {
            let err0 = self.err;
            let mut ei = TyI { cls: 0, mty: T_NONE, size: 0, align: 1 };
            let ok = self.ty(c, rm, y.as_data.elem, &mut ei);
            self.err = err0;
            if ok && ei.cls != VC_ZST && ei.size != 0 {
                elem_size = ei.size;
            }
        } else {
            self.ensure_pre_defs(c);
            if y.kind == TypeKind::TYPE_STRUCT {
                if self.str_def_node != NODE_NONE && y.as_data.decl == self.str_def_node && y.module == self.str_def_mod {
                    elem_size = 1;
                }
            } else {
                let it = *Lower::ast(c, rm).instance(y.as_data.inst);
                let is_sl = self.slice_def_node != NODE_NONE && it.decl == self.slice_def_node && it.module == self.slice_def_mod || self.slicemut_def_node != NODE_NONE && it.decl == self.slicemut_def_node && it.module == self.slicemut_def_mod;
                is_vec = !is_sl && self.vec_def_node != NODE_NONE && it.decl == self.vec_def_node && it.module == self.vec_def_mod;
                if (is_sl || is_vec) && it.n >= 1 {
                    let err0 = self.err;
                    let mut ei = TyI { cls: 0, mty: T_NONE, size: 0, align: 1 };
                    let ok = self.ty(c, rm, it.args[0], &mut ei);
                    self.err = err0;
                    if ok && ei.cls != VC_ZST && ei.size != 0 {
                        elem_size = ei.size;
                    }
                }
            }
        }
        if elem_size == 0 {
            return;
        }
        let ptr_b = self.pkg.ptr_bytes;
        let len_mty = self.ptr_int();
        let isize_max = mask_of(type_bits(len_mty, ptr_b)) >> 1;
        let hi = isize_max / elem_size;
        // `[]T`, `Slice<T>`, `SliceMut<T>`, `str`, and `Vector<T, A>` all lay out `ptr` at `0`, `len: usize`
        // at `ptr_bytes`, and (for `Vector`) `cap: usize` at `2 * ptr_bytes`.
        let len_off = ptr_b;
        self.add_u_field_range(pk_idx, len_off, len_mty, 0, hi);
        if is_vec {
            let cap_off = ptr_b * 2;
            self.add_u_field_range(pk_idx, cap_off, len_mty, 0, hi);
            if len_off as u64 <= FREL_OFF_MASK && cap_off as u64 <= FREL_OFF_MASK {
                let w0 = FREL_IS_FIELD | pk_idx << FREL_K_SHIFT | len_off as u64 << FREL_OFF_SHIFT | len_mty as u64 << 9 | REL_LE;
                let w1 = FREL_IS_FIELD | pk_idx << FREL_K_SHIFT | cap_off as u64 << FREL_OFF_SHIFT;
                let mut dup = false;
                if self.b.field_rels.len() != 0 {
                    for x in 0..self.b.field_rels.len() / 2 {
                        if self.b.field_rels[2 * x] == w0 && self.b.field_rels[2 * x + 1] == w1 {
                            dup = true;
                            break;
                        }
                    }
                }
                if !dup {
                    self.b.field_rels.push(w0);
                    self.b.field_rels.push(w1);
                }
            }
        }
    }

    // The range parameter local `l` of `b` (signature parameter `k`) holds for the whole call
    // (`Body.ranges`): its pattern type's (`usize is 0..N`, a const parameter folded in this instance)
    // and the proved `requires` the body states (`CoreBody.entry_ranges`), both.
    fn param_range(self: &mut Self, c: &cbe::CEmit, b: &irc::CoreBody, l: u32, k: u64) {
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, b.local(l).ty, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            let ck = c.mg.c128_kind(rm, rt);
            if ck != 0 {
                let sg = ck == 1;
                for e in 0..b.entry_ranges.len() / 3 {
                    if b.entry_ranges[3 * e] >> 1 == l as u64 && (b.entry_ranges[3 * e] & 1) == sg as u64 {
                        self.b.ranges.push(k << 1 | sg as u64);
                        self.b.ranges.push(b.entry_ranges[3 * e + 1]);
                        self.b.ranges.push(b.entry_ranges[3 * e + 2]);
                        return;
                    }
                }
                return;
            }
            let ub = self.enum_bound(c, rm, rt);
            if ub != VNONE {
                self.b.ranges.push(k << 1);
                self.b.ranges.push(0);
                self.b.ranges.push(ub);
            }
            return;
        }
        let bt = y.builtin();
        let w = bt_int_width(bt, self.pkg.ptr_bytes == 4);
        if w == 0 || w > 64 {
            return;
        }
        let sg = !bt_is_unsigned(bt);
        let (mut lo, mut hi) = (i128::zero(), i128::zero());
        if sg {
            lo = i128::from_i64((~0u64 << (w - 1) as u64) as i64);
            hi = i128::from_i64(((1u64 << (w - 1) as u64) - 1) as i64);
        } else {
            hi.set_limb(0, ~0u64 >> (64 - w) as u64);
        }
        let mut known = false;
        let (mut plo, mut phi, mut hl, mut hh) = (i128::zero(), i128::zero(), false, false);
        if y.has_pat() && c.mg.pat_bounds(rm, y.pat(), &mut plo, &mut phi, &mut hl, &mut hh) {
            if hl && lo < plo {
                lo = plo;
            }
            if hh && phi < hi {
                hi = phi;
            }
            known = hl || hh;
        }
        for e in 0..b.entry_ranges.len() / 3 {
            if b.entry_ranges[3 * e] >> 1 != l as u64 {
                continue;
            }
            let mut rl = i128::zero();
            let mut rh = i128::zero();
            if sg {
                rl = i128::from_i64(b.entry_ranges[3 * e + 1] as i64);
                rh = i128::from_i64(b.entry_ranges[3 * e + 2] as i64);
            } else {
                rl.set_limb(0, b.entry_ranges[3 * e + 1]);
                rh.set_limb(0, b.entry_ranges[3 * e + 2]);
            }
            if lo < rl {
                lo = rl;
            }
            if rh < hi {
                hi = rh;
            }
            known = true;
        }
        // An empty range: the function is never called; nothing to note.
        if !known || hi < lo {
            return;
        }
        self.b.ranges.push(k << 1 | sg as u64);
        self.b.ranges.push(lo.limb(0));
        self.b.ranges.push(hi.limb(0));
    }

    // Resolve a parameter field place (`PJ_DEREF? + PJ_FIELD+`) to `(param_k, byte_off, mty)` without
    // setting `self.err` on failure; returns `(NONE, 0, T_NONE)` when unresolved or non-scalar-int.
    fn param_field_at(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        pl: &Vector<u32>,
        etys: &Vector<u8>,
        pid: irc::PlaceId,
    ) (u32, u32, u8) {
        if pid == irc::IR_NONE || pid as usize >= b.places_len() {
            return (NONE, 0, T_NONE);
        }
        let p = b.place(pid);
        let mut pk = NONE;
        for k in 0..pl.len() {
            if pl[k] == p.base {
                pk = k as u32;
                break;
            }
        }
        if pk == NONE || pk as u64 >= FREL_K_MASK || etys[pk as usize] != T_PTR || p.proj_len == 0 {
            return (NONE, 0, T_NONE);
        }
        let err0 = self.err;
        let mut rm = b.module;
        let mut rt = b.local(p.base).ty;
        let mut idx: u32 = 0;
        let _ = Lower::resolved(c, rm, rt, &mut rm, &mut rt);
        if b.proj(p.proj_start).kind == irc::PJ_DEREF {
            let y = *Lower::ast(c, rm).type_at(rt);
            if y.kind != TypeKind::TYPE_REFERENCE {
                self.err = err0;
                return (NONE, 0, T_NONE);
            }
            rt = y.as_data.elem;
            idx = 1;
        }
        if idx >= p.proj_len {
            self.err = err0;
            return (NONE, 0, T_NONE);
        }
        let mut off: u32 = 0;
        for j in idx..p.proj_len {
            let pj = b.proj(p.proj_start + j);
            if pj.kind != irc::PJ_FIELD {
                self.err = err0;
                return (NONE, 0, T_NONE);
            }
            let _ = Lower::resolved(c, rm, rt, &mut rm, &mut rt);
            let mut fa = FieldAt { m: rm, t: TYPE_NONE, off: 0, mty: T_NONE, variant: NODE_NONE, node: NODE_NONE };
            let (gm, gt) = self.grounded(c, rm, rt);
            let mut hit = false;
            if let Some(v) = self.cc.fcache.get(&Lower::tkey(c, gm, gt)) {
                let at = (*v >> 32) as usize;
                hit = member_in(self.cc.fpool[at..at + (*v & 0xFFFFFFFF) as usize], pj, NODE_NONE, &mut fa);
            } else {
                let mut fl = self.take_fields();
                if self.fields_of(c, rm, rt, &mut fl) {
                    hit = member_in(&fl, pj, NODE_NONE, &mut fa);
                }
                self.give_fields(fl);
            }
            if !hit || fa.t == TYPE_NONE {
                self.err = err0;
                return (NONE, 0, T_NONE);
            }
            off += fa.off;
            rm = fa.m;
            rt = fa.t;
        }
        let mut ti = TyI { cls: 0 };
        let ok = self.ty(c, rm, rt, &mut ti);
        self.err = err0;
        if !ok || ti.cls != VC_SCALAR || !is_int(ti.mty) || ti.mty == T_I128 {
            return (NONE, 0, T_NONE);
        }
        return (pk, off, ti.mty);
    }

    // The signature, the entry block and the storage of every local in memory.
    fn entry(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        ncaps: u32,
        nparams: u32,
        cap_base: u32,
        variadic: bool,
    ) bool {
        let mut ptys = replace(&mut self.ls.en_ptys, Vector::<u32>::new());
        let mut etys = replace(&mut self.ls.en_etys, Vector::<u8>::new());
        let mut pl = replace(&mut self.ls.en_pl, Vector::<u32>::new());
        ptys.truncate(0);
        etys.truncate(0);
        pl.truncate(0);
        self.b.refs.truncate(0);
        self.b.owned.truncate(0);
        self.b.bools = 0;
        self.b.sec_params = 0;
        self.b.ranges.truncate(0);
        self.b.rels.truncate(0);
        self.b.field_ranges.truncate(0);
        self.b.field_rels.truncate(0);
        let mut any_ref = false;
        if ncaps != 0 {
            ptys.push(T_PTR);
            etys.push(T_PTR);
            pl.push(NONE);
            self.b.refs.push(0);
        }
        for i in 0..nparams {
            let l = b.returns + i;
            let info = self.li[l as usize];
            if info.ti.cls == VC_ZST {
                continue;
            }
            let mut r: u32 = 0;
            if info.ti.cls == VC_SCALAR && info.ti.mty == T_I8 && ptys.len() < 64 && Lower::builtin(
                c,
                b.module,
                b.local(l).ty,
            ) == BuiltinType::BT_BOOL {
                self.b.bools |= 1u64 << ptys.len() as u64;
            }
            if info.ti.cls == VC_SCALAR && is_int(info.ti.mty) {
                self.param_range(c, b, l, ptys.len() as u64);
            }
            if self.b.ct && ptys.len() < 64 && self.is_secret_param(c, b.module, b.local(l).ty) {
                self.b.sec_params |= 1u64 << ptys.len() as u64;
            }
            let pk_idx = ptys.len() as u64;
            ptys.push(self.param_code(c, b.module, b.local(l).ty, info.ti));
            if info.ti.cls == VC_SCALAR {
                etys.push(info.ti.mty);
                r = self.ref_of(c, b, l);
                if r == 0 && info.ti.mty == T_PTR && i < 64 && (b.noalias_params >> i as u64 & 1) != 0 {
                    r = REF_NOALIAS | 1;
                }
                if (r & (REF_NOALIAS | REF_READONLY)) != 0 {
                    self.owned_of(c, b, l, self.b.refs.len() as u64, (r & REF_READONLY) != 0);
                }
                if info.ti.mty == T_PTR && i < 63 && (b.entry_nonnull >> (1 + i) as u64 & 1) != 0 {
                    r |= REF_NONNULL;
                }
            } else {
                etys.push(T_PTR);
                r = self.view_ref(c, b, l);
                if r == 0 && (ptys[ptys.len() - 1] & AGG) != 0 && !Lower::is_array(c, b.module, b.local(l).ty) && info.ti.size > 0 && info.ti.size <= REF_BYTES {
                    // A by-value aggregate parameter has its own caller-allocated storage for the call.
                    r = REF_NOALIAS | info.ti.size;
                    self.owned_of_type(c, b.module, b.local(l).ty, self.b.refs.len() as u64, false);
                }
            }
            // For multi-limb `UInt<N>` / `Int<N>` (`N >= 128`, passed by pointer or by-value aggregate),
            // emit limb-0 range and constant upper-limb `field_ranges` from proved `entry_ranges`.
            if b.entry_ranges.len() != 0 && (info.ti.cls == VC_MEM || info.ti.cls == VC_SCALAR && info.ti.mty == T_PTR) {
                let mut wm = b.module;
                let mut wt = b.local(l).ty;
                let wy = Lower::resolved(c, wm, wt, &mut wm, &mut wt);
                if wy.kind == TypeKind::TYPE_REFERENCE {
                    let _ = Lower::resolved(c, wm, wy.as_data.elem, &mut wm, &mut wt);
                }
                let (wk, wbits) = c.mg.wide_int_info(wm, wt);
                if wk != 0 && wbits >= 128 && wbits <= 1024 {
                    let sg = wk == 1;
                    let nlimbs = (wbits + 63) / 64;
                    for e in 0..b.entry_ranges.len() / 3 {
                        if b.entry_ranges[3 * e] >> 1 == l as u64 && (b.entry_ranges[3 * e] & 1) == sg as u64 {
                            let lo = b.entry_ranges[3 * e + 1];
                            let hi = b.entry_ranges[3 * e + 2];
                            let h0 = pk_idx << 40 | T_I64 as u64 << 1 | sg as u64;
                            self.b.field_ranges.push(h0);
                            self.b.field_ranges.push(lo);
                            self.b.field_ranges.push(hi);
                            let upper_const = if !sg || lo as i64 >= 0 {
                                Some(0u64)
                            } else if hi as i64 < 0 {
                                Some(~0u64)
                            } else {
                                Option::<u64>::None
                            };
                            if let Some(uc) = upper_const {
                                for j in 1..nlimbs {
                                    let hj = pk_idx << 40 | (j * 8) as u64 << 8 | T_I64 as u64 << 1;
                                    self.b.field_ranges.push(hj);
                                    self.b.field_ranges.push(uc);
                                    self.b.field_ranges.push(uc);
                                }
                            }
                            break;
                        }
                    }
                }
            }
            self.b.refs.push(r);
            any_ref = any_ref || r != 0;
            pl.push(l);
        }
        if !any_ref {
            self.b.refs.truncate(0);
        }
        // Lower proved `ensures` return-value range (`RET_RANGE_LOCAL`) into `Body.ranges` (`RET_RANGE_PARAM`).
        if b.returns == 1 && b.entry_ranges.len() != 0 {
            let rinfo = self.li[0];
            if rinfo.ti.cls == VC_SCALAR && is_int(rinfo.ti.mty) {
                for e in 0..b.entry_ranges.len() / 3 {
                    if b.entry_ranges[3 * e] >> 1 == irc::RET_RANGE_LOCAL as u64 {
                        self.b.ranges.push(RET_RANGE_PARAM << 1 | b.entry_ranges[3 * e] & 1);
                        self.b.ranges.push(b.entry_ranges[3 * e + 1]);
                        self.b.ranges.push(b.entry_ranges[3 * e + 2]);
                        break;
                    }
                }
            }
        }
        // Lower proved `requires` / `ensures` pairwise relations (`entry_rels`) into `Body.rels`.
        let ret_mty = if b.returns == 1 && self.li[0].ti.cls == VC_SCALAR && is_int(self.li[0].ti.mty) && self.li[0].ti.mty != T_I128 {
            self.li[0].ti.mty
        } else {
            T_NONE
        };
        for e in 0..b.entry_rels.len() {
            let rec = b.entry_rels[e];
            let p1 = (rec >> 36 & 0xFFFFFF) as u32;
            let p2 = (rec >> 12 & 0xFFFFFF) as u32;
            let mut k1 = NONE;
            let mut k2 = NONE;
            let mut t1 = T_NONE;
            let mut t2 = T_NONE;
            if p1 == irc::REL_RET_LOCAL {
                k1 = REL_RET_PARAM as u32;
                t1 = ret_mty;
            } else {
                for k in 0..pl.len() {
                    if pl[k] == p1 {
                        k1 = k as u32;
                        t1 = etys[k];
                        break;
                    }
                }
            }
            if p2 == irc::REL_RET_LOCAL {
                k2 = REL_RET_PARAM as u32;
                t2 = ret_mty;
            } else {
                for k in 0..pl.len() {
                    if pl[k] == p2 {
                        k2 = k as u32;
                        t2 = etys[k];
                        break;
                    }
                }
            }
            if k1 != NONE && k2 != NONE && k1 != k2 && is_int(t1) && t1 == t2 && t1 != T_I128 {
                let nrec = k1 as u64 << 36 | k2 as u64 << 12 | rec & 0xFFF;
                let mut dup = false;
                for x in 0..self.b.rels.len() {
                    if self.b.rels[x] == nrec {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    self.b.rels.push(nrec);
                }
            }
        }
        // Lower proved entry field ranges (`entry_field_ranges`) into `Body.field_ranges`.
        for e in 0..b.entry_field_ranges.len() / 3 {
            let head = b.entry_field_ranges[3 * e];
            let pid = (head >> 1) as irc::PlaceId;
            let sg = head & 1;
            let (pk, off, mty) = self.param_field_at(c, b, &pl, &etys, pid);
            if pk != NONE && mty != T_NONE {
                let nhead = pk as u64 << 40 | off as u64 << 8 | mty as u64 << 1 | sg;
                let lo = b.entry_field_ranges[3 * e + 1];
                let hi = b.entry_field_ranges[3 * e + 2];
                let mut dup = false;
                for x in 0..self.b.field_ranges.len() / 3 {
                    if self.b.field_ranges[3 * x] == nhead && self.b.field_ranges[3 * x + 1] == lo && self.b.field_ranges[3 * x + 2] == hi {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    self.b.field_ranges.push(nhead);
                    self.b.field_ranges.push(lo);
                    self.b.field_ranges.push(hi);
                }
            }
        }
        // Always seed `[0, isize::MAX / sizeof(T)]` on slice/Vector parameters (even outside prover entries).
        // By-value slices/str with `REF_INNER | REF_BYTES` already encode their element size in `Body.refs`
        // (read directly by `Opt`, `Narrow`, and `LoopOpt` with zero `field_ranges` allocation).
        for k in 0..pl.len() {
            let l = pl[k];
            if l == NONE {
                continue;
            }
            if k < self.b.refs.len() && (self.b.refs[k] & REF_INNER) != 0 && (self.b.refs[k] & REF_BYTES) != 0 {
                continue;
            }
            let info = self.li[l as usize];
            if info.ti.cls == VC_MEM || info.ti.cls == VC_SCALAR && info.ti.mty == T_PTR {
                self.seed_len_range(c, k as u64, b.module, b.local(l).ty);
            }
        }
        // Lower proved entry/return field relations (`entry_field_rels`) into `Body.field_rels`.
        for e in 0..b.entry_field_rels.len() {
            let rec = b.entry_field_rels[e];
            let lf = (rec & irc::FREL_L_FIELD) != 0;
            let rf = (rec & irc::FREL_R_FIELD) != 0;
            let id1 = (rec >> irc::FREL_L_SHIFT & irc::FREL_ID_MASK) as u32;
            let id2 = (rec >> irc::FREL_R_SHIFT & irc::FREL_ID_MASK) as u32;
            let (mut k1, mut off1, mut t1) = (NONE, 0u32, T_NONE);
            if lf {
                let (fk, fo, ft) = self.param_field_at(c, b, &pl, &etys, id1);
                k1 = fk;
                off1 = fo;
                t1 = ft;
            } else if id1 == irc::REL_RET_LOCAL {
                k1 = FREL_RET;
                t1 = ret_mty;
            } else {
                for k in 0..pl.len() {
                    if pl[k] == id1 {
                        k1 = k as u32;
                        t1 = etys[k];
                        break;
                    }
                }
            }
            let (mut k2, mut off2, mut t2) = (NONE, 0u32, T_NONE);
            if rf {
                let (fk, fo, ft) = self.param_field_at(c, b, &pl, &etys, id2);
                k2 = fk;
                off2 = fo;
                t2 = ft;
            } else if id2 == irc::REL_RET_LOCAL {
                k2 = FREL_RET;
                t2 = ret_mty;
            } else {
                for k in 0..pl.len() {
                    if pl[k] == id2 {
                        k2 = k as u32;
                        t2 = etys[k];
                        break;
                    }
                }
            }
            if k1 != NONE && k2 != NONE && (lf || rf) && is_int(t1) && t1 == t2 && t1 != T_I128 && off1 as u64 <= FREL_OFF_MASK && off2 as u64 <= FREL_OFF_MASK && (k1 == FREL_RET || k1 as u64 < FREL_K_MASK) && (k2 == FREL_RET || k2 as u64 < FREL_K_MASK) {
                let w0 = ast::pick(lf, FREL_IS_FIELD, 0u64) | k1 as u64 << FREL_K_SHIFT | off1 as u64 << FREL_OFF_SHIFT | t1 as u64 << 9 | rec & 0x1FF;
                let w1 = ast::pick(rf, FREL_IS_FIELD, 0u64) | k2 as u64 << FREL_K_SHIFT | off2 as u64 << FREL_OFF_SHIFT;
                let mut dup = false;
                for x in 0..self.b.field_rels.len() / 2 {
                    if self.b.field_rels[2 * x] == w0 && self.b.field_rels[2 * x + 1] == w1 {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    self.b.field_rels.push(w0);
                    self.b.field_rels.push(w1);
                }
            }
        }
        let mut tys = replace(&mut self.ls.en_tys, Vector::<TypeId>::new());
        tys.truncate(0);
        for r in 0..b.returns {
            tys.push(b.local(r).ty);
        }
        let mut ret = self.rets_code(c, b.module, &tys);
        self.ls.en_tys = tys;
        if ret == NONE {
            self.ls.en_ptys = ptys;
            self.ls.en_etys = etys;
            self.ls.en_pl = pl;
            return false;
        }
        if (b.entry_nonnull & 1) != 0 && (ret & AGG) == 0 && (ret & 0xFF) == T_PTR as u32 {
            ret |= SIG_NONNULL;
        }
        if (ret & AGG) != 0 {
            etys.push(T_PTR);
        }
        self.b.sig = self.b.signature(ptys[0..ptys.len()], ptys.len() as u32, variadic, ret);
        let b0 = self.b.add_block(etys[0..etys.len()]);
        for k in 0..self.order.len() {
            self.lblk[self.order[k] as usize] = self.block();
        }
        self.b.begin(b0);
        // A native function with run-time copies: the copy of the highest level the CPU has takes the call.
        let copies = replace(&mut c.disp, Vector::<String>::new());
        let mut takes = Vector::<u32>::new();
        if copies.len() != 0 && Lower::p(c).native {
            let la = self.symaddr(SIMD_LV, SK_DATA);
            let lvl = self.inst(O_ALOAD, T_I8, MO_RELAXED, la, VNONE, 0);
            for i in 0..copies.len() {
                let t = self.block();
                let raw = c.disp_k[i];
                let cmp = ast::pick((raw & 0x100) != 0, C_EQ, C_UGE);
                let at = self.icmp(cmp, lvl, self.iconst(T_I8, raw & 0xFF));
                self.split(at, t, true);
                takes.push(t);
            }
        }
        self.cur = self.virt;
        // The safepoint counter may add one variable.
        if self.cv.len() <= self.var_ty.len() {
            self.cv.resize_default(self.var_ty.len() + 1);
            self.wpos.resize_default(self.var_ty.len() + 1);
        }
        for v in 0..self.var_ty.len() + 1 {
            self.wpos.index_mut(v).truncate(0);
        }
        self.new_view();
        // One zero per variable type, for a read before any write.
        for v in 0..self.var_ty.len() + 2 {
            let t = if v < self.var_ty.len() {
                self.var_ty[v]
            } else if v == self.var_ty.len() {
                T_I32
            } else {
                self.ptr_int()
            };
            if self.zeros.contains_key(&(t as u32)) {
                continue;
            }
            let z = if is_vec(t) {
                let w = self.b.words.len() as u32;
                let nw = (type_bytes(t, self.pkg.ptr_bytes) + 7) / 8;
                self.b.words.resize_default(self.b.words.len() + nw as usize);
                self.inst(O_WCONST, t, 0, w, nw, VNONE)
            } else if is_float(t) {
                self.fconst(t, 0)
            } else {
                self.iconst(t, 0)
            };
            self.zeros.insert(t, z);
        }
        for k in 0..pl.len() {
            let v = self.b.param(b0, k as u32);
            let l = pl[k];
            if l == NONE {
                self.env = v;
                continue;
            }
            let info = self.li[l as usize];
            if info.kind == LK_VAR {
                self.write_var(info.var, v);
            } else if info.ti.cls == VC_SCALAR {
                let a = self.new_slot(info.ti);
                self.li.index_mut(l as usize).addr = a;
                self.store(v, a, 0, false);
            } else if b.local(l).is_mutable && Lower::is_array(c, b.module, b.local(l).ty) {
                // The caller's array (a C array parameter): a mutable one takes a copy, as C does.
                let a = self.new_slot(info.ti);
                self.memcpy(a, v, info.ti.size);
                self.li.index_mut(l as usize).addr = a;
            } else {
                self.li.index_mut(l as usize).addr = v;
            }
        }
        if (ret & AGG) != 0 {
            self.ret_ptr = self.b.param(b0, pl.len() as u32);
            self.b.seed_ret_flags &= ~(RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0);
        } else if !float_like((ret & 0xFF) as u8) {
            self.b.seed_ret_flags &= ~(RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0);
        }
        // Channel 2/3 (Item 8): emit proved IEEE-754 float assumptions on entry float parameters.
        for fp in 0..b.float_params.len() {
            let entry = b.float_params[fp];
            let loc = entry & 0x00FFFFFF;
            let ff = (entry >> 24) as u16 & 0xF;
            if ff == 0 {
                continue;
            }
            for k in 0..pl.len() {
                if pl[k] == loc {
                    let pv = self.b.param(b0, k as u32);
                    if float_like(self.vty(pv)) {
                        let _ = self.inst(O_ASSUME, T_NONE, AK_FLOAT | ff, pv, VNONE, VNONE);
                    }
                    break;
                }
            }
        }
        // Channel 2 (Item 3): emit proved struct invariant field assumptions at entry.
        if b.field_facts.len() != 0 {
            self.emit_field_facts(c, b, b0, &pl);
        }
        let mut share = replace(&mut self.ls.sh_out, Vector::<u32>::new());
        let mut ss = replace(&mut self.ls.sh_scratch, ShareScratch::new());
        self.share_plan(b, &mut share, &mut ss);
        self.ls.sh_scratch = ss;
        for l in 0..self.li.len() {
            let info = self.li[l];
            if info.kind != LK_MEM || info.addr != VNONE {
                continue;
            }
            let a = if l as u32 < b.returns && b.returns == 1 && self.ret_ptr != VNONE {
                self.ret_ptr
            } else if l as u32 < b.returns && self.ret_ptr != VNONE {
                self.ptradd(self.ret_ptr, VNONE, 0, self.ret_off[l])
            } else if share[l] != NONE && share[l] != l as u32 {
                self.li[share[l] as usize].addr
            } else {
                let sl_a = self.new_slot(info.ti);
                if share[l] == NONE {
                    let om = self.owned_slot_mask(c, b.module, b.local(l as u32).ty);
                    if om != 0 {
                        let sid = self.b.insts[sl_a as usize].a as usize;
                        self.b.slots.index_mut(sid).owned_mask = om;
                    }
                }
                sl_a
            };
            self.li.index_mut(l).addr = a;
        }
        self.ls.sh_out = share;
        if c.ticks_on(b) {
            self.spc = self.var_ty.len() as u32;
            self.var_ty.push(T_I32);
            let n = self.iconst(T_I32, 0);
            self.write_var(self.spc, n);
        }
        let e = self.edge(self.lblk[b.entry as usize], self.virt, b.entry);
        let _ = self.inst(O_JMP, T_NONE, 0, e, VNONE, VNONE);
        // Each copy's call: the function's parameters, its result.
        let mut ps = Vector::<Value>::new();
        for k in 0..ast::pick(takes.len() != 0, etys.len(), 0) {
            ps.push(self.b.param(b0, k as u32));
        }
        for i in 0..takes.len() {
            self.b.begin(takes[i]);
            let k = self.sym(&copies[i], SK_FUNC);
            let at = self.b.pool_list(ps[0..ps.len()]);
            let rty = ast::pick((ret & AGG) != 0, T_NONE, ret as u8);
            let r = self.inst(O_CALL, rty, ps.len() as u16, k, self.b.sig, at);
            if self.noret {
                let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            } else {
                let _ = self.inst(O_RET, T_NONE, 0, ast::pick(rty != T_NONE, r, VNONE), VNONE, VNONE);
            }
        }
        let _ = cap_base;
        self.ls.en_ptys = ptys;
        self.ls.en_etys = etys;
        self.ls.en_pl = pl;
        return true;
    }

    // Per local of `b`, the local whose slot it takes (itself, NONE: its own): locals whose storage the core
    // body's markers bound (`ST_STORAGE_LIVE` to `ST_STORAGE_DEAD`, a scope's user locals) share one slot
    // of their size and alignment when no point holds two of them live.
    // The markers' liveness follows every edge, so a local stays live on every path its storage does
    // (a cleanup path too). A local a drop reads (`dropped`) is none of them: its drop runs past its
    // marker. At most SHARE_MAX of them, in local order.
    fn share_plan(self: &mut Self, b: &irc::CoreBody, out: &mut Vector<u32>, ss: &mut ShareScratch) {
        let nl = self.li.len();
        fill(out, nl, NONE);
        fill(&mut self.dropped, nl, false);
        for bi in 0..b.blocks_len() {
            let bb = b.block_ref(bi as u32);
            if bb.term.kind == irc::TM_DROP && b.place(bb.term.a).base as usize < nl {
                self.dropped[b.place(bb.term.a).base as usize] = true;
            }
        }
        // Per local its candidate index (NONE: none): a slot local both markers name.
        fill(&mut ss.ci, nl, NONE);
        fill(&mut ss.seen, nl, 0);
        for si in 0..b.stmts_len() {
            let s = b.stmt_ref(si as u32);
            if (s.kind == irc::ST_STORAGE_LIVE || s.kind == irc::ST_STORAGE_DEAD) && s.a as usize < nl {
                ss.seen[s.a as usize] |= ast::pick(s.kind == irc::ST_STORAGE_LIVE, 1u8, 2u8);
            }
        }
        ss.cands.truncate(0);
        for l in 0..nl {
            let info = self.li[l];
            if ss.seen[l] == 3 && !self.dropped[l] && info.kind == LK_MEM && info.addr == VNONE && l as u32 >= b.returns && ss.cands.len() < SHARE_MAX {
                ss.ci[l] = ss.cands.len() as u32;
                ss.cands.push(l as u32);
            }
        }
        if ss.cands.len() < 2 {
            return;
        }
        // The candidates live at each block's entry: a forward union over the edges (`cfg`'s successors),
        // each block's markers as one step, `live & keep | born` (`share_walk`'s set at its end).
        let nb = b.blocks_len();
        fill(&mut ss.live_in, nb, 0);
        fill(&mut ss.keep, nb, ~0u64);
        fill(&mut ss.born, nb, 0);
        for k in 0..nb {
            let bb = b.block_ref(k as u32);
            for q in 0..bb.stmt_len {
                let s = b.stmt_ref(bb.stmt_start + q);
                if s.a as usize >= nl || ss.ci[s.a as usize] == NONE {
                    continue;
                }
                let bit = 1u64 << ss.ci[s.a as usize] as u64;
                if s.kind == irc::ST_STORAGE_LIVE {
                    ss.born[k] |= bit;
                } else if s.kind == irc::ST_STORAGE_DEAD {
                    ss.keep[k] &= ~bit;
                    ss.born[k] &= ~bit;
                }
            }
        }
        fill(&mut ss.conf, ss.cands.len(), 0);
        // Each round adds a bit or ends: at most one per candidate and block.
        for _ in 0..SHARE_MAX * nb + 1 {
            let mut changed = false;
            for k in 0..nb {
                let cur = ss.live_in[k] & ss.keep[k] | ss.born[k];
                for e in self.sat[k]..self.sat[k + 1] {
                    let t = self.sl[e as usize] as usize;
                    if (ss.live_in[t] | cur) != ss.live_in[t] {
                        ss.live_in[t] |= cur;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // Two candidates meet where both are live: at a block's entry or as one's storage starts.
        for k in 0..nb {
            Lower::share_walk(b, k, ss.live_in[k], &ss.ci, &mut ss.conf);
        }
        // Greedy groups: a candidate joins the first group of its size and alignment none of whose members
        // it meets.
        ss.heads.truncate(0);
        ss.members.truncate(0);
        for j in 0..ss.cands.len() {
            let l = ss.cands[j];
            let ti = self.li[l as usize].ti;
            let mut g = NONE;
            for h in 0..ss.heads.len() {
                let hi = self.li[ss.heads[h] as usize].ti;
                if hi.size == ti.size && hi.align == ti.align && (ss.conf[j] & ss.members[h]) == 0 {
                    g = h as u32;
                    break;
                }
            }
            if g == NONE {
                ss.heads.push(l);
                ss.members.push(1u64 << j as u64);
                out[l as usize] = l;
            } else {
                ss.members[g as usize] |= 1u64 << j as u64;
                out[l as usize] = ss.heads[g as usize];
            }
        }
    }

    // Each set of the candidates (`share_plan`'s `ci`) live in core block `k` of `b`, from `live` at its
    // entry, recorded in `conf`.
    const fn share_walk(b: &irc::CoreBody, k: usize, live: u64, ci: &Vector<u32>, conf: &mut Vector<u64>) {
        let bb = b.block_ref(k as u32);
        let mut cur = live;
        Lower::share_meet(cur, conf);
        for q in 0..bb.stmt_len {
            let s = b.stmt_ref(bb.stmt_start + q);
            if s.a as usize >= ci.len() || ci[s.a as usize] == NONE {
                continue;
            }
            let bit = 1u64 << ci[s.a as usize] as u64;
            if s.kind == irc::ST_STORAGE_LIVE {
                cur |= bit;
                Lower::share_meet(cur, conf);
            } else if s.kind == irc::ST_STORAGE_DEAD {
                cur &= ~bit;
            }
        }
    }

    // Each candidate of live set `cur` meets the others.
    const fn share_meet(cur: u64, conf: &mut Vector<u64>) {
        for j in 0..conf.len() {
            if (cur >> j as u64 & 1) != 0 {
                conf[j] |= cur;
            }
        }
    }

    // The stores, fills and copies into slot `a` (a local's `slotaddr`) of the current block that nothing
    // reads before the local's storage ends here (`ST_STORAGE_DEAD`: no reference to it is live): from the
    // last back to an instruction that may read the slot (a load through it, or through an unknown address
    // when the local's address escaped), copy from it or stop the program on a path that could read it
    // while unwinding (a call, a panic, any other access of memory). Each becomes a constant nothing uses,
    // which `tidy` drops.
    const fn dead_stores(self: &mut Self, a: Value, escaped: bool) {
        if a == VNONE || (a & (VPARAM | VFLAG)) != 0 || self.b.insts[a as usize].op != O_SLOTADDR {
            return;
        }
        let s = self.b.insts[a as usize].a;
        let bk = self.b.blocks[self.b.current() as usize];
        let mut i = bk.start + bk.len;
        // Each step goes back one instruction of the block.
        while i > bk.start {
            i -= 1;
            let t = self.b.insts[i as usize];
            if t.op == O_STORE {
                if slot_of(&self.b, t.a) == s && (t.aux & MEM_VOLATILE) == 0 {
                    self.b.insts[i as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
                }
                continue;
            }
            if t.op == O_MEMSET && slot_of(&self.b, t.a) == s {
                self.b.insts[i as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
                continue;
            }
            if t.op == O_MEMCPY {
                if slot_of(&self.b, t.a) == s {
                    self.b.insts[i as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
                    continue;
                }
                let ss = slot_of(&self.b, t.b);
                if ss == s || escaped && ss == NONE {
                    return;
                }
                continue;
            }
            if t.op == O_LOAD {
                let ls = slot_of(&self.b, t.a);
                if ls == s || escaped && ls == NONE {
                    return;
                }
                continue;
            }
            if writes_memory(t) || is_terminator(t.op) || t.op == O_PANIC {
                return;
            }
        }
    }

    // A slot for type `ti`, addressed in the entry block.
    fn new_slot(self: &mut Self, ti: TyI) Value {
        let s = self.b.slot(ast::pick(ti.size == 0, 1u32, ti.size), log2(ti.align) as u8);
        return self.inst(O_SLOTADDR, T_PTR, 0, s, VNONE, VNONE);
    }

    // Lower `IN_SIMD_LOAD_INTERLEAVED` (`load == true`, writes `[Simd<T, N>; K]` into `dst`) or
    // `IN_SIMD_STORE_INTERLEAVED` (`load == false`, writes interleaved channels to pointer).
    // On AArch64 with Neon (`vec_bytes >= 16`): emits direct `ld{2,3,4}` / `st{2,3,4}` per 128-bit chunk.
    // Elsewhere: emits contiguous vector loads/stores with in-register `O_VSHUFFLE` / `O_VZIPLO` / `O_VZIPHI`.
    fn simd_interleaved(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value, load: bool) bool {
        let p = self.operand(c, b, b.oper_arg(rv.a as usize));
        if p == VNONE {
            return false;
        }
        let aty = if load {
            rv.target
        } else {
            Lower::op_ty(b, b.oper_arg((rv.a + 1) as usize))
        };
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        let ay = Lower::resolved(c, b.module, aty, &mut rm, &mut rt);
        if ay.kind != TypeKind::TYPE_ARRAY {
            return self.fail("simd-interleaved");
        }
        let k = c.mg.arr_len(rm, &ay) as u32;
        let mut vm: ModuleId = 0;
        let mut vty = TYPE_NONE;
        let vy = Lower::resolved(c, rm, ay.as_data.arr.elem, &mut vm, &mut vty);
        if vy.kind != TypeKind::TYPE_SIMD || k < 2 || k > 4 {
            return self.fail("simd-interleaved");
        }
        let n = c.mg.arr_len(vm, &vy) as u32;
        let mut vti = TyI { cls: 0, mty: 0, size: 0, align: 0 };
        if !self.ty(c, vm, vty, &mut vti) {
            return false;
        }
        let mut ati = TyI { cls: 0, mty: 0, size: 0, align: 0 };
        if !self.ty(c, b.module, aty, &mut ati) {
            return false;
        }
        let src_arr = if load {
            VNONE
        } else {
            self.operand_addr(c, b, b.oper_arg((rv.a + 1) as usize), ati)
        };
        if !load && src_arr == VNONE {
            return false;
        }
        let vb = vti.size;
        let eb = vb / n;
        let is_a64_neon = cf::has(c.fs, cf::F_NEON);
        if is_a64_neon && vb >= 16 && (vb & 15) == 0 {
            let chunks = vb / 16;
            let v16 = vec_type(T_I8, 16);
            let sym = if load {
                if k == 2 {
                    switch eb {
                        1 => "vld2q_u8",
                        2 => "vld2q_u16",
                        4 => "vld2q_u32",
                        _ => "vld2q_u64",
                    }
                } else if k == 3 {
                    switch eb {
                        1 => "vld3q_u8",
                        2 => "vld3q_u16",
                        4 => "vld3q_u32",
                        _ => "vld3q_u64",
                    }
                } else {
                    switch eb {
                        1 => "vld4q_u8",
                        2 => "vld4q_u16",
                        4 => "vld4q_u32",
                        _ => "vld4q_u64",
                    }
                }
            } else {
                if k == 2 {
                    switch eb {
                        1 => "vst2q_u8",
                        2 => "vst2q_u16",
                        4 => "vst2q_u32",
                        _ => "vst2q_u64",
                    }
                } else if k == 3 {
                    switch eb {
                        1 => "vst3q_u8",
                        2 => "vst3q_u16",
                        4 => "vst3q_u32",
                        _ => "vst3q_u64",
                    }
                } else {
                    switch eb {
                        1 => "vst4q_u8",
                        2 => "vst4q_u16",
                        4 => "vst4q_u32",
                        _ => "vst4q_u64",
                    }
                }
            };
            if load {
                let mut lvs = Vector::<(u32, u8)>::with_capacity(k as usize);
                for ch in 0..k {
                    lvs.push((ch * 16, v16));
                }
                let lt = self.layout(k * 16, 4, &lvs);
                let atys: []u32 = [T_PTR as u32];
                let sg = self.b.signature(atys, 1, false, AGG | lt);
                let fk = self.sym(sym, SK_FUNC);
                let tmp = if chunks > 1 {
                    self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: k * 16, align: 16 })
                } else {
                    dst
                };
                for ci in 0..chunks {
                    let sp = if ci == 0 {
                        p
                    } else {
                        self.inst(O_PTRADD, T_PTR, 0, p, VNONE, ci * k * 16)
                    };
                    let all: []Value = [sp, tmp];
                    let ap = self.b.pool_list(all);
                    let _ = self.inst(O_CALL, T_NONE, 2, fk, sg, ap);
                    if chunks > 1 {
                        for ch in 0..k {
                            let part = self.inst(O_LOAD, v16, 4, tmp, VNONE, ch * 16);
                            let _ = self.inst(O_STORE, T_NONE, 4, dst, part, ch * vb + ci * 16);
                        }
                    }
                }
                return true;
            } else {
                let mut atys = Vector::<u32>::with_capacity((k + 1) as usize);
                atys.push(T_PTR);
                for _ch in 0..k {
                    atys.push(v16);
                }
                let sg = self.b.signature(atys[0..atys.len()], k + 1, false, T_NONE);
                let fk = self.sym(sym, SK_FUNC);
                for ci in 0..chunks {
                    let dp = if ci == 0 {
                        p
                    } else {
                        self.inst(O_PTRADD, T_PTR, 0, p, VNONE, ci * k * 16)
                    };
                    let mut all = Vector::<Value>::with_capacity((k + 1) as usize);
                    all.push(dp);
                    for ch in 0..k {
                        all.push(self.inst(O_LOAD, v16, 0, src_arr, VNONE, ch * vb + ci * 16));
                    }
                    let ap = self.b.pool_list(all[0..all.len()]);
                    let _ = self.inst(O_CALL, T_NONE, (k + 1) as u16, fk, sg, ap);
                }
                return true;
            }
        }
        // Portable vectorized lowering: contiguous loads/stores + in-register shuffles.
        let vt = vti.mty;
        if vti.cls != VC_SCALAR || !is_vec(vt) {
            return self.fail("simd-interleaved-vty");
        }
        let shuf_op = irc::simd_op_code(irc::SIMD_SHUFFLE) as u16;
        if load {
            let mut raw: [Value; 4] = [VNONE; 4];
            for ch in 0..k {
                raw[ch as usize] = self.inst(O_LOAD, vt, 0, p, VNONE, ch * vb);
            }
            let mut out: [Value; 4] = [VNONE; 4];
            if k == 2 {
                out[0] = self.vshuf_stride2(shuf_op, vt, raw[0], raw[1], n, 0);
                out[1] = self.vshuf_stride2(shuf_op, vt, raw[0], raw[1], n, 1);
            } else if k == 4 {
                let e01 = self.vshuf_stride2(shuf_op, vt, raw[0], raw[1], n, 0);
                let o01 = self.vshuf_stride2(shuf_op, vt, raw[0], raw[1], n, 1);
                let e23 = self.vshuf_stride2(shuf_op, vt, raw[2], raw[3], n, 0);
                let o23 = self.vshuf_stride2(shuf_op, vt, raw[2], raw[3], n, 1);
                out[0] = self.vshuf_stride2(shuf_op, vt, e01, e23, n, 0);
                out[2] = self.vshuf_stride2(shuf_op, vt, e01, e23, n, 1);
                out[1] = self.vshuf_stride2(shuf_op, vt, o01, o23, n, 0);
                out[3] = self.vshuf_stride2(shuf_op, vt, o01, o23, n, 1);
            } else {
                for ch in 0..3u32 {
                    let l1 = self.b.pool.len() as u32;
                    self.b.pool.push(n);
                    for i in 0..n {
                        let pos = 3 * i + ch;
                        self.b.pool.push(ast::pick(pos < 2 * n, pos, 0u32));
                    }
                    let a1: []Value = [raw[0], raw[1]];
                    let ab = self.vop(shuf_op, vt, a1, l1);
                    let l2 = self.b.pool.len() as u32;
                    self.b.pool.push(n);
                    for i in 0..n {
                        let pos = 3 * i + ch;
                        self.b.pool.push(
                            if pos < 2 * n {
                                i
                            } else {
                                n + (pos - 2 * n)
                            },
                        );
                    }
                    let a2: []Value = [ab, raw[2]];
                    out[ch as usize] = self.vop(shuf_op, vt, a2, l2);
                }
            }
            for ch in 0..k {
                let _ = self.inst(O_STORE, T_NONE, 0, dst, out[ch as usize], ch * vb);
            }
            return true;
        } else {
            let mut inp: [Value; 4] = [VNONE; 4];
            for ch in 0..k {
                inp[ch as usize] = self.inst(O_LOAD, vt, 0, src_arr, VNONE, ch * vb);
            }
            let mut out: [Value; 4] = [VNONE; 4];
            if k == 2 {
                out[0] = self.inst(O_VZIPLO, vt, 0, inp[0], inp[1], VNONE);
                out[1] = self.inst(O_VZIPHI, vt, 0, inp[0], inp[1], VNONE);
            } else if k == 4 {
                let a0 = self.inst(O_VZIPLO, vt, 0, inp[0], inp[2], VNONE);
                let a1 = self.inst(O_VZIPHI, vt, 0, inp[0], inp[2], VNONE);
                let b0 = self.inst(O_VZIPLO, vt, 0, inp[1], inp[3], VNONE);
                let b1 = self.inst(O_VZIPHI, vt, 0, inp[1], inp[3], VNONE);
                out[0] = self.inst(O_VZIPLO, vt, 0, a0, b0, VNONE);
                out[1] = self.inst(O_VZIPHI, vt, 0, a0, b0, VNONE);
                out[2] = self.inst(O_VZIPLO, vt, 0, a1, b1, VNONE);
                out[3] = self.inst(O_VZIPHI, vt, 0, a1, b1, VNONE);
            } else {
                for ch in 0..3u32 {
                    let l1 = self.b.pool.len() as u32;
                    self.b.pool.push(n);
                    for j in 0..n {
                        let pos = ch * n + j;
                        let cidx = pos % 3;
                        let lane = pos / 3;
                        self.b.pool.push(ast::pick(cidx < 2, cidx * n + lane, 0u32));
                    }
                    let a1: []Value = [inp[0], inp[1]];
                    let ab = self.vop(shuf_op, vt, a1, l1);
                    let l2 = self.b.pool.len() as u32;
                    self.b.pool.push(n);
                    for j in 0..n {
                        let pos = ch * n + j;
                        let cidx = pos % 3;
                        let lane = pos / 3;
                        self.b.pool.push(ast::pick(cidx < 2, j, n + lane));
                    }
                    let a2: []Value = [ab, inp[2]];
                    out[ch as usize] = self.vop(shuf_op, vt, a2, l2);
                }
            }
            for ch in 0..k {
                let _ = self.inst(O_STORE, T_NONE, 0, p, out[ch as usize], ch * vb);
            }
            return true;
        }
    }

    fn vshuf_stride2(self: &mut Self, shuf_op: u16, vt: u8, a: Value, b: Value, n: u32, off: u32) Value {
        let lanes = self.b.pool.len() as u32;
        self.b.pool.push(n);
        for i in 0..n {
            self.b.pool.push(2 * i + off);
        }
        let args: []Value = [a, b];
        return self.vop(shuf_op, vt, args, lanes);
    }

    // The result memory of results `tys`: its layout in the pool, the offsets in `ret_off`; NONE when
    // every result is zero-sized.
    fn pack(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, tys: &Vector<TypeId>) u32 {
        self.ret_off.truncate(0);
        let mut off: u32 = 0;
        let mut al: u32 = 1;
        let mut any = false;
        let mut known = true;
        let mut leaves = Vector::<(u32, u8)>::new();
        for r in 0..tys.len() {
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, m, tys[r], &mut ti) {
                return NONE;
            }
            if ti.cls == VC_ZST {
                self.ret_off.push(0);
                continue;
            }
            any = true;
            off = round_up(off, ti.align);
            self.ret_off.push(off);
            // A member of the pack, as a field of its C struct (`leaves`' depth 1).
            known = known && (off + ti.size > 64 || self.leaves(c, m, tys[r], off, &mut leaves, 1));
            off += ti.size;
            al = ast::pick(ti.align > al, ti.align, al);
        }
        if !any {
            return NONE;
        }
        let size = round_up(off, al);
        // As `layout_of`: none past 64 bytes or when unknown.
        if size > 64 || !known {
            leaves.truncate(0);
        }
        return self.layout(size, log2(al), &leaves);
    }

    // ---- Locations ----

    // The location of byte `pos` of the body's source.
    fn loc_at(self: &mut Self, c: &cbe::CEmit, pos: u32) u32 {
        let p = Lower::p(c);
        let m = self.m as usize;
        if m >= p.lines.len() || pos as usize >= p.modules.at(m).source.len() {
            return 0;
        }
        // The last line start at or before `pos`: a body's statements come in nearby lines, so the search
        // gallops on from the last one found.
        let ls = &p.lines[m];
        let mut lo: usize = 0;
        let mut hi = ls.len();
        let last = self.loc_line as usize;
        if self.loc_m == self.m && last < hi && ls[last] <= pos {
            lo = last;
            let mut step: usize = 1;
            // Each step doubles: at most 32 steps.
            while lo + step < hi && ls[lo + step] <= pos {
                lo += step;
                step *= 2;
            }
            if lo + step < hi {
                hi = lo + step;
            }
        }
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            if ls[mid] <= pos {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let col = pos - ls[lo] + 1;
        self.loc_m = self.m;
        self.loc_line = lo as u32;
        return self.b.loc(Loc { file: self.file, line: lo as u32 + 1, col: col });
    }

    // ---- Places ----

    // Where place `pid` lives, its projections applied.
    fn place(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32, out: &mut PlaceRef) bool {
        let pl = b.place(pid);
        let l = pl.base;
        let info = self.li[l as usize];
        let mut cur = PlaceRef {
            kind: PR_MEM,
            var: NONE,
            addr: VNONE,
            m: b.module,
            t: b.local(l).ty,
            ti: info.ti,
            packed: false,
        };
        // A pointer value standing for the place it points at (a pointer variable, a folded constant).
        let mut ptr_val = VNONE;
        if info.kind == LK_VAR {
            if pl.proj_len == 0 {
                cur.kind = PR_VAR;
                cur.var = info.var;
                *out = cur;
                return true;
            }
            ptr_val = self.read_var(info.var, self.cur);
        } else if info.kind == LK_MEM {
            cur.addr = info.addr;
        } else if info.kind == LK_ZST {
            cur.kind = PR_ZST;
            cur.addr = self.sentinel(c, b.module, b.local(l).ty);
        } else if info.kind == LK_STATIC {
            let mut v = VNONE;
            if !self.static_ref(c, b, l, &mut v, &mut cur.addr) {
                return false;
            }
            if v != VNONE {
                if pl.proj_len == 0 {
                    cur.kind = PR_VAL;
                    cur.addr = v;
                    *out = cur;
                    return true;
                }
                ptr_val = v;
            }
            if info.ti.cls == VC_ZST {
                cur.kind = PR_ZST;
                cur.addr = self.sentinel(c, b.module, b.local(l).ty);
            }
        } else {
            // A capture: its env field, or the binding that field points at.
            let k = l - (b.returns + b.args - self.ncaps(b));
            let fa = self.cap_off(c, b, k);
            if fa == NONE {
                return self.fail("capture");
            }
            cur.addr = self.ptradd(self.env, VNONE, 0, fa);
            if info.byref {
                cur.addr = self.load(T_PTR, cur.addr, 0, false);
            }
            if info.ti.cls == VC_ZST {
                cur.kind = PR_ZST;
                cur.addr = self.sentinel(c, b.module, b.local(l).ty);
            }
        }
        let mut variant = NODE_NONE;
        let mut pat_m: ModuleId = 0;
        let mut pat_t = TYPE_NONE;
        let mut vbase: u32 = 0;
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if i == 0 && cur.t == TYPE_NONE && self.upack.contains_key(&l) {
                // A result of an untyped local's call.
                let o0 = (*self.upack.get(&l).unwrap() & 0xFFFFFFFF) as u32;
                if pj.kind != irc::PJ_FIELD {
                    return self.fail("untyped-projection");
                }
                cur.addr = self.ptradd(cur.addr, VNONE, 0, self.uoffs[(o0 + pj.data) as usize]);
                cur.t = pj.ty;
                if !self.ty(c, b.module, pj.ty, &mut cur.ti) {
                    return false;
                }
                continue;
            }
            if pj.kind == irc::PJ_DEREF {
                cur.addr = if ptr_val != VNONE {
                    ptr_val
                } else {
                    self.load_tagged(T_PTR, cur.addr, 0, cur.packed, self.tag_of(T_PTR, cur.in_union))
                };
                ptr_val = VNONE;
                cur.packed = false;
                cur.in_union = false;
                variant = NODE_NONE;
            } else if pj.kind == irc::PJ_FIELD || pj.kind == irc::PJ_DOWNCAST {
                let mut rm = cur.m;
                let mut rt = cur.t;
                // A member access dereferences the pointers in front of the aggregate.
                for _ in 0..4 {
                    let y = Lower::resolved(c, cur.m, cur.t, &mut rm, &mut rt);
                    if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                        break;
                    }
                    cur.addr = if ptr_val != VNONE {
                        ptr_val
                    } else {
                        self.load_tagged(T_PTR, cur.addr, 0, cur.packed, self.tag_of(T_PTR, cur.in_union))
                    };
                    ptr_val = VNONE;
                    cur.packed = false;
                    cur.in_union = false;
                    cur.m = rm;
                    cur.t = y.as_data.elem;
                }
                if ptr_val != VNONE {
                    return self.fail("place-pointer");
                }
                let _ = Lower::resolved(c, cur.m, cur.t, &mut rm, &mut rt);
                if pj.kind == irc::PJ_DOWNCAST {
                    let mut el = EnumL { ok: false };
                    if !self.enum_of(c, rm, rt, &mut el) {
                        return self.fail("downcast");
                    }
                    variant = pj.sub;
                    vbase = el.payload_off;
                    cur.addr = self.ptradd(cur.addr, VNONE, 0, el.payload_off);
                    // The payload keeps the enum's type until its member is named.
                } else {
                    let mut f = FIELD_NONE;
                    if !self.member(c, rm, rt, pj, variant, &mut f) {
                        return false;
                    }
                    // A field of a pattern type keeps it: its loads are bounded (`pat_bound`).
                    if f.t != TYPE_NONE && Lower::ast(c, f.m).type_at(f.t).has_pat() {
                        pat_m = f.m;
                        pat_t = f.t;
                    }
                    let mut off = f.off;
                    if variant != NODE_NONE {
                        off -= vbase;
                    }
                    cur.secret = cur.secret || Lower::is_secret(c, rm, rt);
                    cur.addr = self.ptradd(cur.addr, VNONE, 0, off);
                    cur.packed = cur.packed || f.packed;
                    cur.in_union = cur.in_union || pj.data == irc::PJ_UNION_FIELD;
                    // A union member reads the bytes another member wrote: one that reaches a `dyn` value
                    // erases it (`DYN_OUT`).
                    if pj.data == irc::PJ_UNION_FIELD && c.mg.reaches_dyn(rm, rt) {
                        self.dyn_use(DYN_OUT);
                    }
                    variant = NODE_NONE;
                }
            } else {
                // An index: through references to the container, into its element storage.
                let mut rm = cur.m;
                let mut rt = cur.t;
                let mut y = Lower::resolved(c, cur.m, cur.t, &mut rm, &mut rt);
                for _ in 0..4 {
                    if y.kind != TypeKind::TYPE_REFERENCE {
                        break;
                    }
                    let mut em = rm;
                    let mut et = y.as_data.elem;
                    let ey = Lower::resolved(c, rm, y.as_data.elem, &mut em, &mut et);
                    let mut hop = ey.kind == TypeKind::TYPE_ARRAY || ey.kind == TypeKind::TYPE_SIMD;
                    if ey.kind == TypeKind::TYPE_INSTANCE {
                        let nm = Lower::agg_name(c, em, et);
                        hop = nm == "Array" || nm == "Vector" || nm == "Slice" || nm == "SliceMut";
                    }
                    if !hop {
                        break;
                    }
                    cur.addr = if ptr_val != VNONE {
                        ptr_val
                    } else {
                        self.load_tagged(T_PTR, cur.addr, 0, cur.packed, self.tag_of(T_PTR, cur.in_union))
                    };
                    ptr_val = VNONE;
                    cur.packed = false;
                    cur.in_union = false;
                    rm = em;
                    rt = et;
                    y = ey;
                }
                let mut base = VNONE;
                if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                    base = if ptr_val != VNONE {
                        ptr_val
                    } else {
                        self.load_tagged(T_PTR, cur.addr, 0, cur.packed, self.tag_of(T_PTR, cur.in_union))
                    };
                    cur.in_union = false;
                } else if ptr_val != VNONE {
                    return self.fail("index-pointer");
                } else if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD {
                    base = cur.addr;
                } else {
                    let nm = Lower::agg_name(c, rm, rt);
                    let fname = ast::pick(nm == "Array", "data", "ptr");
                    let mut f = FIELD_NONE;
                    if !self.named_field(c, rm, rt, fname, &mut f) {
                        return self.fail("index-storage");
                    }
                    if nm == "Array" {
                        base = self.ptradd(cur.addr, VNONE, 0, f.off);
                    } else {
                        base = self.load_tagged(T_PTR, cur.addr, f.off, cur.packed, self.tag_of(T_PTR, cur.in_union));
                        cur.in_union = false;
                    }
                }
                ptr_val = VNONE;
                let mut eti = TyI { cls: 0 };
                if !self.ty(c, b.module, pj.ty, &mut eti) {
                    return false;
                }
                let ix = if pj.kind == irc::PJ_INDEX_CONST {
                    self.iconst(self.ptr_int(), pj.data)
                } else {
                    let v = self.operand(c, b, pj.data);
                    self.int_to(v, self.ptr_int(), Lower::signed(c, b.module, Lower::op_ty(b, pj.data)))
                };
                cur.addr = self.ptradd(base, ix, eti.size, 0);
                cur.packed = false;
                variant = NODE_NONE;
            }
            cur.m = b.module;
            cur.t = pj.ty;
            if pj.kind != irc::PJ_DOWNCAST {
                if !self.ty(c, b.module, pj.ty, &mut cur.ti) {
                    return false;
                }
            }
            if pat_t != TYPE_NONE {
                cur.m = pat_m;
                cur.t = pat_t;
                pat_t = TYPE_NONE;
            }
        }
        if ptr_val != VNONE {
            return self.fail("place-value");
        }
        cur.kind = ast::pick(cur.ti.cls == VC_ZST, PR_ZST, PR_MEM);
        if cur.kind == PR_ZST && pl.proj_len != 0 && !self.zst_place_kept(c, b, pl) {
            cur.addr = self.sentinel(c, b.module, pl.ty);
        }
        *out = cur;
        return true;
    }

    // Whether zero-sized place `pl` keeps its own address instead of the sentinel, as C's references do:
    // `*p` is the pointer, and a field of a sized struct (a flexible array member) sits at its offset.
    fn zst_place_kept(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pl: irc::Place) bool {
        let last = b.proj(pl.proj_start + pl.proj_len - 1);
        if last.kind == irc::PJ_DEREF {
            return true;
        }
        if last.kind != irc::PJ_FIELD {
            return false;
        }
        let mut fm = b.module;
        let mut ft = last.ty;
        let fy = Lower::resolved(c, b.module, last.ty, &mut fm, &mut ft);
        if fy.kind == TypeKind::TYPE_BUILTIN && fy.builtin() == BuiltinType::BT_VOID {
            return false;
        }
        let ownt = if pl.proj_len > 1 {
            b.proj(pl.proj_start + pl.proj_len - 2).ty
        } else {
            b.local(pl.base).ty
        };
        let mut om = b.module;
        let mut ot = ownt;
        let oy = Lower::resolved(c, b.module, ownt, &mut om, &mut ot);
        let mut ostruct = oy.kind == TypeKind::TYPE_STRUCT;
        if oy.kind == TypeKind::TYPE_INSTANCE {
            let oi = *Lower::ast(c, om).instance(oy.as_data.inst);
            ostruct = Lower::ast(c, oi.module).at_const(oi.decl).kind == NodeKind::NODE_STRUCT;
        }
        let mut oti = TyI { cls: 0 };
        return ostruct && self.ty(c, b.module, ownt, &mut oti) && oti.cls != VC_ZST;
    }

    // The number of captures of the body being lowered (0 outside a closure).
    const fn ncaps(self: &Self, b: &irc::CoreBody) u32 {
        let mut n: u32 = 0;
        for l in 0..self.li.len() {
            if self.li[l].kind == LK_CAP {
                n += 1;
            }
        }
        let _ = b;
        return n;
    }

    // The env offset of capture `k`, NONE when it has no storage.
    const fn cap_off(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, k: u32) u32 {
        let mut off: u32 = 0;
        let base = b.returns + b.args - self.ncaps(b);
        for i in 0..k + 1 {
            let info = self.li[(base + i) as usize];
            if info.ti.cls == VC_ZST {
                if i == k {
                    return NONE;
                }
                continue;
            }
            let sz = ast::pick(info.byref, self.pkg.ptr_bytes, info.ti.size);
            let al = ast::pick(info.byref, self.pkg.ptr_bytes, info.ti.align);
            off = round_up(off, al);
            if i == k {
                return off;
            }
            off += sz;
        }
        let _ = c;
        return NONE;
    }

    // The shape of payload enum `(rm, rt)`; a concrete one's is the same in every body (grounded first,
    // as `fields_of`).
    fn enum_of(self: &mut Self, c: &mut cbe::CEmit, rm0: ModuleId, rt0: TypeId, out: &mut EnumL) bool {
        let (rm, rt) = self.grounded(c, rm0, rt0);
        let key = Lower::tkey(c, rm, rt);
        if let Some(v) = self.cc.ecache.get(&key) {
            *out = *v;
            return true;
        }
        if !self.enum_of_i(c, rm, rt, out) {
            return false;
        }
        if Lower::same_in_every_body(c, rm, rt) {
            self.cc.ecache.insert(key, *out);
        }
        return true;
    }

    fn enum_of_i(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, out: &mut EnumL) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        if y.kind == TypeKind::TYPE_ENUM {
            return self.enum_shape(c, y.module, y.as_data.decl, out);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *Lower::ast(c, rm).instance(y.as_data.inst);
        let nb = c.mg.push_generics(it.module, Lower::ast(c, it.module).ext(it.decl).aggregate.generics, rm, &it);
        let ok = Lower::ast(c, it.module).at_const(it.decl).kind == NodeKind::NODE_ENUM && self.enum_shape(
            c,
            it.module,
            it.decl,
            out,
        );
        c.mg.pop_subs(nb);
        return ok;
    }

    // The greatest discriminant of enum type `(m, t)`, the bound of its tag (a value of an enum is one of
    // its variants); VNONE for another type, a C enum (whose values C may give) or a negative discriminant.
    fn enum_bound(self: &mut Self, c: &cbe::CEmit, m: ModuleId, t: TypeId) u32 {
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_ENUM {
            return self.tag_bound(c, y.module, y.as_data.decl);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return VNONE;
        }
        let it = *Lower::ast(c, rm).instance(y.as_data.inst);
        if Lower::ast(c, it.module).at_const(it.decl).kind != NodeKind::NODE_ENUM {
            return VNONE;
        }
        return self.tag_bound(c, it.module, it.decl);
    }

    // The greatest value a place of range pattern type `(m, t)` holds as an unsigned load bound
    // (MEM_RANGE): its greatest bound, when its least one is at least 0 and it fits a Value. VNONE else.
    fn pat_bound(self: &Self, c: &cbe::CEmit, m: ModuleId, t: TypeId) u32 {
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        let (mut lo, mut hi, mut hl, mut hh) = (i128::zero(), i128::zero(), false, false);
        if y.kind != TypeKind::TYPE_BUILTIN || !y.has_pat() || !c.mg.pat_bounds(
            rm,
            y.pat(),
            &mut lo,
            &mut hi,
            &mut hl,
            &mut hh,
        ) || !hh {
            return VNONE;
        }
        let unsigned = bt_is_unsigned(y.builtin());
        if !unsigned && (!hl || lo.is_negative()) || hi.is_negative() || hi.limb(1) != 0 || hi.limb(0) >= VNONE as u64 {
            return VNONE;
        }
        return hi.limb(0) as u32;
    }

    // `enum_bound` of enum declaration `dn` of module `dm`.
    fn tag_bound(self: &mut Self, c: &cbe::CEmit, dm: ModuleId, dn: NodeId) u32 {
        let key = dm as u64 << 32 | dn as u64;
        if let Some(v) = self.cc.bcache.get(&key) {
            return *v;
        }
        let a = Lower::ast(c, dm);
        let ms = a.ext(dn).aggregate.members;
        let pk = Lower::p(c);
        let mut hi: i64 = -1;
        if !a.ext_agg(dn).is_extern && pk.cir != null {
            let it = pk.cir as *mut iri::Interp;
            let mut cur: i64 = -1;
            for k in 0..ms.len {
                if !unsafe (*it).discr(dm, a.list(ms)[k as usize], cur, &mut cur) || cur < 0 {
                    hi = -1;
                    break;
                }
                hi = hi.max(cur);
            }
        }
        let r = ast::pick(hi < 0 || hi > 0x7FFFFFFF, VNONE, hi as u32);
        self.cc.bcache.insert(key, r);
        return r;
    }

    // The address of the aligned sentinel standing for a zero-sized value of `(m, t)`.
    fn sentinel(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) Value {
        let mut rm = m;
        let mut rt = t;
        let _ = Lower::resolved(c, m, t, &mut rm, &mut rt);
        let lo = c.mg.layout_sub(rm, rt);
        let al: u64 = ast::pick(lo.ok && lo.align > 1, lo.align, 1u64);
        let s = self.sentinel_sym(c, al);
        let k = self.sym_of(s);
        return self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
    }

    // The sentinel byte `__sc_zst_<align>` every zero-sized reference of that alignment addresses.
    fn sentinel_sym(self: &mut Self, c: &mut cbe::CEmit, al: u64) u32 {
        // The registry unit defines it: one byte per alignment program-wide.
        let mut cn = String::new();
        c.sentinel(al, &mut cn);
        self.sbuf.clear();
        self.sbuf.push_str("__sc_zst_");
        self.sbuf.push_u64(al);
        let s = self.pkg.symbol(&self.sbuf, SK_DATA);
        if self.pkg.syms[s as usize].def == NONE {
            let none: []u8 = [];
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(s, 1, log2(al as u32) as u8, false, none, nr);
        }
        return s;
    }

    // A static or constant item's storage `addr`, or its folded value `val` (a const parameter).
    fn static_ref(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, l: u32, val: &mut Value, addr: &mut Value) bool {
        let d = b.local(l);
        let item = d.item;
        let mut cv: i64 = 0;
        let mut bt = BuiltinType::BT_COUNT;
        if c.mg.fold_param(item.module, item.node, &mut cv, &mut bt) {
            let mt = self.builtin_mty(bt);
            *val = self.iconst(mt, cv as u64);
            return true;
        }
        let mut sym = String::new();
        if item.node == NODE_NONE || !c.mg.const_sym(item.module, item.node, &mut sym) {
            return self.fail("static-sym");
        }
        let ia = Lower::ast(c, item.module).at_const(item.node);
        if ia.kind == NodeKind::NODE_CONST && ia.as_const_def().is_extern && !ia.as_const_def().is_static_mut {
            // A C header's constant: its value as the header defines it, the object it names, else only the C
            // compiler knows it.
            let key = item.module as u64 << 32 | item.node as u64;
            if let Some(o) = Lower::p(c).extern_objs.get(&key) {
                *addr = self.symaddr(o.as_str(), SK_DATA);
                self.mark_ext(o.as_str());
                return true;
            }
            if let Some(x) = Lower::p(c).extern_ints.get(&key) {
                let mut ti = TyI { cls: 0 };
                if !self.ty(c, b.module, d.ty, &mut ti) {
                    return false;
                }
                if ti.cls == VC_SCALAR && (is_int(ti.mty) && ti.mty != T_I128 || ti.mty == T_PTR) {
                    *val = self.iconst(ti.mty, (*x) as u64);
                    return true;
                }
            }
            self.pend_c = "reads a C header's constant";
            self.pend_name = sym.clone();
        }
        // Code built apart may name a static by its symbol: one that reaches a `dyn` value lets it out
        // (`DYN_OUT`).
        if c.mg.reaches_dyn(b.module, d.ty) {
            self.dyn_use(DYN_OUT);
        }
        // Its storage, which C may not have needed.
        if !c.lir_stat_need(b.module, item, d.ty, &sym) {
            return self.fail("static-type");
        }
        if c.is_tls(item) {
            let k = self.sym(&sym, SK_TLS);
            *addr = self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
        } else {
            *addr = self.symaddr(&sym, SK_DATA);
        }
        if ia.kind == NodeKind::NODE_CONST && ia.as_const_def().is_extern {
            self.mark_ext(&sym);
        }
        return true;
    }

    // The value of scalar place `p`; a `bool` one's load reads 0 or 1 (MEM_BOOL).
    fn read(self: &mut Self, c: &cbe::CEmit, p: PlaceRef) Value {
        if p.kind == PR_VAR {
            return self.read_var(p.var, self.cur);
        }
        if p.kind == PR_VAL {
            return p.addr;
        }
        if p.kind == PR_ZST || p.ti.cls != VC_SCALAR {
            return self.fail_v("read");
        }
        let zo = ast::pick(p.ti.mty == T_I8 && Lower::builtin(c, p.m, p.t) == BuiltinType::BT_BOOL, MEM_BOOL, 0u16);
        let mut ub = ast::pick(zo == 0 && is_int(p.ti.mty), self.enum_bound(c, p.m, p.t), VNONE);
        if zo == 0 && ub == VNONE && is_int(p.ti.mty) && p.ti.mty != T_I128 {
            ub = self.pat_bound(c, p.m, p.t);
        }
        let v = self.load_bounded(
            p.ti.mty,
            p.addr,
            0,
            p.packed,
            self.tag_of_type(c, p.ti.mty, p.m, p.t, p.in_union) | zo,
            ub,
        );
        return if p.secret {
            self.inst(O_SECRET, p.ti.mty, 0, v, VNONE, VNONE)
        } else {
            v
        };
    }

    // Whether resolved `(rm, rt)` is `std::crypto::secret::Secret`: the reads of its field are secret.
    const fn is_secret(c: &cbe::CEmit, rm: ModuleId, rt: TypeId) bool {
        if c.mg.secret.node == NODE_NONE {
            return false;
        }
        let y = Lower::ast(c, rm).type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = Lower::ast(c, rm).instance(y.as_data.inst);
        return it.module == c.mg.secret.mid && it.decl == c.mg.secret.node;
    }

    // Whether every non-ZST byte of `(m, t)` is secret data (`Secret<T>`, array of secret data, or a
    // struct/tuple whose non-ZST fields are all secret data — never slices, pointers, or mixed structs).
    fn is_secret_value(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, depth: u32) bool {
        if c.mg.secret.node == NODE_NONE || t == TYPE_NONE || depth > 32 {
            return false;
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if Lower::is_secret(c, rm, rt) {
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.is_secret_value(c, rm, y.as_data.arr.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = Lower::ast(c, rm).instance(y.as_data.inst);
            if Lower::ast(c, it.module).at_const(it.decl).kind != NodeKind::NODE_STRUCT {
                return false;
            }
        } else if y.kind != TypeKind::TYPE_STRUCT {
            return false;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            self.give_fields(fl);
            return false;
        }
        let mut any = false;
        let mut all = true;
        for k in 0..fl.len() {
            let f = fl[k];
            if f.t == TYPE_NONE {
                all = false;
                break;
            }
            let mut fti = TyI { cls: 0 };
            if self.ty(c, f.m, f.t, &mut fti) && fti.cls == VC_ZST {
                continue;
            }
            any = true;
            if !self.is_secret_value(c, f.m, f.t, depth + 1) {
                all = false;
                break;
            }
        }
        self.give_fields(fl);
        return any && all;
    }

    // Whether parameter type `(m, t)` has pure secret storage (or a single-level reference/pointer to it)
    // so loads from the parameter carry secret taint in `@constant_time` checking.
    fn is_secret_param(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) bool {
        if c.mg.secret.node == NODE_NONE || t == TYPE_NONE {
            return false;
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            return self.is_secret_value(c, rm, y.as_data.elem, 0);
        }
        return self.is_secret_value(c, rm, rt, 0);
    }

    fn write(self: &mut Self, c: &cbe::CEmit, p: PlaceRef, v: Value) bool {
        if p.kind == PR_VAR {
            self.write_var(p.var, v);
            return true;
        }
        if p.kind == PR_ZST {
            return true;
        }
        if p.kind != PR_MEM {
            return self.fail("write");
        }
        self.store_tagged(v, p.addr, 0, p.packed, self.tag_of_type(c, self.vty(v), p.m, p.t, p.in_union));
        return true;
    }

    // The address of place `pid`.
    fn place_addr(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32) Value {
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, pid, &mut p) {
            return VNONE;
        }
        if p.kind == PR_MEM || p.kind == PR_ZST {
            return p.addr;
        }
        return self.fail_v("address-of-value");
    }
}

extend Lower {
    // ---- Operands ----

    // The type of operand `opid` (a copy without one has its place's).
    const fn op_ty(b: &irc::CoreBody, opid: u32) TypeId {
        let op = b.operand(opid);
        if op.ty == TYPE_NONE && op.kind != irc::OP_CONST {
            return b.place(op.data).ty;
        }
        return op.ty;
    }

    // The value of scalar operand `opid`; VNONE for a zero-sized one.
    fn operand(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32) Value {
        let op = b.operand(opid);
        if op.kind == irc::OP_CONST {
            let mut ti = self.hint;
            let ct = b.constant(op.data).ty;
            let t0 = ast::pick(ct != TYPE_NONE, ct, op.ty);
            if t0 != TYPE_NONE && !self.ty(c, b.module, t0, &mut ti) {
                return VNONE;
            }
            return self.constant(c, b, op.data, ti);
        }
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, op.data, &mut p) {
            return VNONE;
        }
        if p.kind == PR_ZST {
            return VNONE;
        }
        return self.read(c, p);
    }

    // The address of operand `opid` held in memory: its place, or a temporary holding the constant.
    fn operand_addr(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32, ti: TyI) Value {
        let op = b.operand(opid);
        if op.kind != irc::OP_CONST {
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, op.data, &mut p) {
                return VNONE;
            }
            if p.kind == PR_MEM || p.kind == PR_ZST {
                return p.addr;
            }
            // A scalar place standing for memory of its size (a vector read as its array).
            let v = self.read(c, p);
            let t = self.new_slot(ti);
            self.store(v, t, 0, false);
            return t;
        }
        let t = self.new_slot(ti);
        return ast::pick(!self.const_into(c, b, op.data, t, ti), VNONE, t);
    }

    // Store operand `opid` of type `ti` into memory at `dst`.
    fn operand_into(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32, dst: Value, ti: TyI) bool {
        if ti.cls == VC_ZST {
            return true;
        }
        let op = b.operand(opid);
        self.hint = ti;
        if ti.cls == VC_SCALAR {
            let v = self.operand(c, b, opid);
            if v == VNONE {
                return self.fail("operand");
            }
            // C's implicit conversion at the store.
            let ot = Lower::op_ty(b, opid);
            let fv = self.fit(v, ti.mty, ot != TYPE_NONE && Lower::signed(c, b.module, ot));
            self.store(fv, dst, 0, false);
            return true;
        }
        if op.kind == irc::OP_CONST {
            return self.const_into(c, b, op.data, dst, ti);
        }
        let a = self.operand_addr(c, b, opid, ti);
        if a == VNONE {
            return false;
        }
        let ot = Lower::op_ty(b, opid);
        if self.opt && ti.size > 0 && ti.size <= 32 {
            if (a & VPARAM) != 0 {
                if self.copy_small_agg(c, b.module, ot, dst, a, ti, false, dst != self.ret_ptr, dst == self.ret_ptr) {
                    return true;
                }
            } else if dst == self.ret_ptr && self.word_result(c, b.module, ot, ti, false) {
                if self.copy_small_agg(c, b.module, ot, dst, a, ti, true, false, true) {
                    return true;
                }
            }
        }
        self.memcpy(dst, a, ti.size);
        return true;
    }

    // Whether `addr + off` is known to be less aligned than `need` (for slot-derived addresses so
    // `Verifier::check`'s slot alignment check never rejects a load/store).
    const fn addr_unaligned(self: &Self, addr: Value, off: u32, need: u32) bool {
        if need <= 1 {
            return false;
        }
        let mut a = addr;
        let mut tot = off;
        for _ in 0..4 {
            if a == VNONE || (a & (VPARAM | VFLAG)) != 0 {
                return tot % need != 0;
            }
            let t = self.b.insts[a as usize];
            if t.op == O_SLOTADDR {
                let sal = 1u32 << self.b.slots[t.a as usize].align_log2;
                return sal < need || tot % need != 0;
            }
            if t.op == O_PTRADD && t.b == VNONE {
                tot = tot.wrapping_add(t.c);
                a = t.a;
                continue;
            }
            return tot % need != 0;
        }
        return true;
    }

    // Copy a small aggregate (`<= 32 B`) from `src` to `dst` using exact non-overlapping scalar leaf
    // loads/stores (when zero padding bytes exist) or whole 8/4/2/1-byte chunk loads/stores. All loads
    // precede all stores so overlapping `src`/`dst` stay sound. False when the caller must use `memcpy`.
    fn copy_small_agg(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        ty: TypeId,
        dst: Value,
        src: Value,
        ti: TyI,
        src_packed: bool,
        dst_packed: bool,
        prefer_chunks: bool,
    ) bool {
        if !self.opt || ti.size == 0 || ti.size > 32 {
            return false;
        }
        if ty != TYPE_NONE {
            let l = self.layout_of(c, m, ty, ti) as usize;
            let nl = self.b.pool[l + 2] as usize;
            if nl > 0 && nl <= 4 {
                let mut pos: u32 = 0;
                let mut exact = true;
                for q in 0..nl {
                    let lo = self.b.pool[l + 3 + 2 * q];
                    let lt = self.b.pool[l + 4 + 2 * q] as u8;
                    let lb = type_bytes(lt, self.pkg.ptr_bytes);
                    let scalar = is_int(lt) && lt != T_I128 || lt == T_PTR || is_float(lt);
                    let chunk_ok = !prefer_chunks || lo % 8 == 0 && lb == (ti.size - lo).min(8);
                    if !scalar || !chunk_ok || lo != pos {
                        exact = false;
                        break;
                    }
                    pos += lb;
                }
                if exact && pos == ti.size {
                    let mut vs: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
                    let mut offs: [u32; 4] = [0, 0, 0, 0];
                    let mut als: [u32; 4] = [1, 1, 1, 1];
                    for q in 0..nl {
                        let lo = self.b.pool[l + 3 + 2 * q];
                        let lt = self.b.pool[l + 4 + 2 * q] as u8;
                        let al = type_align(lt, self.pkg.ptr_bytes);
                        offs[q] = lo;
                        als[q] = al;
                        let sp = src_packed || ti.align < al || lo % al != 0 || self.addr_unaligned(src, lo, al);
                        vs[q] = self.load(lt, src, lo, sp);
                    }
                    for q in 0..nl {
                        let lo = offs[q];
                        let al = als[q];
                        let dp = dst_packed || ti.align < al || lo % al != 0 || self.addr_unaligned(dst, lo, al);
                        self.store(vs[q], dst, lo, dp);
                    }
                    return true;
                }
            }
        }
        if !prefer_chunks {
            return false;
        }
        let cw: u32 = if !prefer_chunks && ti.align == 4 && ti.size <= 16 && ti.size % 4 == 0 {
            4
        } else {
            8
        };
        let nc = (ti.size + cw - 1) / cw;
        for w in 0..nc {
            let n = (ti.size - cw * w).min(cw);
            if (n & n - 1) != 0 {
                return false;
            }
        }
        let mut vs: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        for w in 0..nc {
            let n = (ti.size - cw * w).min(cw);
            let sp = src_packed || ti.align < n || self.addr_unaligned(src, cw * w, n);
            vs[w as usize] = self.load(int_type(n), src, cw * w, sp);
        }
        for w in 0..nc {
            let n = (ti.size - cw * w).min(cw);
            let dp = dst_packed || ti.align < n || self.addr_unaligned(dst, cw * w, n);
            self.store(vs[w as usize], dst, cw * w, dp);
        }
        return true;
    }

    // ---- Constants ----

    // The source a constant's span indexes: an inlined constant's own module's.
    const fn const_src(c: &cbe::CEmit, b: &irc::CoreBody, k: &irc::Constant) str<'static> {
        let m = ast::pick(k.item.node != NODE_NONE, k.item.module, b.module);
        return Lower::p(c).modules.at(m as usize).source.as_str();
    }

    // Scalar constant `cid` of type `ti`.
    fn constant(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, cid: u32, ti: TyI) Value {
        let k = b.constant(cid);
        if k.kind == irc::CK_UNIT || ti.cls == VC_ZST {
            return VNONE;
        }
        if ti.cls != VC_SCALAR {
            return self.fail_v("constant-memory");
        }
        let mt = ti.mty;
        if k.kind == irc::CK_INT || k.kind == irc::CK_BOOL {
            let mut v: i64 = k.val;
            if k.kind == irc::CK_INT && !k.int_value(Lower::const_src(c, b, &k), &mut v) {
                return self.fail_v("int-constant");
            }
            if is_float(mt) {
                let f = v as f64;
                return self.fconst(mt, ast::pick(mt == T_F32, fl::f32_bits(f as f32), fl::f64_bits(f)));
            }
            if is_vec(mt) {
                return self.fail_v("vector-int-constant");
            }
            return self.iconst(mt, v as u64);
        }
        if k.kind == irc::CK_FLOAT {
            let src = Lower::const_src(c, b, &k);
            if k.raw.end <= k.raw.start || k.raw.end as usize > src.len() {
                return self.fail_v("float-constant");
            }
            let r = float_literal_value(src, k.raw, mt == T_F32);
            if r.is_none() || !is_float(mt) {
                return self.fail_v("float-constant");
            }
            let f = r.unwrap();
            return self.fconst(mt, ast::pick(mt == T_F32, fl::f32_bits(f as f32), fl::f64_bits(f)));
        }
        if k.kind == irc::CK_FBITS {
            if !is_float(mt) {
                return self.fail_v("float-constant");
            }
            return self.fconst(mt, k.val as u64);
        }
        if k.kind == irc::CK_STR || k.kind == irc::CK_BYTES {
            // A C-string context: the bytes' address.
            return self.str_data(c, b, &k);
        }
        if k.kind == irc::CK_ITEM {
            let ia = Lower::ast(c, k.item.module);
            if k.targ_len() != 0 && ia.at_const(k.item.node).kind == NodeKind::NODE_CONST {
                let a = self.assoc_addr(c, b, &k);
                if a == VNONE {
                    return VNONE;
                }
                return self.load(mt, a, 0, false);
            }
            self.sbuf.clear();
            let mut s = String::new();
            if !c.callee_sym(
                b,
                k.item,
                k.targ_start(),
                k.targ_len(),
                TYPE_NONE,
                TYPE_NONE,
                TYPE_NONE,
                TYPE_NONE,
                &mut s,
            ) {
                return self.fail_v("item-sym");
            }
            let v = self.symaddr(&s, SK_FUNC);
            let fnn = ia.at_const(k.item.node);
            if fnn.kind == NodeKind::NODE_FUNCTION && ia.ext(k.item.node).function.is_extern() {
                self.mark_ext(&s);
                if c.mg.takes_secret(k.item.module, k.item.node) {
                    self.mark_sec(&s);
                }
                if c.mg.sig_reaches_dyn(k.item.module, k.item.node) {
                    self.dyn_use(DYN_OUT);
                }
            }
            if fnn.kind == NodeKind::NODE_FUNCTION && k.targ_len() == 0 && !self.ref_sig(
                c,
                self.pkg.find_symbol(&s),
                k.item.module,
                k.item.node,
            ) {
                return VNONE;
            }
            return v;
        }
        return self.fail_v("constant");
    }

    // The address of an associated constant's static.
    fn assoc_addr(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, k: &irc::Constant) Value {
        let mut s = String::new();
        if !c.assoc_const_ref(b, k, &mut s) {
            return self.fail_v("assoc-const");
        }
        return self.symaddr(&s, SK_DATA);
    }

    // The read-only data holding string constant `k`'s bytes and a terminating 0: its address.
    fn str_data(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, k: &irc::Constant) Value {
        let mut bytes = String::new();
        if k.kind == irc::CK_BYTES {
            // A folded `const fn` call's: the body holds them.
            for q in 0..k.val & 0xFFFFFFFF {
                bytes.push_byte(b.bytes[((k.val >> 32) + q) as usize]);
            }
        } else {
            let src = Lower::const_src(c, b, k);
            if k.raw.end as usize > src.len() || k.raw.end < k.raw.start {
                return self.fail_v("string-constant");
            }
            let mut tmp = String::new();
            cbe::str_const_bytes(src.slice(k.raw.start as usize, k.raw.end as usize), k.val, &mut tmp, &mut bytes);
        }
        self.str_len = bytes.len() as u64;
        let s = self.rodata(&mut bytes);
        let kk = self.sym_of(s);
        return self.inst(O_SYMADDR, T_PTR, 0, kk, 0, VNONE);
    }

    // The read-only data symbol `.str.<hash>.<size>` of `bytes` and a NUL (appended), one per content.
    fn rodata(self: &mut Self, bytes: &mut String) u32 {
        bytes.push_byte(0);
        self.sbuf.clear();
        self.sbuf.push_str(".str.");
        self.sbuf.push_hex(nm::hash_bytes(bytes.as_ptr(), bytes.len()), false);
        self.sbuf.push_byte(b'.');
        self.sbuf.push_u64(bytes.len() as u64);
        let s = self.pkg.symbol(&self.sbuf, SK_DATA);
        if self.pkg.syms[s as usize].def == NONE {
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(s, bytes.len() as u32, 0, true, ast::str_bytes(bytes.as_str()), nr);
        }
        return s;
    }

    // Store constant `cid` of memory type `ti` at `dst`.
    fn const_into(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, cid: u32, dst: Value, ti: TyI) bool {
        let k = b.constant(cid);
        if ti.cls == VC_ZST || k.kind == irc::CK_UNIT {
            return true;
        }
        if ti.cls == VC_SCALAR {
            let v = self.constant(c, b, cid, ti);
            if v == VNONE {
                return false;
            }
            self.store(v, dst, 0, false);
            return true;
        }
        if k.kind == irc::CK_INT || k.kind == irc::CK_FLOAT {
            // An integer constant of an aggregate type is its zero; a number of a complex type is its
            // real part.
            self.memset0(dst, ti.size);
            let kb = Lower::builtin(c, b.module, k.ty);
            let cplx = kb == BuiltinType::BT_C32 || kb == BuiltinType::BT_C64 || k.ty == TYPE_NONE && k.kind == irc::CK_FLOAT;
            if cplx && (ti.size == 8 && ti.align == 4 || ti.size == 16 && ti.align == 8) {
                let ft = ast::pick(ti.size == 8, T_F32, T_F64);
                let fv = self.constant(c, b, cid, TyI { cls: VC_SCALAR, mty: ft, size: ti.size / 2, align: ti.align });
                if fv == VNONE {
                    return false;
                }
                self.store(fv, dst, 0, false);
            }
            return true;
        }
        if k.kind == irc::CK_STR || k.kind == irc::CK_BYTES {
            // A `str` view or a slice: the bytes' address and their length.
            let p = self.str_data(c, b, &k);
            if p == VNONE {
                return false;
            }
            let n = self.iconst(self.ptr_int(), self.str_len);
            self.store(p, dst, 0, false);
            self.store(n, dst, self.pkg.ptr_bytes, false);
            return true;
        }
        if k.kind == irc::CK_WIDE {
            let w = *Lower::ast(c, b.module).wide_lits.at(k.val as usize);
            for i in 0..ti.size / 8 {
                let lw = if i < 16 {
                    w.limbs[i as usize]
                } else {
                    0u64
                };
                let v = self.iconst(T_I64, lw);
                self.store(v, dst, i * 8, false);
            }
            return true;
        }
        if k.kind == irc::CK_ITEM {
            let a = self.assoc_addr(c, b, &k);
            if a == VNONE {
                return false;
            }
            self.memcpy(dst, a, ti.size);
            return true;
        }
        return self.fail("constant-into");
    }
}

extend Lower {
    // ---- Scalar rvalues ----

    // Pointer `a` as a reference's address, never null (`PTR_NONNULL`): itself when an address the body makes
    // (a slot's, a symbol's, a reference's), else a copy that says so (`lir::opt` keeps it while `a` does not).
    fn nonnull_copy(self: &mut Self, a: Value) Value {
        if (a & VPARAM) == 0 {
            let t = self.b.insts[a as usize];
            if t.op == O_SLOTADDR || t.op == O_SYMADDR || t.op == O_PTRADD && (t.aux & PTR_NONNULL) != 0 {
                return a;
            }
        }
        return self.inst(O_PTRADD, T_PTR, PTR_NONNULL, a, VNONE, 0);
    }

    // The value of rvalue `rid`, of scalar type `ti`.
    fn rvalue(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rid: u32, ti: TyI) Value {
        let rv = b.rvalue(rid);
        if rv.kind == irc::RV_USE {
            let v = self.operand(c, b, rv.a);
            // A raw pointer retyped as a reference (`&*(p + i)`, which the Core IR makes a use): never null.
            if v != VNONE && (v & VFLAG) == 0 && rv.target != TYPE_NONE && self.vty(v) == T_PTR {
                let (mut rm, mut rt) = (b.module, TYPE_NONE);
                let (mut om, mut ot) = (b.module, TYPE_NONE);
                let ry = Lower::resolved(c, b.module, rv.target, &mut rm, &mut rt);
                let oy = Lower::resolved(c, b.module, Lower::op_ty(b, rv.a), &mut om, &mut ot);
                if ry.kind == TypeKind::TYPE_REFERENCE && oy.kind == TypeKind::TYPE_POINTER {
                    return self.nonnull_copy(v);
                }
            }
            if v != VNONE && (rv.pflags & 0x78) != 0 && float_like(self.vty(v)) {
                let af = (rv.pflags >> 3 & 0xF) as u16;
                let _ = self.inst(O_ASSUME, T_NONE, AK_FLOAT | af, v, VNONE, VNONE);
            }
            return v;
        }
        if rv.kind == irc::RV_ADDR {
            return self.place_addr(c, b, rv.a);
        }
        if rv.kind == irc::RV_REF {
            // A reference is never null: the address made for it here says so (`PTR_NONNULL`); the
            // address of another value (`&*p`) is a copy of it that says so.
            let n = self.b.insts.len() as u32;
            let a = self.place_addr(c, b, rv.a);
            if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && a >= n && self.b.insts[a as usize].op == O_PTRADD {
                self.b.insts.index_mut(a as usize).aux |= PTR_NONNULL;
                return a;
            }
            if a == VNONE || (a & VFLAG) != 0 || self.vty(a) != T_PTR {
                return a;
            }
            return self.nonnull_copy(a);
        }
        if rv.kind == irc::RV_CAST {
            return self.cast(c, b, rv, ti);
        }
        if rv.kind == irc::RV_UNARY {
            return self.unary(c, b, rv, ti);
        }
        if rv.kind == irc::RV_BINARY {
            return self.binary(c, b, rv, ti);
        }
        if rv.kind == irc::RV_LEN {
            return self.len(c, b, rv.a, ti);
        }
        if rv.kind == irc::RV_DISCRIMINANT {
            return self.discriminant(c, b, rv.a, ti);
        }
        if rv.kind == irc::RV_INTRINSIC {
            return self.intrinsic(c, b, rv, ti);
        }
        if rv.kind == irc::RV_AGGREGATE && rv.c == irc::AGG_VARIANT {
            // A variant of an enum without payloads: its discriminant.
            let mut d: i64 = 0;
            if !self.variant_value(c, rv.item.module, rv.item.node, &mut d) {
                return VNONE;
            }
            return self.iconst(ti.mty, d as u64);
        }
        if rv.kind == irc::RV_CLOSURE && rv.b == 0 {
            let mut s = String::new();
            c.mg.closure_sym(rv.item.module, rv.item.node, &mut s);
            return self.symaddr(&s, SK_FUNC);
        }
        if rv.kind == irc::RV_SIMD {
            return self.simd(c, b, rv, ti, VNONE);
        }
        return self.fail_v("rvalue");
    }

    // The discriminant of enum variant `vd` (module `vm`): its explicit value, else one past the one
    // before it.
    fn variant_value(self: &mut Self, c: &mut cbe::CEmit, vm: ModuleId, vd: NodeId, out: &mut i64) bool {
        let pk = Lower::p(c);
        let mut pos: i64 = 0;
        let en = pk.variant_enum(DefId { module: vm, node: vd }, &mut pos);
        if pk.cir == null {
            return self.fail("variant");
        }
        let a = Lower::ast(c, vm);
        let mut ms = NodeList { start: 0, len: 0 };
        if en == NODE_NONE {
            // An extern enum's variant (the header checks assert its value): its enum in an extern block.
            ms = Lower::extern_enum_members(a, vd);
            if ms.len == 0 {
                return self.fail("variant");
            }
        } else {
            ms = a.ext(en).aggregate.members;
        }
        let mut cur: i64 = -1;
        let it = pk.cir as *mut iri::Interp;
        for k in 0..ms.len {
            let mid = a.list(ms)[k as usize];
            if !unsafe (*it).discr(vm, mid, cur, &mut cur) {
                return self.fail("discriminant");
            }
            if mid == vd {
                *out = cur;
                return true;
            }
        }
        return self.fail("variant");
    }

    // A numeric conversion (with the language's saturating float to integer), a mask's bits, a
    // vector's array, or a conversion method's call.
    fn cast(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI) Value {
        if rv.b == irc::CAST_COERCE_FROM {
            return self.coerce(c, b, rv, VNONE, ti);
        }
        let ft0 = Lower::op_ty(b, rv.a);
        let ft = ast::pick(ft0 == TYPE_NONE, rv.target, ft0);
        let mut fi = TyI { cls: 0 };
        if !self.ty(c, b.module, ft, &mut fi) {
            return VNONE;
        }
        // A cast of a type that reaches a `dyn` value erases it: code built apart may get it (`DYN_OUT`).
        if c.mg.reaches_dyn(b.module, ft) {
            self.dyn_use(DYN_OUT);
        }
        self.hint = fi;
        if rv.b == irc::CAST_SIMD_ARRAY {
            // An array to its vector: the same bytes, aligned as the array.
            let a = self.operand_addr(c, b, rv.a, fi);
            if a == VNONE {
                return VNONE;
            }
            return self.inst(O_LOAD, ti.mty, log2(fi.align) as u16, a, VNONE, 0);
        }
        let v = self.operand(c, b, rv.a);
        if v == VNONE || fi.cls != VC_SCALAR {
            return self.fail_v("cast-operand");
        }
        let from = fi.mty;
        let to = ti.mty;
        let fs = Lower::signed(c, b.module, ft);
        let ts = Lower::signed(c, b.module, rv.target);
        if is_vec(from) || is_vec(to) {
            let unchk = rv.b == irc::CAST_UNCHECKED || (rv.pflags & irc::RVF_NSW) != 0;
            if is_vec(from) && is_vec(to) && lanes(from) == lanes(to) {
                return self.vec_convert(v, from, to, fs, ts, unchk);
            }
            let flags = ast::pick(fs, VOP_SIGNED, 0) | ast::pick(ts, VOP_DSIGNED, 0) | ast::pick(
                unchk,
                VOP_UNCHECKED,
                0,
            );
            return self.vop(irc::OP_CAST as u16 | flags, to, [v], VNONE);
        }
        if rv.b == irc::CAST_MASK_BITS {
            return self.int_to(v, to, false);
        }
        return self.convert(v, from, to, fs, ts, rv.b == irc::CAST_UNCHECKED);
    }

    // Vector `v` of type `from` (signed `fs`) as vector type `to` (signed `ts`, same lane count), using
    // native LIR vector conversion ops so `wide` and the hardware backends keep them in registers.
    fn vec_convert(self: &mut Self, v: Value, from: u8, to: u8, fs: bool, ts: bool, unchecked: bool) Value {
        if from == to {
            return v;
        }
        let fl = lane_type(from);
        let tl = lane_type(to);
        let n = lanes(to);
        if fl == tl {
            return v;
        }
        let fb = type_bytes(fl, 8);
        let tb = type_bytes(tl, 8);
        if is_float(fl) && is_float(tl) {
            return self.inst(ast::pick(tl == T_F64, O_FPEXT, O_FPTRUNC), to, 0, v, VNONE, VNONE);
        }
        if is_int(fl) && is_int(tl) {
            let mut cur = v;
            let mut w = fb;
            if fb < tb {
                let op = ast::pick(fs, O_SEXT, O_ZEXT);
                while w < tb {
                    w *= 2;
                    cur = self.inst(op, vec_type(int_type(w), n), 0, cur, VNONE, VNONE);
                }
            } else {
                while w > tb {
                    w /= 2;
                    cur = self.inst(O_TRUNC, vec_type(int_type(w), n), 0, cur, VNONE, VNONE);
                }
            }
            return cur;
        }
        if is_int(fl) && is_float(tl) {
            if fb < 4 {
                let mut cur = v;
                let mut w = fb;
                let op = ast::pick(fs, O_SEXT, O_ZEXT);
                while w < 4 {
                    w *= 2;
                    cur = self.inst(op, vec_type(int_type(w), n), 0, cur, VNONE, VNONE);
                }
                return self.inst(O_SITOFP, to, 0, cur, VNONE, VNONE);
            }
            return self.inst(ast::pick(fs, O_SITOFP, O_UITOFP), to, 0, v, VNONE, VNONE);
        }
        let cv_aux: u16 = ast::pick(unchecked, CV_UNCHECKED, 0u16);
        let op = ast::pick(ts, O_FPTOSI, O_FPTOUI);
        if fl == T_F32 && tb == 8 {
            let ext = self.inst(O_FPEXT, vec_type(T_F64, n), 0, v, VNONE, VNONE);
            return self.inst(op, to, cv_aux, ext, VNONE, VNONE);
        }
        if tb >= 4 {
            return self.inst(op, to, cv_aux, v, VNONE, VNONE);
        }
        let it32 = vec_type(T_I32, n);
        let mut cur = self.inst(op, it32, cv_aux, v, VNONE, VNONE);
        if !unchecked {
            let bits = 8 * tb;
            let hi = ast::pick(ts, (1u64 << (bits - 1) as u64) - 1, (1u64 << bits as u64) - 1);
            let hc = self.iconst(T_I32, hi);
            let hv = self.inst(O_SPLAT, it32, 0, hc, VNONE, VNONE);
            let mt = mask_type(it32);
            if ts {
                let lo = 0u64.wrapping_sub(1u64 << (bits - 1) as u64);
                let lc = self.iconst(T_I32, lo);
                let lv = self.inst(O_SPLAT, it32, 0, lc, VNONE, VNONE);
                let ml = self.inst(O_VCMP, mt, C_SGT, cur, lv, VNONE);
                cur = self.inst(O_VSEL, it32, 0, ml, cur, lv);
            }
            let mh = self.inst(O_VCMP, mt, ast::pick(ts, C_SLT, C_ULT), cur, hv, VNONE);
            cur = self.inst(O_VSEL, it32, 0, mh, cur, hv);
        }
        let mut w: u32 = 4;
        while w > tb {
            w /= 2;
            cur = self.inst(O_TRUNC, vec_type(int_type(w), n), 0, cur, VNONE, VNONE);
        }
        return cur;
    }

    // Scalar `v` of type `from` (signed `fs`) as type `to` (signed `ts`).
    fn convert(self: &mut Self, v: Value, from: u8, to: u8, fs: bool, ts: bool, unchecked: bool) Value {
        if from == to {
            return v;
        }
        if is_float(from) && is_float(to) {
            return self.inst(ast::pick(to == T_F64, O_FPEXT, O_FPTRUNC), to, 0, v, VNONE, VNONE);
        }
        if is_float(from) {
            let it = ast::pick(to == T_PTR, self.ptr_int(), to);
            let r = self.inst(
                ast::pick(ts, O_FPTOSI, O_FPTOUI),
                it,
                ast::pick(unchecked, CV_UNCHECKED, 0),
                v,
                VNONE,
                VNONE,
            );
            return self.int_to(r, to, ts);
        }
        if is_float(to) {
            let mut x = v;
            if from == T_PTR {
                x = self.int_to(v, self.ptr_int(), false);
            }
            return self.inst(ast::pick(fs, O_SITOFP, O_UITOFP), to, 0, x, VNONE, VNONE);
        }
        return self.int_to(v, to, fs);
    }

    // `-x`, `!x`, `~x`: checked negation unless the build wraps.
    fn unary(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI) Value {
        let t = (rv.b as u8) as tt::TokenType;
        let mut x = self.operand(c, b, rv.a);
        if x == VNONE {
            return self.fail_v("unary-operand");
        }
        let at = Lower::op_ty(b, rv.a);
        let mut rm = b.module;
        let mut rt = at;
        let y = Lower::resolved(c, b.module, at, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_REFERENCE {
            let mut ei = TyI { cls: 0 };
            if !self.ty(c, rm, y.as_data.elem, &mut ei) {
                return VNONE;
            }
            x = self.load(ei.mty, x, 0, false);
        }
        let ty = self.vty(x);
        let mut tyy = Lower::resolved(c, b.module, rv.target, &mut rm, &mut rt);
        if tyy.kind == TypeKind::TYPE_MASK {
            // A mask's `!`: its lane bits flipped, the bits above them kept 0.
            let n = c.mg.arr_len(rm, &tyy) as u64;
            let ones = self.iconst(ty, ~0u64 >> 64 - n);
            return self.arith(O_XOR, x, ones);
        }
        let signed = Lower::signed(c, b.module, at);
        if t == tt::TokenType::Minus {
            if is_float(ty) || is_vec(ty) && is_float(lane_type(ty)) {
                return self.inst(O_FNEG, ty, 0, x, VNONE, VNONE);
            }
            if is_vec(ty) {
                let z = self.zero(ty);
                let nsw = (rv.pflags & irc::RVF_NSW) != 0;
                if !self.wrap && signed && !nsw {
                    let m = self.vop(
                        (irc::OP_SIMD + irc::SIMD_OVF_SUB as u32) as u16 | VOP_SIGNED,
                        mask_int(lanes(ty)),
                        [z, x],
                        VNONE,
                    );
                    self.lane_check(m, "attempt to negate with overflow");
                }
                return self.arith(O_SUB, z, x);
            }
            let z = self.zero(ty);
            let nsw = (rv.pflags & irc::RVF_NSW) != 0;
            if !self.wrap && signed && !nsw {
                let o = self.inst(O_SUBO, ty, OV_SIGNED, z, x, VNONE);
                self.check(VFLAG | o, "attempt to negate with overflow");
                return o;
            }
            return self.inst(O_SUB, ty, ast::pick(nsw, ARITH_NSW, 0u16), z, x, VNONE);
        }
        if t == tt::TokenType::Bang && !is_vec(ty) && Lower::builtin(c, b.module, at) == BuiltinType::BT_BOOL {
            let one = self.iconst(T_I8, 1);
            let r = self.arith(O_XOR, x, one);
            // A hint on the operand is the opposite hint on its negation.
            for q in 0..self.hints.len() {
                if (self.hints[q] >> 1) as u32 == x {
                    self.hints.push(r as u64 << 1 | (self.hints[q] ^ 1) & 1);
                    break;
                }
            }
            return r;
        }
        if t == tt::TokenType::Bang || t == tt::TokenType::Tilde {
            return self.inst(O_NOT, ty, 0, x, VNONE, VNONE);
        }
        let _ = tyy;
        tyy = y;
        let _ = tyy;
        let _ = ti;
        return self.fail_v("unary");
    }

    // Trap with `msg` when lane mask `m` has a bit set.
    fn lane_check(self: &mut Self, m: Value, msg: str) {
        self.lane_checks(m, msg, VNONE, "");
    }

    // Trap at the lowest lane set in lane mask `m0` or `m1` (VNONE: none): `lane <k>: ` and `msg0` when
    // `m0` holds that lane, else `msg1`, as C's `__sc_panic_lane` does.
    fn lane_checks(self: &mut Self, m0: Value, msg0: str, m1: Value, msg1: str) {
        let f = if m1 == VNONE {
            m0
        } else {
            self.arith(O_OR, m0, m1)
        };
        let z = self.zero(self.vty(f));
        let fail = self.icmp(C_NE, f, z);
        let next = self.br_cold(fail);
        if m1 == VNONE {
            self.lane_panic(msg0, f);
        } else {
            // The lowest failing lane's bit, and whether `m0` holds it.
            let neg = self.arith(O_SUB, z, f);
            let low = self.arith(O_AND, f, neg);
            let in0 = self.arith(O_AND, m0, low);
            let s = self.icmp(C_NE, in0, z);
            let p0 = self.cold_block();
            let p1 = self.cold_block();
            self.br(s, p0, p1);
            self.b.begin(p0);
            self.lane_panic(msg0, f);
            self.b.begin(p1);
            self.lane_panic(msg1, f);
        }
        self.b.begin(next);
    }

    // When `fail` is not 0, the call of the runtime's trap `name` with `args` (of types `tys`), which does
    // not return.
    fn trap_call(self: &mut Self, fail: Value, name: str, args: []Value, tys: []u32) {
        let next = self.br_cold(fail);
        let _ = self.call_sym(name, args, tys, T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        self.b.begin(next);
    }

    // A panic with `msg` here; the code after it is unreachable.
    fn panic_now(self: &mut Self, msg: str) {
        let pb = self.cold_block();
        let next = self.block();
        let ep = self.edge(pb, NONE, NONE);
        let en = self.edge(next, NONE, NONE);
        let yes = self.iconst(T_I8, 1);
        let _ = self.inst(O_BR, T_NONE, 0, yes, ep, en);
        self.b.begin(pb);
        let mid = self.b.ref_msg(self.pkg.add_message(msg));
        let _ = self.inst(O_PANIC, T_NONE, 0, mid, VNONE, VNONE);
        self.b.begin(next);
    }

    // A new block that holds only a failure path.
    fn cold_block(self: &mut Self) u32 {
        let k = self.block();
        self.b.blocks.index_mut(k as usize).flags = BLOCK_COLD;
        return k;
    }

    // Unconditional jump to block `dst` with no edge arguments.
    fn jmp(self: &mut Self, dst: u32) {
        let e = self.edge(dst, NONE, NONE);
        let _ = self.inst(O_JMP, T_NONE, 0, e, VNONE, VNONE);
    }

    // Conditional branch on `cond` to `yes` / `no` with no edge arguments.
    fn br(self: &mut Self, cond: Value, yes: u32, no: u32) {
        let ey = self.edge(yes, NONE, NONE);
        let en = self.edge(no, NONE, NONE);
        let _ = self.inst(O_BR, T_NONE, 0, cond, ey, en);
    }

    // Branch on `fail` to a fresh cold block (begun here) vs a fresh continuation block (returned).
    fn br_cold(self: &mut Self, fail: Value) u32 {
        let pb = self.cold_block();
        let next = self.block();
        self.br(fail, pb, next);
        self.b.begin(pb);
        return next;
    }

    // A panic with `msg` at the lowest lane set in mask `m`.
    fn lane_panic(self: &mut Self, msg: str, m: Value) {
        let mid = self.b.ref_msg(self.pkg.add_message(msg));
        let _ = self.inst(O_PANIC, T_NONE, 0, mid, m, VNONE);
    }

    // A vector operation `op` (an `irc::OP_*` code with VOP flags) on `args`, of result type `ty`;
    // `lanes` an index list in the pool or VNONE.
    fn vop(self: &mut Self, op: u16, ty: u8, args: []Value, lanes: u32) Value {
        let at = self.b.pool_list(args);
        return self.inst(O_VOP, ty, op, at, args.len() as u32, lanes);
    }

    // Vector `v` halved (`low_half`, `high_half`) down to `chunks` parts (a power of two), pushed on `out`
    // in lane order.
    fn halves(self: &mut Self, v: Value, chunks: u32, out: &mut Vector<Value>) {
        let lo = (irc::OP_SIMD + irc::SIMD_LOW_HALF as u32) as u16;
        let hi = (irc::OP_SIMD + irc::SIMD_HIGH_HALF as u32) as u16;
        let mut level = Vector::<Value>::new();
        let mut next = Vector::<Value>::new();
        level.push(v);
        // Each round doubles the parts: at most 6 rounds (64 lanes).
        while level.len() as u32 < chunks {
            next.truncate(0);
            for k in 0..level.len() {
                let x = level[k];
                let ht = vec_type(lane_type(self.vty(x)), lanes(self.vty(x)) / 2);
                next.push(self.vop(lo, ht, [x], VNONE));
                next.push(self.vop(hi, ht, [x], VNONE));
            }
            level.truncate(0);
            level.extend_copy(&next);
        }
        out.extend_copy(&level);
    }

    // The whole stores of `compress_chunks` in the current block, a step after the other: step j of `v`,
    // moved by the row of `tbl` its `cl` mask bits of `m` name, at `p` plus the lanes the steps before it
    // packed; then its lane count joins that offset: the bit count of its mask bits (`pop`), else byte r of
    // the count table `tcnt`, else (no shuffle, `ub` 0) the last byte of its row of `tbl`. A step's row and
    // count are made at its store: only the offset and the mask live from a step to the next, and the
    // steps' rows take no register at once. `ub`, `cb`, `cl`: the form (the bytes an index moves, a step's
    // bytes and lanes); `swz`: the byte shuffle's entry. The offset past the last step: the call's count.
    fn compress_steps(
        self: &mut Self,
        swz: str,
        v: Value,
        p: Value,
        m: Value,
        steps: u32,
        cl: u32,
        ub: u32,
        cb: u32,
        pop: bool,
        tbl: Value,
        tcnt: Value,
    ) Value {
        let vt = self.vty(v);
        let lt = lane_type(vt);
        let lb = type_bytes(lt, self.pkg.ptr_bytes);
        let it = int_type(self.pkg.ptr_bytes);
        let rw = cb / ub.max(1);
        let bt = vec_type(ast::pick(ub == 4, T_I32, T_I8), rw);
        let swizzle = (irc::OP_SIMD + irc::SIMD_SWIZZLE_ZERO as u32) as u16 | VOP_UNCHECKED;
        let sty: [u32; 2] = [bt as u32, bt as u32];
        let mut parts = Vector::<Value>::with_capacity(steps as usize);
        if ub != 0 {
            self.halves(v, steps, &mut parts);
        }
        let mut k = self.iconst(it, 0);
        for j in 0..steps {
            let sh = self.inst(O_LSHR, T_I64, 0, m, self.iconst(T_I64, j * cl), VNONE);
            let bits = self.arith(O_AND, sh, self.iconst(T_I64, (1u32 << cl) - 1));
            // An index has a pointer's width.
            let row = self.int_to(bits, it, false);
            let q = self.ptradd(p, k, lb, 0);
            if ub == 0 {
                for i in 0..cl {
                    let e = self.inst(O_VEXTRACT, lt, (j * cl + i) as u16, v, VNONE, VNONE);
                    if i == 0 {
                        self.store(e, q, 0, true);
                        continue;
                    }
                    let o = self.load(T_I8, self.ptradd(tbl, row, cl, i - 1), 0, true);
                    self.store(e, self.ptradd(q, self.int_to(o, it, false), lb, 0), 0, true);
                }
            } else {
                let x = self.inst(O_BITCAST, bt, 0, parts[j as usize], VNONE, VNONE);
                let ra = self.ptradd(tbl, row, rw, 0);
                let r = if ub == 4 {
                    let ix = self.load(vec_type(T_I8, rw), ra, 0, true);
                    let wx = self.inst(O_ZEXT, bt, 0, ix, VNONE, VNONE);
                    self.vop(swizzle, bt, [x, wx], VNONE)
                } else {
                    let ix = self.load(bt, ra, 0, true);
                    let sargs: [Value; 2] = [x, ix];
                    self.call_sym(swz, sargs[0..2], sty[0..2], sig_code(bt, false))
                };
                self.store(r, q, 0, true);
            }
            let pc = if pop {
                self.inst(O_POPCNT, T_I64, 0, bits, VNONE, VNONE)
            } else if ub != 0 {
                self.load(T_I8, self.ptradd(tcnt, row, 1, 0), 0, true)
            } else {
                self.load(T_I8, self.ptradd(tbl, row, cl, cl - 1), 0, true)
            };
            k = self.arith(O_ADD, k, self.int_to(pc, it, false));
        }
        return k;
    }

    // `compress_store(s, start, m, v)` (`args`, `s` by its address) by whole stores: every store stays
    // inside `s[start..start + n]` (`n` the vector's lanes), whose elements after the packed lanes the call
    // may leave with any value, so no store is masked and nothing reads the slice. By steps of 32, 16 or 8
    // bytes: a step's active lanes move to the front by one shuffle through a row of a read-only table by
    // the step's mask bits, and the whole step is stored at the running offset, which grows by the step's
    // lane count (a bit count where the processor has the instruction, else a second table's byte). A step
    // of 32 bytes, where the body's registers hold them, is 8 lanes of 4 bytes (a lane of 8, two) moved by
    // a row's byte indices widened (`swizzle_zero` unchecked: x86-64's VPERMD); one of 16 or 8 is bytes
    // moved by the `u8` `swizzle_zero` entry. Where nothing shuffles a step (x86-64 before SSSE3; a vector
    // below 8 bytes), lanes of 2 bytes or more go one by one in groups of at most 4: each lane is stored
    // past the group's active lanes before it, whose count is a byte of the group's table row, the last
    // byte the group's count.
    // The count the call returns: each arm makes its own and stores it in a place the join loads. The fast
    // arm's is the offset past its last step, which it has; the rare blocks' is the bit count of the mask,
    // which only they then pay for. Nothing but the mask lives across the branch, and each arm makes its
    // steps' rows (`compress_steps`): a count or a row made before it and read by a rare block stays in memory
    // on a processor with few registers (x86-64), and a WebAssembly engine makes it again in every block
    // that reads it, with the whole mask.
    // One test finds the room: `n` elements follow `start` (`start <u len - (n - 1)`, 0 for a shorter slice;
    // no count is then past the slice). Without them (the end of the slice, a rare block) the same stores
    // run when the lanes of a step follow the packed lanes in the slice (the count and a step's lanes are
    // at most `len - start`; a lane where the lanes go one by one): no store then ends past the slice.
    // There a step of 32 bytes goes as its halves, each the low 16 bytes of the step moved by the row of
    // the half's mask bits, so that 16 bytes after the packed lanes are enough. Else the bounds trap of a
    // count past the slice, then the lane loop (`vop` `code`), which stores exactly and checks nothing
    // (`VOP_UNCHECKED`). VNONE when the lanes do not make steps.
    fn compress_chunks(self: &mut Self, c: &mut cbe::CEmit, args: []Value, code: u16, rt: u8) Value {
        let vt = self.vty(args[3]);
        let lb = type_bytes(lane_type(vt), self.pkg.ptr_bytes);
        let n = lanes(vt);
        let cpu = self.pkg.cpu_of(&self.b);
        // A step's bytes, and the bytes an index of its shuffle moves: 4 (lanes), 1 (bytes), 0 (no shuffle).
        let mut cb: u32 = 32;
        let mut ub: u32 = ast::pick(cpu.vector >= 32 && lb >= 4 && n * lb >= 32, 4u32, 0u32);
        let mut swz = String::new();
        if ub == 0 {
            cb = ast::pick(n * lb >= 16, 16u32, 8u32);
            let mut byt = c.lir_entry(irc::SIMD_SWIZZLE_ZERO, BuiltinType::BT_U8, BuiltinType::BT_U8, cb, &mut swz);
            if !byt && cb == 16 {
                cb = 8;
                swz.clear();
                byt = c.lir_entry(irc::SIMD_SWIZZLE_ZERO, BuiltinType::BT_U8, BuiltinType::BT_U8, 8, &mut swz);
            }
            ub = byt as u32;
        }
        // No shuffle: the lanes go one by one (below), a group a step.
        let cl = ast::pick(ub != 0, cb / lb, n.min(4));
        if ub == 1 && (swz.len() == 0 || cl < 2 || cl > 8 || n % cl != 0) || ub == 0 && lb < 2 {
            return VNONE;
        }
        // Row r of the table. With a shuffle: the indices of the lanes of mask r in order, then the
        // others'. Without: byte i the count of mask r's lanes up to lane i.
        let rows = 1u32 << cl;
        let rw = ast::pick(ub != 0, cb / ub.max(1), cl);
        let mut tb = String::with_capacity((rows * rw) as usize);
        for r in 0..rows {
            if ub == 0 {
                for i in 0..cl {
                    tb.push_byte((r & (2u32 << i) - 1).count_ones() as u8);
                }
                continue;
            }
            for pass in 0..2u32 {
                for i in 0..cl {
                    if (r >> i & 1) == 1 - pass {
                        for j in 0..lb / ub {
                            tb.push_byte((i * (lb / ub) + j) as u8);
                        }
                    }
                }
            }
        }
        let it = int_type(self.pkg.ptr_bytes);
        let m = self.int_to(args[2], T_I64, false);
        let st = self.int_to(args[1], it, false);
        let ptr = self.load(T_PTR, args[0], 0, false);
        let len = self.load(it, args[0], self.pkg.ptr_bytes, false);
        let s = self.rodata(&mut tb);
        let ks = self.sym_of(s);
        let tbl = self.inst(O_SYMADDR, T_PTR, 0, ks, 0, VNONE);
        // A shuffled step's lane count: the bit count of its mask bits, else byte r of a second table.
        let pop = ub != 0 && (cpu.popcnt || cpu.cssc);
        let mut tcnt = VNONE;
        if ub != 0 && !pop {
            let mut tc = String::with_capacity(rows as usize);
            for r in 0..rows {
                tc.push_byte(r.count_ones() as u8);
            }
            let sc = self.rodata(&mut tc);
            let kc = self.sym_of(sc);
            tcnt = self.inst(O_SYMADDR, T_PTR, 0, kc, 0, VNONE);
        }
        // The count's place: the join loads it.
        let steps = n / cl;
        let cs = self.new_slot(TyI { cls: VC_SCALAR, mty: it, size: self.pkg.ptr_bytes, align: self.pkg.ptr_bytes });
        // `start + n <= len`, with no sum that could wrap.
        let n1 = self.iconst(it, n - 1);
        let big = self.icmp(C_UGT, len, n1);
        let lim = self.inst(O_SELECT, it, 0, big, self.arith(O_SUB, len, n1), self.iconst(it, 0));
        let fast = self.icmp(C_ULT, st, lim);
        // The end of the slice: its test, its stores, the lane loop. The byte shuffle's stores are the
        // fast path's block (a rare block saves registers around an entry's call); the others have their
        // own rare block, so that the fast path's block keeps one predecessor and its values their
        // registers.
        let nb = self.block();
        self.b.blocks.index_mut(nb as usize).flags = BLOCK_UNLIKELY;
        let fb = self.block();
        let hb = if ub == 1 {
            fb
        } else {
            let k = self.block();
            self.b.blocks.index_mut(k as usize).flags = BLOCK_UNLIKELY;
            k
        };
        let sb = self.block();
        self.b.blocks.index_mut(sb as usize).flags = BLOCK_UNLIKELY;
        let join = self.block();
        self.br(fast, fb, nb);
        self.b.begin(nb);
        let all = self.inst(O_POPCNT, T_I64, 0, m, VNONE, VNONE);
        let cnt = self.int_to(all, it, false);
        // The elements from `start` and one (0 for a start past the slice) are more than the count and a
        // tight step's lanes; a count at or past them is past the slice (below).
        let tl = ast::pick(ub == 4, cl / 2, ast::pick(ub == 0, 1u32, cl));
        let inside = self.icmp(C_UGE, len, st);
        let after = self.arith(O_SUB, len, st);
        let more = self.arith(O_ADD, after, self.iconst(it, 1));
        let room = self.inst(O_SELECT, it, 0, inside, more, self.iconst(it, 0));
        let need = self.arith(O_ADD, cnt, self.iconst(it, tl));
        let tight = self.icmp(C_ULT, need, room);
        self.br(tight, hb, sb);
        self.b.begin(fb);
        let p = self.ptradd(ptr, st, lb, 0);
        let fc = self.compress_steps(&swz, args[3], p, m, steps, cl, ub, cb, pop, tbl, tcnt);
        self.store(fc, cs, 0, false);
        self.jmp(join);
        if ub == 0 {
            self.b.begin(hb);
            let hp = self.ptradd(ptr, st, lb, 0);
            let _ = self.compress_steps(&swz, args[3], hp, m, steps, cl, ub, cb, pop, tbl, tcnt);
            self.store(cnt, cs, 0, false);
            self.jmp(join);
        }
        if ub == 4 {
            // Half h of step h / 2: the row of its mask bits at the half's place moves its active lanes
            // to the step's front.
            self.b.begin(hb);
            let hp = self.ptradd(ptr, st, lb, 0);
            let bt = vec_type(T_I32, rw);
            let swizzle = (irc::OP_SIMD + irc::SIMD_SWIZZLE_ZERO as u32) as u16 | VOP_UNCHECKED;
            let low = (irc::OP_SIMD + irc::SIMD_LOW_HALF as u32) as u16;
            let mut parts = Vector::<Value>::with_capacity(steps as usize);
            self.halves(args[3], steps, &mut parts);
            let mut hk = self.iconst(it, 0);
            for h in 0..2 * steps {
                let sh = self.inst(O_LSHR, T_I64, 0, m, self.iconst(T_I64, h * tl), VNONE);
                let bits = self.arith(O_AND, sh, self.iconst(T_I64, (1u32 << tl) - 1));
                let place = self.arith(O_SHL, bits, self.iconst(T_I64, (h & 1) * tl));
                let x = self.inst(O_BITCAST, bt, 0, parts[(h / 2) as usize], VNONE, VNONE);
                let ix = self.load(vec_type(T_I8, rw), self.ptradd(tbl, self.int_to(place, it, false), rw, 0), 0, true);
                let wx = self.inst(O_ZEXT, bt, 0, ix, VNONE, VNONE);
                let r = self.vop(swizzle, bt, [x, wx], VNONE);
                let half = self.vop(low, vec_type(T_I32, 4), [r], VNONE);
                self.store(half, self.ptradd(hp, hk, lb, 0), 0, true);
                if h + 1 == 2 * steps {
                    break;
                }
                let pc = if pop {
                    self.inst(O_POPCNT, T_I64, 0, bits, VNONE, VNONE)
                } else {
                    self.load(T_I8, self.ptradd(tcnt, self.int_to(bits, it, false), 1, 0), 0, true)
                };
                hk = self.arith(O_ADD, hk, self.int_to(pc, it, false));
            }
            self.store(cnt, cs, 0, false);
            self.jmp(join);
        }
        self.b.begin(sb);
        // `start > len` or `count > len - start`: the trap names the count, the start and the length.
        let pb = self.cold_block();
        let past = self.icmp(C_UGE, cnt, room);
        self.split(past, pb, true);
        let last = self.b.blocks.len() - 1;
        self.b.blocks.index_mut(last).flags = BLOCK_UNLIKELY;
        let _ = self.vop(code | VOP_UNCHECKED, rt, args, VNONE);
        self.store(cnt, cs, 0, false);
        self.jmp(join);
        self.b.begin(pb);
        let tys: [u32; 3] = [T_I64 as u32, T_I64 as u32, T_I64 as u32];
        let targs: [Value; 3] = [
            self.int_to(cnt, T_I64, false),
            self.int_to(st, T_I64, false),
            self.int_to(len, T_I64, false),
        ];
        let _ = self.call_sym("__sc_vec_bounds", targs[0..3], tys[0..3], T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        self.b.begin(join);
        let total = self.load(it, cs, 0, false);
        return self.int_to(total, rt, false);
    }

    // `gather(s, idx, m, fallback)` (`args`, `s` by its address; `code` the operation, of result type `rt`)
    // with one range test for all its lanes: the mask bits of the indices at or past the length and of the
    // active lanes. An index lane narrower than a length compares with the length capped at the lane's
    // greatest value, and counts for nothing under a length past that value, which no lane reaches. When a
    // bit is set, a failure block traps at the lowest such lane with its index and the length, as the
    // checked gather does (`__sc_lane_bounds`). Then the gather itself checks no lane
    // (`SIMD_GATHER_UNCHECKED`), and the optimizer loads the lanes of a constant mask (`lir::opt`
    // `gather_lanes`).
    fn gather_checked(self: &mut Self, args: []Value, code: u16, rt: u8) Value {
        let xt = self.vty(args[1]);
        let il = lane_type(xt);
        let pt = int_type(self.pkg.ptr_bytes);
        let mt = mask_int(lanes(xt));
        let len = self.load(pt, args[0], self.pkg.ptr_bytes, false);
        let mut lim = len;
        let mut m = self.int_to(args[2], mt, false);
        if type_bits(il, 8) < type_bits(pt, 8) {
            let top = self.iconst(pt, ~0u64 >> (64 - type_bits(il, 8)) as u64);
            let over = self.icmp(C_UGT, len, top);
            lim = self.inst(O_SELECT, pt, 0, over, top, len);
            m = self.inst(O_SELECT, mt, 0, over, self.zero(mt), m);
        }
        let lanes_lim = self.inst(O_SPLAT, xt, 0, self.int_to(lim, il, false), VNONE, VNONE);
        let past = self.vop((irc::OP_SIMD + irc::SIMD_CMP_GE as u32) as u16, mt, [args[1], lanes_lim], VNONE);
        let active = self.arith(O_AND, past, m);
        let fail = self.icmp(C_NE, active, self.zero(mt));
        let next = self.br_cold(fail);
        // The lowest failing lane and its index, read from the indices in a slot.
        let lane = self.inst(O_CTZ, T_I64, 0, self.int_to(active, T_I64, false), VNONE, VNONE);
        let s = self.b.slot(type_bytes(xt, self.pkg.ptr_bytes), log2(type_align(xt, self.pkg.ptr_bytes)) as u8);
        let sa = self.inst(O_SLOTADDR, T_PTR, 0, s, VNONE, VNONE);
        self.store(args[1], sa, 0, false);
        let at = self.ptradd(sa, self.int_to(lane, pt, false), type_bytes(il, 8), 0);
        let x = self.load(il, at, 0, false);
        let tys: [u32; 4] = [T_I64 as u32, T_I64 as u32, T_I64 as u32, T_I8 as u32];
        let ta: [Value; 4] = [lane, self.int_to(x, T_I64, false), self.int_to(len, T_I64, false), self.iconst(T_I8, 0)];
        let _ = self.call_sym("__sc_lane_bounds", ta[0..4], tys[0..4], T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        self.b.begin(next);
        let unchecked = (irc::OP_SIMD + irc::SIMD_GATHER_UNCHECKED as u32) as u16 | code & ~VOP_CODE;
        return self.vop(unchecked, rt, args, VNONE);
    }

    // Vectorized once-per-scatter bounds check mirroring `gather_checked`, then unchecked `SIMD_SCATTER`.
    fn scatter_checked(self: &mut Self, args: []Value, code: u16) Value {
        if (code & VOP_UNCHECKED) != 0 {
            return self.vop(code, T_NONE, args, VNONE);
        }
        let xt = self.vty(args[1]);
        let il = lane_type(xt);
        let pt = int_type(self.pkg.ptr_bytes);
        let mt = mask_int(lanes(xt));
        let len = self.load(pt, args[0], self.pkg.ptr_bytes, false);
        let mut lim = len;
        let mut m = self.int_to(args[2], mt, false);
        if type_bits(il, 8) < type_bits(pt, 8) {
            let top = self.iconst(pt, ~0u64 >> (64 - type_bits(il, 8)) as u64);
            let over = self.icmp(C_UGT, len, top);
            lim = self.inst(O_SELECT, pt, 0, over, top, len);
            m = self.inst(O_SELECT, mt, 0, over, self.zero(mt), m);
        }
        let lanes_lim = self.inst(O_SPLAT, xt, 0, self.int_to(lim, il, false), VNONE, VNONE);
        let past = self.vop((irc::OP_SIMD + irc::SIMD_CMP_GE as u32) as u16, mt, [args[1], lanes_lim], VNONE);
        let active = self.arith(O_AND, past, m);
        let fail = self.icmp(C_NE, active, self.zero(mt));
        let next = self.br_cold(fail);
        let lane = self.inst(O_CTZ, T_I64, 0, self.int_to(active, T_I64, false), VNONE, VNONE);
        let s = self.b.slot(type_bytes(xt, self.pkg.ptr_bytes), log2(type_align(xt, self.pkg.ptr_bytes)) as u8);
        let sa = self.inst(O_SLOTADDR, T_PTR, 0, s, VNONE, VNONE);
        self.store(args[1], sa, 0, false);
        let at = self.ptradd(sa, self.int_to(lane, pt, false), type_bytes(il, 8), 0);
        let x = self.load(il, at, 0, false);
        let tys: [u32; 4] = [T_I64 as u32, T_I64 as u32, T_I64 as u32, T_I8 as u32];
        let ta: [Value; 4] = [lane, self.int_to(x, T_I64, false), self.int_to(len, T_I64, false), self.iconst(T_I8, 0)];
        let _ = self.call_sym("__sc_lane_bounds", ta[0..4], tys[0..4], T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        self.b.begin(next);
        return self.vop(code | VOP_UNCHECKED, T_NONE, args, VNONE);
    }

    // The IEEE 754-2019 minimumNumber or maximumNumber (`code`: SIMD_MIN, SIMD_MAX) of float vectors `x` and
    // `y` of type `vt`, as the operations the target computes in registers (`Package.vminnum`); VNONE: none.
    // A NaN gives the other operand, two give `x` quieted (VOP_FIRST). The optimizer drops the quieting of
    // an operand it knows quiet and puts a number operand first (`lir::opt` `float_known`).
    fn min_num(self: &mut Self, code: u16, vt: u8, x: Value, y: Value) Value {
        let m = self.pkg.vminnum;
        if m == VMIN_EXACT {
            return self.vop(code, vt, [x, y], VNONE);
        }
        let c = code | VOP_NUM | VOP_FIRST;
        if m == VMIN_QUIET {
            // arm64: `fminnm` of the operands quieted (each one's `fmaxnm` with itself): a signaling NaN
            // would give a NaN.
            let mx = (irc::OP_SIMD + irc::SIMD_MAX as u32) as u16 | VOP_NUM;
            let qx = self.vop(mx, vt, [x, x], VNONE);
            let qy = self.vop(mx, vt, [y, y], VNONE);
            return self.vop(c, vt, [qx, qy], VNONE);
        }
        if m == VMIN_NUM {
            // x86-64: C's of `x` quieted (`x + -0.0`) and `y`, which gives the other operand for a NaN of
            // either kind.
            let (w, nw) = splat_words(&mut self.b, vt, 1u64 << (type_bits(lane_type(vt), 8) - 1) as u64);
            let zs = self.inst(O_WCONST, vt, 0, w, nw, VNONE);
            let qx = self.inst(O_FADD, vt, 0, x, zs, VNONE);
            return self.vop(c, vt, [qx, y], VNONE);
        }
        return VNONE;
    }

    // Lane-wise vector operation `ename` (an entry of `chunks` times fewer lanes, `chunks` a power of two)
    // over vector arguments `args`, of result type `rt`: each argument halved (`low_half`, `high_half`)
    // down to the entry's lanes, one call per chunk, and the results joined (`concat`) in lane order. The
    // splitting of wide vectors (`lir::wide`) makes the halves and joins parts of registers.
    fn split_entry(self: &mut Self, ename: &String, args: []Value, chunks: u32, rt: u8) Value {
        assert(chunks >= 2 && (chunks & chunks - 1) == 0, "split_entry: a power-of-two chunk count");
        let cat = (irc::OP_SIMD + irc::SIMD_CONCAT as u32) as u16;
        // Argument q's chunk j at q * chunks + j.
        let mut parts = Vector::<Value>::with_capacity(args.len() * chunks as usize);
        for q in 0..args.len() {
            self.halves(args[q], chunks, &mut parts);
        }
        let mut level = Vector::<Value>::new();
        let mut next = Vector::<Value>::new();
        let mut tys = Vector::<u32>::with_capacity(args.len());
        for q in 0..args.len() {
            tys.push(self.vty(parts[q * chunks as usize]));
        }
        let ct = vec_type(lane_type(rt), lanes(rt) / chunks);
        let cret = sig_code(ct, false);
        level.truncate(0);
        let mut one = Vector::<Value>::with_capacity(args.len());
        for j in 0..chunks as usize {
            one.truncate(0);
            for q in 0..args.len() {
                one.push(parts[q * chunks as usize + j]);
            }
            level.push(self.call_sym(ename.as_str(), one[0..one.len()], tys[0..tys.len()], cret));
        }
        while level.len() > 1 {
            next.truncate(0);
            for k in 0..level.len() / 2 {
                let x = level[2 * k];
                let wt = vec_type(lane_type(self.vty(x)), 2 * lanes(self.vty(x)));
                next.push(self.vop(cat, wt, [x, level[2 * k + 1]], VNONE));
            }
            level.truncate(0);
            level.extend_copy(&next);
        }
        return level[0];
    }

    // The operand `opid` of a binary operator as a value: a reference operand reads its referent.
    fn bin_operand(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        opid: u32,
        rm: &mut ModuleId,
        rt: &mut TypeId,
    ) Value {
        let t = Lower::op_ty(b, opid);
        let y = Lower::resolved(c, b.module, t, rm, rt);
        let v = self.operand(c, b, opid);
        if v == VNONE {
            return VNONE;
        }
        if y.kind == TypeKind::TYPE_REFERENCE {
            let em = *rm;
            let mut ei = TyI { cls: 0 };
            let _ = Lower::resolved(c, em, y.as_data.elem, rm, rt);
            if !self.ty(c, *rm, *rt, &mut ei) {
                return VNONE;
            }
            if ei.cls != VC_SCALAR {
                return v; // an aggregate referent stays addressed
            }
            return self.load(ei.mty, v, 0, false);
        }
        return v;
    }
}

extend Lower {
    // A binary operator: the language's meaning on integers (overflow, zero divisors, shift counts),
    // floats, pointers, `str`, vectors, and an aggregate's operator method.
    fn binary(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI) Value {
        let t = rv.c as tt::TokenType;
        let mut am = b.module;
        let mut at = TYPE_NONE;
        let ay = Lower::resolved(c, b.module, Lower::op_ty(b, rv.a), &mut am, &mut at);
        let aref = ay.kind == TypeKind::TYPE_REFERENCE;
        if aref {
            let _ = Lower::resolved(c, am, ay.as_data.elem, &mut am, &mut at);
        }
        let cmp = t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual || t == tt::TokenType::LessThan || t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThan || t == tt::TokenType::GreaterThanEqual;
        let mut ai = TyI { cls: 0 };
        if !self.ty(c, am, at, &mut ai) {
            return VNONE;
        }
        // A zero-sized struct's operator is its method too: `Z {} == Z {}` calls `Z::eq`.
        if (ai.cls == VC_MEM || ai.cls == VC_ZST) && c.op_dispatch_agg(am, at) && (cmp || t.op_method().len() != 0) {
            return self.agg_op(c, b, rv, am, at, aref, ti, VNONE);
        }
        let mut bm = b.module;
        let mut bt = TYPE_NONE;
        let mut x = self.bin_operand(c, b, rv.a, &mut am, &mut at);
        let mut y = self.bin_operand(c, b, rv.b, &mut bm, &mut bt);
        if x == VNONE || y == VNONE {
            return self.fail_v("binary-operand");
        }
        let tx = self.vty(x);
        if is_vec(tx) {
            return self.vec_binary(c, b, rv, x, y, ti, Lower::signed(c, am, at));
        }
        let ya = *Lower::ast(c, am).type_at(at);
        if ya.kind == TypeKind::TYPE_POINTER && (t == tt::TokenType::Plus || t == tt::TokenType::Minus) {
            return self.ptr_arith(c, am, ya, t, x, y, bm, bt, ti);
        }
        let sa = Lower::signed(c, am, at);
        let sb = Lower::signed(c, bm, bt);
        if cmp {
            // A comparison of a type parameter's values that are floats: their `Eq` and `Ord`, the total
            // order of the encodings (`total_key`).
            if irc::generic_cmp(&rv) && is_float(self.vty(x)) && self.vty(x) == self.vty(y) {
                let kx = self.total_key(x);
                let ky = self.total_key(y);
                return self.compare(t, kx, ky, false, false);
            }
            return self.compare(t, x, y, sa, sb);
        }
        let shift = t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift;
        if shift {
            return self.shift(c, b, rv, t, x, y, sa, sb);
        }
        // Every other operator computes at the result's type.
        let ct = ti.mty;
        if is_float(ct) {
            x = self.convert(x, self.vty(x), ct, sa, sa, false);
            y = self.convert(y, self.vty(y), ct, sb, sb, false);
            if t == tt::TokenType::Percent {
                let tys: []u32 = [ct as u32, ct as u32];
                let args: []Value = [x, y];
                return self.call_sym(ast::pick(ct == T_F32, "fmodf", "fmod"), args, tys, ct);
            }
            let op = switch t {
                Plus => O_FADD,
                Minus => O_FSUB,
                Star => O_FMUL,
                Slash => O_FDIV,
                _ => 0u8,
            };
            if op == 0 {
                return self.fail_v("float-operator");
            }
            // Constant operands fold (`eval::float_op`): a NaN made at run time takes the host's sign.
            if (x & (VPARAM | VFLAG)) == 0 && (y & (VPARAM | VFLAG)) == 0 && self.b.insts[x as usize].op == O_FCONST && self.b.insts[y as usize].op == O_FCONST {
                let xi = self.b.insts[x as usize];
                let yi = self.b.insts[y as usize];
                return self.fconst(
                    ct,
                    le::float_op(op, ct, xi.b as u64 << 32 | xi.a as u64, yi.b as u64 << 32 | yi.a as u64),
                );
            }
            let res = self.arith(op, x, y);
            if res != VNONE && (rv.pflags & 0x78) != 0 && float_like(self.vty(res)) {
                let af = (rv.pflags >> 3 & 0xF) as u16;
                let _ = self.inst(O_ASSUME, T_NONE, AK_FLOAT | af, res, VNONE, VNONE);
            }
            return res;
        }
        x = self.int_to(x, ct, sa);
        y = self.int_to(y, ct, sb);
        let rb = Lower::builtin(c, b.module, rv.target);
        let signed = ast::pick(rb != BuiltinType::BT_VOID, Lower::signed(c, b.module, rv.target), sa);
        let checked = rb != BuiltinType::BT_VOID && rb != BuiltinType::BT_BOOL && rb != BuiltinType::BT_CHAR;
        let proved = rv.item.module == irc::CHECK_PROVER;
        if t == tt::TokenType::Plus || t == tt::TokenType::Minus || t == tt::TokenType::Star {
            let op = ast::pick(t == tt::TokenType::Plus, O_ADD, ast::pick(t == tt::TokenType::Minus, O_SUB, O_MUL));
            let aflags = ast::pick((rv.pflags & irc::RVF_NUW) != 0, ARITH_NUW, 0u16) | ast::pick(
                (rv.pflags & irc::RVF_NSW) != 0,
                ARITH_NSW,
                0u16,
            );
            let no_ovf = proved || signed && (aflags & ARITH_NSW) != 0 || !signed && (aflags & ARITH_NUW) != 0;
            if checked && !self.wrap && !no_ovf {
                let oo = ast::pick(
                    t == tt::TokenType::Plus,
                    O_ADDO,
                    ast::pick(t == tt::TokenType::Minus, O_SUBO, O_MULO),
                );
                let o = self.inst(oo, ct, ast::pick(signed, OV_SIGNED, 0), x, y, VNONE);
                self.check(VFLAG | o, irc::lane_trap_msg(irc::RV_BINARY, t as u8, false));
                return o;
            }
            return self.inst(op, ct, aflags, x, y, VNONE);
        }
        if t == tt::TokenType::Slash || t == tt::TokenType::Percent {
            let div = t == tt::TokenType::Slash;
            let mut cv: i64 = 0;
            let known = proved || self.const_int(c, b, rv.b, &mut cv) && cv != 0 && !(signed && cv == -1);
            if !known && checked {
                let z = self.zero(ct);
                let f = self.icmp(C_EQ, y, z);
                self.check(f, irc::lane_trap_msg(irc::RV_BINARY, t as u8, false));
                if signed {
                    let bits = type_bits(ct, self.pkg.ptr_bytes);
                    let mn = self.iconst(ct, 1u64 << (bits - 1) as u64);
                    let m1 = self.iconst(ct, 0xFFFFFFFFFFFFFFFF);
                    let fx = self.icmp(C_EQ, x, mn);
                    let fy = self.icmp(C_EQ, y, m1);
                    let f2 = self.arith(O_AND, fx, fy);
                    self.check(f2, irc::lane_trap_msg(irc::RV_BINARY, t as u8, true));
                }
            }
            let op = if div {
                ast::pick(signed, O_SDIV, O_UDIV)
            } else {
                ast::pick(signed, O_SREM, O_UREM)
            };
            let df = ast::pick(div && (rv.pflags & irc::RVF_EXACT) != 0, DIV_EXACT, 0u16);
            return self.inst(op, ct, df, x, y, VNONE);
        }
        let op = switch t {
            Ampersand => O_AND,
            AmpersandAmpersand => O_AND,
            Pipe => O_OR,
            PipePipe => O_OR,
            Caret => O_XOR,
            _ => 0u8,
        };
        if op == 0 {
            return self.fail_v("operator");
        }
        return self.arith(op, x, y);
    }

    // The value of integer constant operand `opid` into `out`; false for another operand.
    const fn const_int(self: &Self, c: &cbe::CEmit, b: &irc::CoreBody, opid: u32, out: &mut i64) bool {
        let op = b.operand(opid);
        if op.kind != irc::OP_CONST {
            return false;
        }
        let k = b.constant(op.data);
        return k.kind == irc::CK_INT && k.int_value(Lower::const_src(c, b, &k), out);
    }

    // The total-order key of float `v` (the C runtime's `__sc_tkey_*`): its bits as an unsigned integer of
    // its width, every bit flipped for a negative value, the sign bit for another.
    fn total_key(self: &mut Self, v: Value) Value {
        let wide = self.vty(v) == T_F64;
        let it = ast::pick(wide, T_I64, T_I32);
        let w: u64 = ast::pick(wide, 64u64, 32u64);
        let u = self.inst(O_BITCAST, it, 0, v, VNONE, VNONE);
        let sh = self.iconst(it, w - 1);
        let neg = self.arith(O_ASHR, u, sh);
        let top = self.iconst(it, 1u64 << w - 1);
        let m = self.arith(O_OR, neg, top);
        return self.arith(O_XOR, u, m);
    }

    // A comparison of two scalars: at the wider integer type, signed when that one is.
    fn compare(self: &mut Self, t: tt::TokenType, x0: Value, y0: Value, sa: bool, sb: bool) Value {
        let mut x = x0;
        let mut y = y0;
        let tx = self.vty(x);
        let ty = self.vty(y);
        if is_float(tx) || is_float(ty) {
            let ft = ast::pick(tx == T_F64 || ty == T_F64, T_F64, T_F32);
            x = self.convert(x, tx, ft, sa, sa, false);
            y = self.convert(y, ty, ft, sb, sb, false);
            let cond = switch t {
                EqualEqual => C_OEQ,
                BangEqual => C_UNE,
                LessThan => C_OLT,
                LessThanEqual => C_OLE,
                GreaterThan => C_OGT,
                _ => C_OGE,
            };
            return self.inst(O_FCMP, T_I8, cond, x, y, VNONE);
        }
        let mut signed = sa && sb;
        if tx == T_PTR || ty == T_PTR {
            x = self.int_to(x, T_PTR, false);
            y = self.int_to(y, T_PTR, false);
            signed = false;
        } else if tx != ty {
            let pb = self.pkg.ptr_bytes;
            let wide = ast::pick(type_bits(tx, pb) >= type_bits(ty, pb), tx, ty);
            signed = ast::pick(type_bits(tx, pb) == type_bits(ty, pb), sa && sb, ast::pick(wide == tx, sa, sb));
            x = self.int_to(x, wide, sa);
            y = self.int_to(y, wide, sb);
        }
        let cond = switch t {
            EqualEqual => C_EQ,
            BangEqual => C_NE,
            LessThan => ast::pick(signed, C_SLT, C_ULT),
            LessThanEqual => ast::pick(signed, C_SLE, C_ULE),
            GreaterThan => ast::pick(signed, C_SGT, C_UGT),
            _ => ast::pick(signed, C_SGE, C_UGE),
        };
        return self.icmp(cond, x, y);
    }

    // `x << y`, `x >> y`: a count at or past the width traps in every build; the count converts to
    // the shifted type.
    fn shift(
        self: &mut Self,
        c: &cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        t: tt::TokenType,
        x: Value,
        y0: Value,
        sa: bool,
        sb: bool,
    ) Value {
        let tx = self.vty(x);
        let bits = type_bits(tx, self.pkg.ptr_bytes);
        let mut cv: i64 = 0;
        let known = rv.item.module == irc::CHECK_PROVER || self.const_int(c, b, rv.b, &mut cv) && cv >= 0 && cv < bits as i64;
        if !known {
            let c64 = self.int_to(y0, T_I64, sb);
            let lim = self.iconst(T_I64, bits);
            let f = self.icmp(C_UGE, c64, lim);
            self.check(
                f,
                ast::pick(
                    t == tt::TokenType::LeftShift,
                    "attempt to shift left with overflow",
                    "attempt to shift right with overflow",
                ),
            );
        }
        let y = self.int_to(y0, tx, false);
        if t == tt::TokenType::LeftShift {
            return self.arith(O_SHL, x, y);
        }
        return self.arith(ast::pick(sa, O_ASHR, O_LSHR), x, y);
    }

    // Pointer plus or minus an integer, or the distance between two pointers, in elements.
    fn ptr_arith(
        self: &mut Self,
        c: &mut cbe::CEmit,
        am: ModuleId,
        ya: Ty,
        t: tt::TokenType,
        x: Value,
        y: Value,
        bm: ModuleId,
        bt: TypeId,
        ti: TyI,
    ) Value {
        let mut ei = TyI { cls: 0 };
        if !self.ty(c, am, ya.as_data.elem, &mut ei) {
            return VNONE;
        }
        let yb = *Lower::ast(c, bm).type_at(bt);
        if yb.kind == TypeKind::TYPE_POINTER {
            if ei.size == 0 {
                let none: []Value = [];
                let nt: []u32 = [];
                let _ = self.call_sym("__sc_zst_ptrdiff", none, nt, T_NONE);
                return self.iconst(ti.mty, 0);
            }
            let pi = self.ptr_int();
            let xi = self.inst(O_PTRTOINT, pi, 0, x, VNONE, VNONE);
            let yi = self.inst(O_PTRTOINT, pi, 0, y, VNONE, VNONE);
            let d = self.arith(O_SUB, xi, yi);
            let sz = self.iconst(pi, ei.size);
            let q = self.arith(O_SDIV, d, sz);
            return self.int_to(q, ti.mty, true);
        }
        if ei.size == 0 {
            return x;
        }
        let mut ix = self.int_to(y, self.ptr_int(), Lower::signed(c, bm, bt));
        if t == tt::TokenType::Minus {
            let z = self.zero(self.ptr_int());
            ix = self.arith(O_SUB, z, ix);
        }
        return self.ptradd(x, ix, ei.size, 0);
    }

    // An operator on aggregates through the type's method: `eq` for `==` and `!=`, `cmp` for an
    // ordering, else the operator's (`add` for `+`). The result goes to `dst` when in memory.
    fn agg_op(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        am: ModuleId,
        at: TypeId,
        _aref: bool,
        ti: TyI,
        dst: Value,
    ) Value {
        let t = rv.c as tt::TokenType;
        let eq = t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual;
        let ord = !eq && (t == tt::TokenType::LessThan || t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThan || t == tt::TokenType::GreaterThanEqual);
        let mn = if eq {
            "eq"
        } else if ord {
            "cmp"
        } else {
            t.op_method()
        };
        let mut s = String::new();
        if !c.agg_op_sym(am, at, mn, &mut s) {
            return self.fail_v("agg-op-sym");
        }
        let mut args = [VNONE, VNONE];
        let mut tys = [T_PTR as u32, T_PTR as u32];
        for k in 0..2 {
            let opid = ast::pick(k == 0, rv.a, rv.b);
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let y = Lower::resolved(c, b.module, Lower::op_ty(b, opid), &mut rm, &mut rt);
            let mut oi = TyI { cls: 0 };
            if !self.ty(c, rm, rt, &mut oi) {
                return VNONE;
            }
            let isref = y.kind == TypeKind::TYPE_REFERENCE;
            let agg = y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE;
            // The left operand and an aggregate or compared right one by address; a scalar right
            // operand of an arithmetic operator by value.
            let v = if isref && (k == 0 || eq || ord || agg) {
                self.operand(c, b, opid)
            } else if k == 0 || eq || ord || agg {
                self.operand_addr(c, b, opid, oi)
            } else if isref {
                let p = self.operand(c, b, opid);
                let mut ei = TyI { cls: 0 };
                if !self.ty(c, rm, y.as_data.elem, &mut ei) {
                    return VNONE;
                }
                self.load(ei.mty, p, 0, false)
            } else {
                self.operand(c, b, opid)
            };
            if v == VNONE {
                return self.fail_v("agg-op-operand");
            }
            args[k] = v;
            tys[k] = self.vty(v);
        }
        if eq {
            let r = self.call_sym(&s, args, tys, T_I8 as u32 | SIG_BOOL);
            if t == tt::TokenType::EqualEqual {
                return r;
            }
            let one = self.iconst(T_I8, 1);
            return self.arith(O_XOR, r, one);
        }
        if ord {
            let r = self.call_sym(&s, args, tys, T_I32);
            let z = self.zero(T_I32);
            return self.compare(t, r, z, true, true);
        }
        if ti.cls == VC_SCALAR {
            return self.call_sym(&s, args, tys, ret_code(c, b.module, rv.target, ti.mty));
        }
        let lt = self.layout_of(c, b.module, rv.target, ti);
        let all: []Value = [args[0], args[1], dst];
        let atys: []u32 = [tys[0], tys[1], T_PTR as u32];
        let sg = self.b.signature(atys[0..2], 2, false, AGG | lt);
        let ap = self.b.pool_list(all);
        let k = self.sym(&s, SK_FUNC);
        let _ = self.inst(O_CALL, T_NONE, 3, k, sg, ap);
        return dst;
    }

    // A binary operator on vectors: lane by lane, with the scalar rules' traps per lane.
    fn vec_binary(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        x: Value,
        y: Value,
        ti: TyI,
        signed: bool,
    ) Value {
        let t = rv.c as tt::TokenType;
        let vt = self.vty(x);
        let flt = is_float(lane_type(vt));
        let sg = ast::pick(signed, VOP_SIGNED, 0);
        let mt = mask_int(lanes(vt));
        if t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual {
            let m = self.vop((irc::OP_SIMD + irc::SIMD_CMP_EQ as u32) as u16 | sg, mt, [x, y], VNONE);
            let all = self.iconst(mt, ~0u64 >> (64 - lanes(vt)) as u64);
            return self.icmp(ast::pick(t == tt::TokenType::EqualEqual, C_EQ, C_NE), m, all);
        }
        if t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift {
            let bits = type_bits(lane_type(vt), 8);
            let proved = rv.item.module == irc::CHECK_PROVER;
            if !is_vec(self.vty(y)) {
                if !proved {
                    let c64 = self.int_to(y, T_I64, false);
                    let lim = self.iconst(T_I64, bits);
                    let f = self.icmp(C_UGE, c64, lim);
                    // Every lane fails: the lowest is lane 0.
                    self.check(
                        f,
                        ast::pick(
                            t == tt::TokenType::LeftShift,
                            "lane 0: attempt to shift left with overflow",
                            "lane 0: attempt to shift right with overflow",
                        ),
                    );
                }
                let cnt = self.int_to(y, lane_type(vt), false);
                return self.vop(
                    ast::pick(t == tt::TokenType::LeftShift, irc::OP_SHL_SCALAR, irc::OP_SHR_SCALAR) as u16 | sg,
                    vt,
                    [x, cnt],
                    VNONE,
                );
            }
            if !proved {
                let lim = self.splat(vt, bits);
                let m = self.vop((irc::OP_SIMD + irc::SIMD_CMP_GE as u32) as u16, mt, [y, lim], VNONE);
                self.lane_check(
                    m,
                    ast::pick(
                        t == tt::TokenType::LeftShift,
                        "attempt to shift left with overflow",
                        "attempt to shift right with overflow",
                    ),
                );
            }
            return self.arith(ast::pick(t == tt::TokenType::LeftShift, O_SHL, ast::pick(signed, O_ASHR, O_LSHR)), x, y);
        }
        if flt {
            let op = switch t {
                Plus => O_FADD,
                Minus => O_FSUB,
                Star => O_FMUL,
                Slash => O_FDIV,
                _ => 0u8,
            };
            if op != 0 {
                return self.arith(op, x, y);
            }
            if t == tt::TokenType::Percent {
                return self.vop(irc::OP_REM as u16, vt, [x, y], VNONE);
            }
            return self.fail_v("vector-float-operator");
        }
        if t == tt::TokenType::Plus || t == tt::TokenType::Minus || t == tt::TokenType::Star {
            let safe = (rv.pflags & ast::pick(signed, irc::RVF_NSW, irc::RVF_NUW)) != 0;
            if !self.wrap && !safe {
                let code = ast::pick(
                    t == tt::TokenType::Plus,
                    irc::SIMD_OVF_ADD,
                    ast::pick(t == tt::TokenType::Minus, irc::SIMD_OVF_SUB, irc::SIMD_OVF_MUL),
                );
                let m = self.vop((irc::OP_SIMD + code as u32) as u16 | sg, mt, [x, y], VNONE);
                self.lane_check(m, irc::lane_trap_msg(irc::RV_BINARY, t as u8, false));
            }
            return self.arith(
                ast::pick(t == tt::TokenType::Plus, O_ADD, ast::pick(t == tt::TokenType::Minus, O_SUB, O_MUL)),
                x,
                y,
            );
        }
        if t == tt::TokenType::Slash || t == tt::TokenType::Percent {
            let div = t == tt::TokenType::Slash;
            if rv.item.module != irc::CHECK_PROVER {
                let z = self.zero(vt);
                let m = self.vop((irc::OP_SIMD + irc::SIMD_CMP_EQ as u32) as u16, mt, [y, z], VNONE);
                let zmsg = irc::lane_trap_msg(irc::RV_BINARY, t as u8, false);
                if signed {
                    // A zero divisor and MIN / -1: one trap, at the lowest lane of either.
                    let bits = type_bits(lane_type(vt), 8);
                    let mn = self.splat(vt, 1u64 << (bits - 1) as u64);
                    let m1 = self.splat(vt, 0xFFFFFFFFFFFFFFFF);
                    let fx = self.vop((irc::OP_SIMD + irc::SIMD_CMP_EQ as u32) as u16, mt, [x, mn], VNONE);
                    let fy = self.vop((irc::OP_SIMD + irc::SIMD_CMP_EQ as u32) as u16, mt, [y, m1], VNONE);
                    let f = self.arith(O_AND, fx, fy);
                    self.lane_checks(m, zmsg, f, irc::lane_trap_msg(irc::RV_BINARY, t as u8, true));
                } else {
                    self.lane_check(m, zmsg);
                }
            }
            let op = if div {
                ast::pick(signed, O_SDIV, O_UDIV)
            } else {
                ast::pick(signed, O_SREM, O_UREM)
            };
            return self.arith(op, x, y);
        }
        let op = switch t {
            Ampersand => O_AND,
            Pipe => O_OR,
            Caret => O_XOR,
            _ => 0u8,
        };
        if op == 0 {
            return self.fail_v("vector-operator");
        }
        let _ = ti;
        let _ = c;
        let _ = b;
        return self.arith(op, x, y);
    }

    // Vector type `vt` with every lane `v` (the lane's low bits).
    fn splat(self: &mut Self, vt: u8, v: u64) Value {
        let lb = type_bits(lane_type(vt), 8);
        let n = lanes(vt);
        let nw = (n * lb + 63) / 64;
        let w = self.b.words.len() as u32;
        self.b.words.resize_default(self.b.words.len() + nw as usize);
        let mut lv = v;
        if lb < 64 {
            lv &= (1u64 << lb as u64) - 1;
        }
        for k in 0..n {
            let bit = (k * lb) as u64;
            let at = (w as u64 + bit / 64) as usize;
            self.b.words[at] = self.b.words[at] | lv << bit % 64;
        }
        return self.inst(O_WCONST, vt, 0, w, nw, VNONE);
    }
}

extend Lower {
    // The zero of type `t` here (not shared through the entry block).
    fn zero_here(self: &mut Self, t: u8) Value {
        if is_vec(t) {
            return self.splat(t, 0);
        }
        if is_float(t) {
            return self.fconst(t, 0);
        }
        return self.iconst(t, 0);
    }

    // `len` of place `pid`: an array's or a vector's count, a view's or a container's length field.
    fn len(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32, ti: TyI) Value {
        let pl = b.place(pid);
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, pl.ty, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD {
            let n = c.mg.arr_len(rm, &y);
            if n < 0 {
                return self.fail_v("len-array");
            }
            return self.iconst(ti.mty, n as u64);
        }
        let nm = Lower::agg_name(c, rm, rt);
        let mut f = FIELD_NONE;
        if nm == "Array" {
            if !self.named_field(c, rm, rt, "data", &mut f) {
                return self.fail_v("len-array-field");
            }
            let mut fm = f.m;
            let mut ft = TYPE_NONE;
            let fy = Lower::resolved(c, f.m, f.t, &mut fm, &mut ft);
            return self.iconst(ti.mty, c.mg.arr_len(fm, &fy) as u64);
        }
        if nm != "Slice" && nm != "SliceMut" && nm != "Vector" && nm != "String" && nm != "str" {
            return self.fail_v("len");
        }
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, pid, &mut p) || p.kind != PR_MEM {
            return self.fail_v("len-place");
        }
        if !self.named_field(c, rm, rt, "len", &mut f) {
            return self.fail_v("len-field");
        }
        return self.load(ti.mty, p.addr, f.off, p.packed);
    }

    // The discriminant of the enum at place `pid` (behind its references).
    fn discriminant(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32, ti: TyI) Value {
        let pl = b.place(pid);
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, pid, &mut p) {
            return VNONE;
        }
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let mut y = Lower::resolved(c, b.module, pl.ty, &mut rm, &mut rt);
        let mut v = VNONE;
        let mut addr = p.addr;
        let mut val = p.kind != PR_MEM;
        let mut in_u = p.in_union;
        if val {
            v = self.read(c, p);
        }
        for _ in 0..4 {
            if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
                break;
            }
            addr = if val {
                v
            } else {
                self.load_tagged(T_PTR, addr, 0, false, self.tag_of(T_PTR, in_u))
            };
            val = false;
            in_u = false;
            y = Lower::resolved(c, rm, y.as_data.elem, &mut rm, &mut rt);
        }
        let mut ei = TyI { cls: 0 };
        if !self.ty(c, rm, rt, &mut ei) {
            return VNONE;
        }
        if ei.cls == VC_SCALAR {
            let x = if val {
                v
            } else {
                self.load_bounded(
                    ei.mty,
                    addr,
                    0,
                    false,
                    self.tag_of_type(c, ei.mty, rm, rt, in_u),
                    self.enum_bound(c, rm, rt),
                )
            };
            return self.int_to(x, ti.mty, Lower::signed(c, rm, rt));
        }
        let mut el = EnumL { ok: false };
        if val || !self.enum_of(c, rm, rt, &mut el) {
            return self.fail_v("discriminant");
        }
        if el.niche.kind != lay::NK_NONE {
            let mut ds: i64 = 0;
            let mut dn: i64 = 0;
            if !self.variant_value(c, el.vm, el.some, &mut ds) || !self.variant_value(c, el.vm, el.none, &mut dn) {
                return VNONE;
            }
            let set = self.niche_some(el.niche, addr);
            let vs = self.iconst(ti.mty, ds as u64);
            let vn = self.iconst(ti.mty, dn as u64);
            return self.inst(O_SELECT, ti.mty, 0, set, vs, vn);
        }
        let tag = self.load_bounded(
            el.tag,
            addr,
            0,
            false,
            self.tag_of_type(c, el.tag, rm, rt, in_u),
            self.enum_bound(c, rm, rt),
        );
        return self.int_to(tag, ti.mty, el.tag != T_I8);
    }

    // A compiler intrinsic of scalar result `ti`.
    fn intrinsic(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI) Value {
        let k = rv.c;
        if k == irc::IN_SIZEOF || k == irc::IN_ALIGNOF {
            let mut x = TyI { cls: 0 };
            if !self.ty(c, b.module, rv.b, &mut x) {
                return VNONE;
            }
            let v = if k == irc::IN_SIZEOF {
                x.size
            } else {
                ast::pick(x.align == 0, 1u32, x.align)
            };
            return self.iconst(ti.mty, v);
        }
        if k == irc::IN_TYPE_INFO {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let _ = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            let a = self.type_info(c, rm, rt);
            if a == VNONE {
                return VNONE;
            }
            return self.load(ti.mty, a, 0, false);
        }
        if k == irc::IN_TYPE_ID {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            if !c.mg.ground(b.module, rv.b, b.module, &mut rt) {
                let _ = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            }
            let tid = rnd::canon_type_id(Lower::p(c), rm, rt);
            return self.iconst(ti.mty, tid);
        }
        if k == irc::IN_SIMD_NATIVE_LANES {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let ry = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            let bt = if ry.kind == TypeKind::TYPE_BUILTIN {
                ry.builtin()
            } else {
                BuiltinType::BT_U32
            };
            let nl = cf::native_lanes(c.fs, Lower::p(c).simd_width, cf::simd_elem_bytes(bt, self.pkg.ptr_bytes));
            return self.iconst(ti.mty, nl);
        }
        if k == irc::IN_CUSTOM_ATTR || k == irc::IN_CUSTOM_ATTRS || k == irc::IN_ANNOTATED || k == irc::IN_ANNOTATED_FNS {
            let mode: u8 = if k == irc::IN_CUSTOM_ATTR {
                0
            } else if k == irc::IN_CUSTOM_ATTRS {
                1
            } else if k == irc::IN_ANNOTATED {
                2
            } else {
                3
            };
            let a = self.custom_attr(c, b.module, rv.item, rv.b, rv.target, mode);
            if a == VNONE {
                return VNONE;
            }
            return self.load(ti.mty, a, 0, false);
        }
        if k == irc::IN_DANGLING {
            return self.sentinel(c, b.module, rv.b);
        }
        if k == irc::IN_ZEROED {
            if c.mg.holds_box(b.module, rv.target, 0) {
                self.panic_now(cbe::ZEROED_BOX_MSG);
            }
            return self.zero_here(ti.mty);
        }
        if k == irc::IN_VOLATILE_LOAD || k == irc::IN_NT_LOAD || k == irc::IN_SIMD_LOAD_NT {
            let a = self.operand(c, b, b.oper_arg(rv.a as usize));
            if a == VNONE {
                return VNONE;
            }
            let al = log2(type_align(ti.mty, self.pkg.ptr_bytes)) as u16;
            let fl = ast::pick(k == irc::IN_VOLATILE_LOAD, MEM_VOLATILE, MEM_NONTEMPORAL);
            return self.inst(O_LOAD, ti.mty, al | fl, a, VNONE, 0);
        }
        if k == irc::IN_DECLASSIFY {
            let x = self.operand(c, b, b.oper_arg(rv.a as usize));
            if x == VNONE {
                return VNONE;
            }
            return self.inst(O_PUBLIC, ti.mty, 0, x, VNONE, VNONE);
        }
        if k == irc::IN_VA_ARG {
            let ap = self.place_addr_op(c, b, b.oper_arg(rv.a as usize));
            if ap == VNONE {
                return VNONE;
            }
            // A variadic argument arrives promoted: a float as a double, a narrow integer as an int.
            let mt = ti.mty;
            if mt == T_F32 {
                let d = self.inst(O_VAARG, T_F64, 0, ap, VNONE, VNONE);
                return self.inst(O_FPTRUNC, T_F32, 0, d, VNONE, VNONE);
            }
            if mt == T_I8 || mt == T_I16 {
                let d = self.inst(O_VAARG, T_I32, 0, ap, VNONE, VNONE);
                return self.inst(O_TRUNC, mt, 0, d, VNONE, VNONE);
            }
            return self.inst(O_VAARG, mt, 0, ap, VNONE, VNONE);
        }
        if k == irc::IN_DYN_TID || k == irc::IN_DYN_DATA {
            let opid = b.oper_arg(rv.a as usize);
            let fat = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * self.pkg.ptr_bytes, align: self.pkg.ptr_bytes };
            let fa = self.operand_addr(c, b, opid, fat);
            if fa == VNONE {
                return VNONE;
            }
            if k == irc::IN_DYN_DATA {
                return self.load(T_PTR, fa, 0, false);
            }
            // The table's `tid` names the erased type: equal to the queried type's spelling.
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let y = Lower::resolved(c, b.module, rv.target, &mut rm, &mut rt);
            if y.kind != TypeKind::TYPE_REFERENCE {
                return self.fail_v("dyn-tid");
            }
            let mut sp = String::new();
            if !c.mg.type_m(rm, y.as_data.elem, &mut sp) {
                return self.fail_v("dyn-tid");
            }
            let vt = self.load(T_PTR, fa, self.pkg.ptr_bytes, false);
            let tid = self.load(T_PTR, vt, self.pkg.ptr_bytes, false);
            let lit = self.cstr(&sp);
            let args: []Value = [tid, lit];
            let tys: []u32 = [T_PTR as u32, T_PTR as u32];
            let r = self.call_sym("strcmp", args, tys, T_I32);
            let z = self.zero(T_I32);
            return self.icmp(C_EQ, r, z);
        }
        let n = check_args(k);
        let mut v = [VNONE, VNONE, VNONE];
        // A chunk's bounds count as the C helper's 64-bit two's complement: a signed index sign-extends.
        let sg = k == irc::IN_CHUNK && Lower::signed(c, b.module, rv.target);
        for i in 0..n {
            let x = self.operand(c, b, b.oper_arg((rv.a + i) as usize));
            if x == VNONE {
                return self.fail_v("intrinsic-operand");
            }
            v[i as usize] = if k == irc::IN_LIKELY || k == irc::IN_UNLIKELY {
                x
            } else {
                self.int_to(x, self.ptr_int(), sg)
            };
        }
        if k == irc::IN_BOUNDS {
            let f = self.icmp(C_UGE, v[0], v[1]);
            if rv.item.node == irc::CHECK_LANES {
                // A vector's lane index: the trap names the index and the lane count (`u64` parameters).
                let tys: [u32; 2] = [T_I64 as u32, T_I64 as u32];
                let args: [Value; 2] = [self.int_to(v[0], T_I64, false), self.int_to(v[1], T_I64, false)];
                self.trap_call(f, "__sc_index_bounds", args[0..2], tys[0..2]);
            } else {
                self.check(f, "index out of bounds");
            }
            return self.int_to(v[0], ti.mty, false);
        }
        if k == irc::IN_BOUNDS_PROVEN || k == irc::IN_BOUNDS_GROUP_PROVEN {
            return self.int_to(v[0], ti.mty, false);
        }
        if k == irc::IN_GROUP_FITS {
            // `index <= len && width <= len - index`: the room is read only where it does not wrap.
            let f1 = self.icmp(C_ULE, v[0], v[1]);
            let room = self.arith(O_SUB, v[1], v[0]);
            let f2 = self.icmp(C_ULE, v[2], room);
            return self.arith(O_AND, f1, f2);
        }
        if k == irc::IN_BOUNDS_GROUP {
            // `index > len`, then `width > len - index` where it does not wrap: one branch each, to one
            // failure block.
            let f1 = self.icmp(C_UGT, v[0], v[1]);
            if rv.item.node == irc::CHECK_VEC {
                // A vector load or store: the trap names the lanes, the start and the length (`u64` parameters).
                let tys: [u32; 3] = [T_I64 as u32, T_I64 as u32, T_I64 as u32];
                let args: [Value; 3] = [
                    self.int_to(v[2], T_I64, false),
                    self.int_to(v[0], T_I64, false),
                    self.int_to(v[1], T_I64, false),
                ];
                let pb = self.cold_block();
                let b2 = self.block();
                self.br(f1, pb, b2);
                self.b.begin(pb);
                let _ = self.call_sym("__sc_vec_bounds", args[0..3], tys[0..3], T_NONE);
                let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
                self.b.begin(b2);
                let room = self.arith(O_SUB, v[1], v[0]);
                let f2 = self.icmp(C_UGT, v[2], room);
                let next = self.block();
                self.br(f2, pb, next);
                self.b.begin(next);
            } else {
                self.check(f1, "index out of bounds");
                let room = self.arith(O_SUB, v[1], v[0]);
                let f2 = self.icmp(C_UGT, v[2], room);
                self.check(f2, "index out of bounds");
            }
            return self.int_to(v[0], ti.mty, false);
        }
        if k == irc::IN_RANGE_BOUNDS {
            // One branch per bound, to one panic block.
            let f1 = self.icmp(C_UGT, v[0], v[1]);
            self.check(f1, "range out of bounds");
            let f2 = self.icmp(C_UGT, v[1], v[2]);
            self.check(f2, "range out of bounds");
            return self.int_to(v[1], ti.mty, false);
        }
        if k == irc::IN_RANGE_BOUNDS_PROVEN {
            return self.int_to(v[1], ti.mty, false);
        }
        if k == irc::IN_LIKELY || k == irc::IN_UNLIKELY {
            let is_likely = k == irc::IN_LIKELY;
            self.hints.push(v[0] as u64 << 1 | is_likely as u64);
            if self.branch_hints && !self.bh_skip {
                self.record_branch_hint(c, v[0], is_likely);
            }
            return v[0];
        }
        if k == irc::IN_RETURN_ADDRESS {
            if tgt::isa(Lower::p(c).arch).return_address {
                return self.inst(O_RETADDR, T_PTR, 0, VNONE, VNONE, VNONE);
            }
            return self.iconst(T_PTR, 0);
        }
        if k == irc::IN_CHUNK {
            // The chunk's end: the loop's end where no tick prints, else as far as the tick budget
            // left reaches, which the chunk's other iterations are charged. The budget is the count of
            // ticks before the counter next reaches 0: 1 to 2048.
            if self.spc == NONE {
                return self.int_to(v[1], ti.mty, false);
            }
            let i = self.int_to(v[0], T_I64, sg);
            let e = self.int_to(v[1], T_I64, sg);
            let d = self.arith(O_SUB, e, i);
            let cnt = self.read_var(self.spc, self.cur);
            let one32 = self.iconst(T_I32, 1);
            let sh = self.iconst(T_I32, TICK_SHIFT);
            let low = self.arith(O_LSHR, self.arith(O_SUB, cnt, self.iconst(T_I32, TICK_STEP)), sh);
            let bud = self.arith(O_ADD, low, one32);
            let b64 = self.int_to(bud, T_I64, true);
            let over = self.icmp(C_UGT, d, b64);
            let nn = self.inst(O_SELECT, T_I64, 0, over, b64, d);
            let one = self.iconst(T_I64, 1);
            let used = self.arith(O_SUB, nn, one);
            let u32v = self.int_to(used, T_I32, false);
            let left = self.arith(O_SUB, cnt, self.arith(O_SHL, u32v, sh));
            self.write_var(self.spc, left);
            let r = self.arith(O_ADD, i, nn);
            return self.int_to(r, ti.mty, false);
        }
        return self.fail_v("intrinsic");
    }

    // The address of the place of operand `opid` (a copy or a move).
    fn place_addr_op(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32) Value {
        let op = b.operand(opid);
        if op.kind == irc::OP_CONST {
            return self.fail_v("place-operand");
        }
        return self.place_addr(c, b, op.data);
    }

    // The address of read-only C string `s` and its terminating 0.
    fn cstr(self: &mut Self, s: str) Value {
        let mut bytes = String::from_str(s);
        let sy = self.rodata(&mut bytes);
        let k = self.sym_of(sy);
        return self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
    }

    // The address of a vector of type `vt` at element `start` of the slice view at `view`; pointer `view`
    // itself when `raw`.
    fn vaddr(self: &mut Self, view: Value, start: Value, vt: u8, raw: bool) Value {
        if raw {
            return view;
        }
        let p = self.load(T_PTR, view, 0, false);
        return self.ptradd(p, start, type_bytes(lane_type(vt), self.pkg.ptr_bytes), 0);
    }

    // A vector operation (`RV_SIMD`): its operands as values (a view or an array in memory by its
    // address), its index list in the pool. A store has no result; `dst` takes a memory result.
    fn simd(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI, dst: Value) Value {
        let mut args = Vector::<Value>::new();
        let mut signed = false;
        let mut mem_arg = false;
        let mut last_mem = false;
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            let t = Lower::op_ty(b, opid);
            let mut oi = TyI { cls: 0 };
            if !self.ty(c, b.module, t, &mut oi) {
                return VNONE;
            }
            if i == 0 {
                signed = Lower::signed(c, b.module, t);
            }
            mem_arg = mem_arg || oi.cls == VC_MEM;
            last_mem = oi.cls == VC_MEM;
            let v = if oi.cls == VC_MEM {
                self.operand_addr(c, b, opid, oi)
            } else {
                self.operand(c, b, opid)
            };
            if v == VNONE {
                return self.fail_v("simd-operand");
            }
            args.push(v);
        }
        if rv.b == 0 {
            signed = Lower::signed(c, b.module, rv.target);
        } else if rv.c == irc::SIMD_DOT4_ADD && rv.b == 3 {
            signed = Lower::signed(c, b.module, Lower::op_ty(b, b.oper_arg((rv.a + 1) as usize)));
        }
        let mut lanes = VNONE;
        if (rv.c == irc::SIMD_SWIZZLE || rv.c == irc::SIMD_SHUFFLE) && rv.item.node != irc::IR_NONE {
            let n = b.simd_aux[rv.item.node as usize];
            lanes = self.b.pool.len() as u32;
            self.b.pool.push(n);
            for k in 0..n {
                self.b.pool.push(irc::aux_lane(b, rv.item.node, k));
            }
        } else if rv.c == irc::SIMD_SWIZZLE || rv.c == irc::SIMD_SHUFFLE {
            return self.fail_v("simd-lanes");
        }
        // The second lane type: the result's, or for `cast_changed` its cast result operand's, or for `dot4_add` operand 2.
        let wt = if rv.c == irc::SIMD_CAST_CHANGED && rv.b > 1 {
            Lower::op_ty(b, b.oper_arg((rv.a + 1) as usize))
        } else if rv.c == irc::SIMD_DOT4_ADD && rv.b == 3 {
            Lower::op_ty(b, b.oper_arg((rv.a + 2) as usize))
        } else {
            rv.target
        };
        let dsg = wt != TYPE_NONE && Lower::signed(c, b.module, wt);
        let mut rv0 = rv;
        if rv0.c == irc::SIMD_APPROX_REDUCE_ADD {
            rv0.c = irc::SIMD_REDUCE_ADD_TREE;
        } else if rv0.c == irc::SIMD_APPROX_REDUCE_MUL {
            rv0.c = irc::SIMD_REDUCE_MUL_TREE;
        }
        if rv0.c == irc::SIMD_ABS && (rv0.pflags & irc::RVF_NSW) != 0 && is_vec(ti.mty) && !is_float(lane_type(ti.mty)) {
            rv0.c = irc::SIMD_WRAP_ABS;
        }
        if rv0.c == irc::SIMD_NARROW_CHECKED && (rv0.pflags & irc::RVF_NSW) != 0 && ti.cls == VC_SCALAR && !mem_arg && args.len() == 1 && is_vec(
            ti.mty,
        ) && is_vec(self.vty(args[0])) && type_bytes(self.vty(args[0]), 8) / type_bytes(lane_type(self.vty(args[0])), 8) == type_bytes(
            ti.mty,
            8,
        ) / type_bytes(lane_type(ti.mty), 8) {
            return self.vec_convert(args[0], self.vty(args[0]), ti.mty, signed, dsg, false);
        }
        let swz_unchk = rv0.c == irc::SIMD_SWIZZLE_ZERO && (rv0.pflags & irc::RVF_NSW) != 0;
        let code = irc::simd_op_code(rv0.c) as u16 | ast::pick(signed, VOP_SIGNED, 0) | ast::pick(dsg, VOP_DSIGNED, 0) | ast::pick(
            swz_unchk,
            VOP_UNCHECKED,
            0,
        );
        let rt = ast::pick(ti.cls == VC_SCALAR, ti.mty, T_NONE);
        if swz_unchk && ti.cls == VC_SCALAR && !mem_arg && args.len() == 2 && is_vec(ti.mty) && self.vty(args[0]) == ti.mty && (type_bytes(
            ti.mty,
            8,
        ) <= 16 && lane_type(ti.mty) == T_I8 || type_bytes(ti.mty, 8) == 32 && type_bytes(lane_type(ti.mty), 8) == 4) {
            return self.vop(code, ti.mty, args[0..2], VNONE);
        }
        // `std::simd::approx` truncation on non-Wasm: direct trap-free hardware conversion without
        // saturation clamps (`fcvtzs`/`fcvtzu`/`vcvttps2dq`). On Wasm32, fall through to try the
        // `relaxed-simd` entry first and otherwise emit trap-free `trunc_sat`.
        if rv0.c == irc::SIMD_APPROX_TRUNC && ti.cls == VC_SCALAR && !mem_arg && args.len() == 1 && is_vec(ti.mty) && is_vec(
            self.vty(args[0]),
        ) && tgt::isa(Lower::p(c).arch).fn_features {
            return self.vec_convert(args[0], self.vty(args[0]), ti.mty, true, dsg, true);
        }
        // A load or store of a whole vector (its bounds checked before): the slice's pointer, then a plain
        // access of no alignment, which the optimizer forwards and hoists like any other.
        let raw = rv.c == irc::SIMD_LOAD_RAW || rv.c == irc::SIMD_STORE_RAW;
        if (rv.c == irc::SIMD_LOAD || rv.c == irc::SIMD_LOAD_RAW) && ti.cls == VC_SCALAR && is_vec(ti.mty) {
            let st = ast::pick(raw, VNONE, args[args.len() - 1]);
            return self.load(ti.mty, self.vaddr(args[0], st, ti.mty, raw), 0, true);
        }
        if (rv.c == irc::SIMD_STORE || raw) && !last_mem {
            let v = args[args.len() - 1];
            let st = ast::pick(raw, VNONE, args[1]);
            let (a, o) = self.fold_addr(self.vaddr(args[0], st, self.vty(v), raw), 0);
            return self.inst(O_STORE, T_NONE, 0, a, v, o);
        }
        // An ordered float sum or product: each lane in order into one scalar chain, which the optimizer
        // sees through (a lane an insert set is the scalar inserted).
        let ord = rv.c == irc::SIMD_REDUCE_ADD_ORD || rv.c == irc::SIMD_REDUCE_MUL_ORD;
        if ord && ti.cls == VC_SCALAR && !mem_arg && args.len() == 1 && (ti.mty == T_F32 || ti.mty == T_F64) && self.vty(
            args[0],
        ) != T_NONE && is_vec(self.vty(args[0])) && lane_type(self.vty(args[0])) == ti.mty {
            let lt = ti.mty;
            let add = rv.c == irc::SIMD_REDUCE_ADD_ORD;
            let bits: u64 = if add {
                1u64 << (type_bits(lt, 8) - 1) as u64
            } else if lt == T_F32 {
                0x3F800000
            } else {
                0x3FF0000000000000
            };
            let mut acc = self.fconst(lt, bits);
            // `lanes` names the index list here: the lane count from the sizes.
            for k in 0..type_bytes(self.vty(args[0]), 8) / type_bytes(lt, 8) {
                let x = self.inst(O_VEXTRACT, lt, k as u16, args[0], VNONE, VNONE);
                acc = self.inst(ast::pick(add, O_FADD, O_FMUL), lt, 0, acc, x, VNONE);
            }
            return acc;
        }
        // An operation one backend entry computes whole calls it (`CEmit::lir_simd_entry`): its intrinsics
        // in place of the lane loop, which the inliner then splices; an entry of fewer lanes runs once per
        // chunk (`split_entry`).
        let mut ename = String::new();
        let mut chunks: u64 = 1;
        if ti.cls == VC_SCALAR && !mem_arg && c.lir_simd_entry(b, &rv0, &mut ename, &mut chunks) {
            // A float minimumNumber or maximumNumber: operations the optimizer reads, in place of an entry
            // of several instructions.
            let fl = is_vec(ti.mty) && is_float(lane_type(ti.mty));
            if (rv.c == irc::SIMD_MIN || rv.c == irc::SIMD_MAX) && fl && args.len() == 2 && !c.minmax_exact() {
                let r = self.min_num((irc::OP_SIMD + rv.c as u32) as u16, ti.mty, args[0], args[1]);
                if r != VNONE {
                    return r;
                }
            }
            // An integer vector minimum or maximum: direct `O_VOP` for lanes up to 4 bytes (single-op
            // SMIN/UMIN/PMIN* on every target), or `O_VCMP` + `O_VSEL` for 8-byte lanes (arm64 `cmgt`/`cmhi`
            // + `bsl`, x86-64 `pcmpgtq` + blend, wasm `i64x2.gt_s` + `bitselect`), which the optimizer CSEs
            // across paired min/max and the evaluator runs without FFI.
            if (rv.c == irc::SIMD_MIN || rv.c == irc::SIMD_MAX) && is_vec(ti.mty) && is_int(lane_type(ti.mty)) && args.len() == 2 && type_bytes(
                ti.mty,
                8,
            ) <= 32 && self.vty(args[0]) == ti.mty && self.vty(args[1]) == ti.mty {
                let lb = type_bytes(lane_type(ti.mty), 8);
                if lb <= 4 {
                    return self.vop(code, ti.mty, args[0..2], VNONE);
                }
                let cc = ast::pick(signed, C_SGT, C_UGT);
                let m = self.inst(O_VCMP, mask_type(ti.mty), cc, args[0], args[1], VNONE);
                let (t_arg, f_arg) = ast::pick(rv.c == irc::SIMD_MAX, (args[0], args[1]), (args[1], args[0]));
                return self.inst(O_VSEL, ti.mty, 0, m, t_arg, f_arg);
            }
            // Integer saturating add/sub and abs_diff: direct `O_VOP` when the target computes them in
            // registers (`vec_sat`, `vec_absd`), avoiding backend call and fixed-register overhead.
            if (rv.c == irc::SIMD_SAT_ADD || rv.c == irc::SIMD_SAT_SUB || rv.c == irc::SIMD_ABS_DIFF) && is_vec(ti.mty) && is_int(
                lane_type(ti.mty),
            ) && args.len() == 2 && type_bytes(ti.mty, 8) >= 16 && type_bytes(ti.mty, 8) <= 32 && self.vty(args[0]) == ti.mty && self.vty(
                args[1],
            ) == ti.mty {
                let lb = type_bytes(lane_type(ti.mty), 8);
                let mask = ast::pick(rv.c == irc::SIMD_ABS_DIFF, self.pkg.vec_absd, self.pkg.vec_sat);
                if lb <= 4 && (mask & lb as u8) != 0 {
                    return self.vop(code, ti.mty, args[0..2], VNONE);
                }
            }
            // A narrow result of a signed type comes back sign-extended, as the entry's own signature says.
            let ret = ret_code(c, b.module, rv.target, ti.mty);
            if chunks > 1 {
                return self.split_entry(&ename, args[0..args.len()], chunks as u32, ti.mty);
            }
            let mut tys = Vector::<u32>::with_capacity(args.len());
            for i in 0..args.len() {
                tys.push(self.vty(args[i]));
            }
            return self.call_sym(&ename, args[0..args.len()], tys[0..tys.len()], ret);
        }
        // Clean trap-free LIR fallbacks for `std::simd::approx` when no `@simd_impl` entry matched
        // (e.g. narrow vectors, `SC_SIMD_SCALAR=1`, or missing ISA feature).
        if rv0.c >= irc::SIMD_APPROX_MIN && rv0.c <= irc::SIMD_APPROX_SWIZZLE && ti.cls == VC_SCALAR && !mem_arg {
            if (rv0.c == irc::SIMD_APPROX_MIN || rv0.c == irc::SIMD_APPROX_MAX) && args.len() == 2 && is_vec(ti.mty) {
                let cc = ast::pick(rv0.c == irc::SIMD_APPROX_MIN, C_OLT, C_OGT);
                let m = self.inst(O_VCMP, mask_type(ti.mty), cc, args[0], args[1], VNONE);
                return self.inst(O_VSEL, ti.mty, 0, m, args[0], args[1]);
            }
            if (rv0.c == irc::SIMD_APPROX_MADD || rv0.c == irc::SIMD_APPROX_MSUB) && args.len() == 3 && is_vec(ti.mty) {
                let p = self.inst(O_FMUL, ti.mty, 0, args[0], args[1], VNONE);
                let op = ast::pick(rv0.c == irc::SIMD_APPROX_MADD, O_FADD, O_FSUB);
                return self.inst(op, ti.mty, 0, p, args[2], VNONE);
            }
            if (rv0.c == irc::SIMD_APPROX_RCP || rv0.c == irc::SIMD_APPROX_RCP_NR || rv0.c == irc::SIMD_APPROX_RSQRT || rv0.c == irc::SIMD_APPROX_RSQRT_NR) && args.len() == 1 && is_vec(
                ti.mty,
            ) {
                let lt = lane_type(ti.mty);
                let one_bits: u64 = ast::pick(lt == T_F32, 0x3F800000u64, 0x3FF0000000000000u64);
                let one = self.fconst(lt, one_bits);
                let vone = self.inst(O_SPLAT, ti.mty, 0, one, VNONE, VNONE);
                let denom = if rv0.c == irc::SIMD_APPROX_RSQRT || rv0.c == irc::SIMD_APPROX_RSQRT_NR {
                    self.inst(O_FSQRT, ti.mty, 0, args[0], VNONE, VNONE)
                } else {
                    args[0]
                };
                return self.inst(O_FDIV, ti.mty, 0, vone, denom, VNONE);
            }
            if rv0.c == irc::SIMD_APPROX_TRUNC && args.len() == 1 && is_vec(ti.mty) && is_vec(self.vty(args[0])) {
                // Wasm32 fallback: trap-free `trunc_sat`.
                return self.vec_convert(args[0], self.vty(args[0]), ti.mty, true, dsg, false);
            }
            if (rv0.c == irc::SIMD_APPROX_REDUCE_MIN || rv0.c == irc::SIMD_APPROX_REDUCE_MAX) && args.len() == 1 && (ti.mty == T_F32 || ti.mty == T_F64) && is_vec(
                self.vty(args[0]),
            ) {
                let lt = ti.mty;
                let n = type_bytes(self.vty(args[0]), 8) / type_bytes(lt, 8);
                let mut cur = Vector::<Value>::with_capacity(n as usize);
                for k in 0..n {
                    cur.push(self.inst(O_VEXTRACT, lt, k as u16, args[0], VNONE, VNONE));
                }
                let cc = ast::pick(rv0.c == irc::SIMD_APPROX_REDUCE_MIN, C_OLT, C_OGT);
                let mut h = n / 2;
                while h > 0 {
                    for k in 0..h {
                        let a = cur[k as usize];
                        let bv = cur[(k + h) as usize];
                        let cmp = self.inst(O_FCMP, T_I8, cc, a, bv, VNONE);
                        cur[k as usize] = self.inst(O_SELECT, lt, 0, cmp, a, bv);
                    }
                    h /= 2;
                }
                return cur[0];
            }
            if rv0.c == irc::SIMD_APPROX_SWIZZLE && args.len() == 2 && is_vec(ti.mty) && self.vty(args[0]) == ti.mty {
                let raw_ok = type_bytes(ti.mty, 8) <= 16 && lane_type(ti.mty) == T_I8 || type_bytes(ti.mty, 8) == 32 && type_bytes(
                    lane_type(ti.mty),
                    8,
                ) == 4;
                let scode = (irc::OP_SIMD + irc::SIMD_SWIZZLE_ZERO as u32) as u16 | ast::pick(signed, VOP_SIGNED, 0) | ast::pick(
                    dsg,
                    VOP_DSIGNED,
                    0,
                ) | ast::pick(raw_ok, VOP_UNCHECKED, 0);
                return self.vop(scode, ti.mty, args[0..2], VNONE);
            }
        }
        if rv.c == irc::SIMD_COMPRESS_STORE && ti.cls == VC_SCALAR {
            let r = self.compress_chunks(c, args[0..args.len()], code, rt);
            if r != VNONE {
                return r;
            }
        }
        if rv.c == irc::SIMD_GATHER && ti.cls == VC_SCALAR && is_vec(rt) && args.len() == 4 {
            return self.gather_checked(args[0..4], code, rt);
        }
        if rv.c == irc::SIMD_SCATTER && rt == T_NONE && args.len() == 4 {
            return self.scatter_checked(args[0..4], code);
        }
        if ti.cls == VC_MEM {
            args.push(dst);
        }
        // A `bitcast` between vectors of one size is the plain `bitcast` the optimizer and the backends read
        // through (a register stays one).
        if rv.c == irc::SIMD_BITCAST && args.len() == 1 && is_vec(rt) && is_vec(self.vty(args[0])) && type_bytes(
            self.vty(args[0]),
            8,
        ) == type_bytes(rt, 8) {
            return self.inst(O_BITCAST, rt, 0, args[0], VNONE, VNONE);
        }
        // A shuffle of two vectors of its own type that interleaves their low or their high halves is that
        // interleave (`vziplo`, `vziphi`), which each backend has as one instruction (x86-64's PUNPCKL and
        // PUNPCKH, arm64's ZIP1 and ZIP2).
        if rv.c == irc::SIMD_SHUFFLE && args.len() == 2 && is_vec(rt) && self.vty(args[0]) == rt && self.vty(args[1]) == rt {
            let z = zip_of(&self.b.pool, lanes, type_bytes(rt, 8) / type_bytes(lane_type(rt), 8));
            if z != 0 {
                return self.inst(z, rt, 0, args[0], args[1], VNONE);
            }
        }
        return self.vop(code, rt, args[0..args.len()], lanes);
    }
}

// `O_VZIPLO` when the index list at `pool[at]` (its length, then the indices) over two vectors of `n` lanes
// interleaves their low halves (lane 2k: k, lane 2k + 1: n + k), `O_VZIPHI` their high halves (n/2 + k
// and n + n/2 + k), else 0.
const fn zip_of(pool: &Vector<u32>, at: u32, n: u32) u8 {
    if pool[at as usize] != n || n < 2 || n % 2 != 0 {
        return 0;
    }
    let mut lo = true;
    let mut hi = true;
    for k in 0..n / 2 {
        let x = pool[(at + 1 + 2 * k) as usize];
        let y = pool[(at + 2 + 2 * k) as usize];
        lo = lo && x == k && y == n + k;
        hi = hi && x == n / 2 + k && y == n + n / 2 + k;
    }
    return ast::pick(lo, O_VZIPLO, ast::pick(hi, O_VZIPHI, 0u8));
}

// The operand count of check intrinsic `k`, and of the one-operand hints.
const fn check_args(k: u8) u32 {
    if k == irc::IN_LIKELY || k == irc::IN_UNLIKELY {
        return 1;
    }
    if k == irc::IN_BOUNDS || k == irc::IN_BOUNDS_PROVEN || k == irc::IN_CHUNK {
        return 2;
    }
    return ast::pick(irc::is_check(k) || k == irc::IN_GROUP_FITS, 3, 0);
}

extend Lower {
    // ---- Memory rvalues ----

    // Rvalue `rid` of memory type `ti`, built at `dst`.
    fn rvalue_into(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rid: u32,
        dst: Value,
        ti: TyI,
        place_ty: TypeId,
    ) bool {
        let rv = b.rvalue(rid);
        if rv.kind == irc::RV_USE {
            if rv.target != TYPE_NONE && self.arr_view(c, b, rv.a, rv.target, dst) {
                return true;
            }
            if self.err.len() != 0 {
                return false;
            }
            return self.operand_into(c, b, rv.a, dst, ti);
        }
        if rv.kind == irc::RV_AGGREGATE {
            return self.aggregate(c, b, rv, dst, ti, place_ty);
        }
        if rv.kind == irc::RV_REPEAT {
            return self.repeat(c, b, rv, dst, place_ty);
        }
        if rv.kind == irc::RV_SLICE {
            return self.slice(c, b, rv, dst, place_ty);
        }
        if rv.kind == irc::RV_CLOSURE {
            return self.closure_env(c, b, rv, dst);
        }
        if rv.kind == irc::RV_DYN {
            return self.dyn_value(c, b, rv, dst);
        }
        if rv.kind == irc::RV_CAST && rv.b == irc::CAST_COERCE_FROM {
            return self.coerce(c, b, rv, dst, ti) != VNONE || self.err.len() == 0;
        }
        if rv.kind == irc::RV_CAST && rv.b != irc::CAST_SIMD_ARRAY {
            // C casts an aggregate only to its own type: a copy.
            return self.operand_into(c, b, rv.a, dst, ti);
        }
        if rv.kind == irc::RV_CAST && rv.b == irc::CAST_SIMD_ARRAY {
            // A vector to its array: the same bytes, aligned as the array.
            let v = self.operand(c, b, rv.a);
            if v == VNONE {
                return self.fail("simd-array");
            }
            let _ = self.inst(O_STORE, T_NONE, log2(ti.align) as u16, dst, v, 0);
            return true;
        }
        if rv.kind == irc::RV_BINARY {
            let mut am = b.module;
            let mut at = TYPE_NONE;
            let ay = Lower::resolved(c, b.module, Lower::op_ty(b, rv.a), &mut am, &mut at);
            let aref = ay.kind == TypeKind::TYPE_REFERENCE;
            if aref {
                let _ = Lower::resolved(c, am, ay.as_data.elem, &mut am, &mut at);
            }
            return self.agg_op(c, b, rv, am, at, aref, ti, dst) != VNONE;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_ZEROED {
            if c.mg.holds_box(b.module, rv.target, 0) {
                // A value that holds a Box has no all-zero form: the instance panics.
                self.panic_now(cbe::ZEROED_BOX_MSG);
            }
            self.memset0(dst, ti.size);
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_SIMD_LOAD_INTERLEAVED {
            return self.simd_interleaved(c, b, rv, dst, true);
        }
        if rv.kind == irc::RV_INTRINSIC && (rv.c == irc::IN_VOLATILE_LOAD || rv.c == irc::IN_NT_LOAD || rv.c == irc::IN_SIMD_LOAD_NT) {
            let a = self.operand(c, b, b.oper_arg(rv.a as usize));
            if a == VNONE {
                return false;
            }
            if rv.c == irc::IN_VOLATILE_LOAD {
                self.volatile_copy(dst, a, ti, true);
            } else if ti.size >= 16 && (ti.size & 15) == 0 && ti.align >= 16 {
                let vt = vec_type(T_I64, 2);
                let mut off: u32 = 0;
                while off < ti.size {
                    let v = self.inst(O_LOAD, vt, 4 | MEM_NONTEMPORAL, a, VNONE, off);
                    let _ = self.inst(O_STORE, T_NONE, 4, dst, v, off);
                    off += 16;
                }
            } else {
                self.memcpy(dst, a, ti.size);
            }
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_TYPE_NAME {
            // The instance's spelling, as a `str` constant.
            if rv.b == TYPE_NONE {
                return self.fail("type-name");
            }
            // Grounded through the instance's bindings: `Self` of `W<T>` spells `W<u32>`.
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            if !c.mg.ground(b.module, rv.b, b.module, &mut rt) {
                let _ = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            }
            let mut nm = String::new();
            rnd::render_qualified_name(Lower::p(c), Lower::p(c).module_ast_const(rm), rt, &mut nm);
            let n = self.iconst(self.ptr_int(), nm.len() as u64);
            let s = self.cstr(&nm);
            self.store(s, dst, 0, false);
            self.store(n, dst, self.pkg.ptr_bytes, false);
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_TYPE_INFO {
            // The descriptor's value.
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let _ = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            let a = self.type_info(c, rm, rt);
            if a == VNONE {
                return false;
            }
            self.memcpy(dst, a, ti.size);
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && (rv.c == irc::IN_CUSTOM_ATTR || rv.c == irc::IN_CUSTOM_ATTRS || rv.c == irc::IN_ANNOTATED || rv.c == irc::IN_ANNOTATED_FNS) {
            let mode: u8 = if rv.c == irc::IN_CUSTOM_ATTR {
                0
            } else if rv.c == irc::IN_CUSTOM_ATTRS {
                1
            } else if rv.c == irc::IN_ANNOTATED {
                2
            } else {
                3
            };
            let a = self.custom_attr(c, b.module, rv.item, rv.b, rv.target, mode);
            if a == VNONE {
                return false;
            }
            self.memcpy(dst, a, ti.size);
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_VA_ARG {
            let ap = self.place_addr_op(c, b, b.oper_arg(rv.a as usize));
            if ap == VNONE {
                return false;
            }
            return self.va_arg_into(c, b, ap, dst, ti, place_ty);
        }
        if rv.kind == irc::RV_SIMD {
            return self.simd(c, b, rv, ti, dst) != VNONE || self.err.len() == 0;
        }
        return self.fail("rvalue-memory");
    }

    // Align pointer `p` up to power-of-two byte boundary `a`.
    fn align_ptr(self: &mut Self, p: Value, a: u32) Value {
        if a <= 1 {
            return p;
        }
        let pi = self.ptr_int();
        let x = self.inst(O_PTRTOINT, pi, 0, p, VNONE, VNONE);
        let add_c = self.iconst(pi, a - 1);
        let sum = self.inst(O_ADD, pi, 0, x, add_c, VNONE);
        let mask_c = self.iconst(pi, ~((a - 1) as u64));
        let al = self.inst(O_AND, pi, 0, sum, mask_c, VNONE);
        return self.inst(O_INTTOPTR, T_PTR, 0, al, VNONE, VNONE);
    }

    // Whether leaf list `lf` (pairs of `(offset, mty)`) of aggregate size `sz` is an AAPCS64 HFA/HVA
    // (1..4 contiguous uniform f32/f64 or 8/16-byte vector leaves filling `sz`): returns `(count, elem_bytes)`.
    const fn va_hfa(self: &Self, lf: &Vector<(u32, u8)>, sz: u32) (u32, u32) {
        let nl = lf.len() as u32;
        if nl == 0 || nl > 4 {
            return (0, 0);
        }
        let t0 = lf[0].1;
        let eb = type_bytes(t0, self.pkg.ptr_bytes);
        if !(t0 == T_F32 || t0 == T_F64 || is_vec(t0) && (eb == 8 || eb == 16)) {
            return (0, 0);
        }
        if nl * eb != sz {
            return (0, 0);
        }
        for k in 0..nl {
            if lf[k as usize].0 != k * eb || lf[k as usize].1 != t0 {
                return (0, 0);
            }
        }
        return (nl, eb);
    }

    // Lower `va_arg(ap, T)` for memory-represented types (`i128`, `u128`, and aggregate structs) into `dst`.
    fn va_arg_into(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        ap: Value,
        dst: Value,
        ti: TyI,
        place_ty: TypeId,
    ) bool {
        if ti.cls == VC_ZST || ti.size == 0 {
            return true;
        }
        let mut rm = b.module;
        let mut rt = place_ty;
        let _ = Lower::resolved(c, b.module, place_ty, &mut rm, &mut rt);
        if ti.size == 16 && self.int128(c, rm, rt) {
            let v = self.inst(O_VAARG, T_I128, 0, ap, VNONE, VNONE);
            let _ = self.inst(O_STORE, T_NONE, log2(ti.align.min(16)) as u16, dst, v, 0);
            return true;
        }
        let cc = tgt::callconv_of(Lower::p(c).build_target, Lower::p(c).arch).name;
        let al = ti.align;
        let mut lf = Vector::<(u32, u8)>::new();
        if !self.leaves(c, rm, rt, 0, &mut lf, 0) {
            return self.fail("va-arg-leaves");
        }
        let nl = lf.len() as u32;
        if cc == "win64" {
            if ti.size == 1 || ti.size == 2 || ti.size == 4 || ti.size == 8 {
                let p = self.load(T_PTR, ap, 0, false);
                let nxt = self.ptradd(p, VNONE, 0, 8);
                self.store(nxt, ap, 0, false);
                self.memcpy(dst, p, ti.size);
                return true;
            }
            let src = self.inst(O_VAARG, T_PTR, 0, ap, VNONE, VNONE);
            self.memcpy(dst, src, ti.size);
            return true;
        }
        if cc == "wasm-c" {
            if nl == 1 {
                let a = al.max(4);
                let step = ti.size + 3 & ~3u32;
                let p0 = self.load(T_PTR, ap, 0, false);
                let p = if a > 4 {
                    self.align_ptr(p0, a)
                } else {
                    p0
                };
                let nxt = self.ptradd(p, VNONE, 0, step);
                self.store(nxt, ap, 0, false);
                self.memcpy(dst, p, ti.size);
                return true;
            }
            let src = self.inst(O_VAARG, T_PTR, 0, ap, VNONE, VNONE);
            self.memcpy(dst, src, ti.size);
            return true;
        }
        if cc == "apple-aapcs64" || cc == "win-aapcs64" {
            let (hfa_n, _) = self.va_hfa(&lf, ti.size);
            if ti.size > 16 && hfa_n == 0 {
                let src = self.inst(O_VAARG, T_PTR, 0, ap, VNONE, VNONE);
                self.memcpy(dst, src, ti.size);
                return true;
            }
            let a = al.max(8);
            let step = ti.size + 7 & ~7u32;
            let p0 = self.load(T_PTR, ap, 0, false);
            let p = if a > 8 {
                self.align_ptr(p0, a)
            } else {
                p0
            };
            let nxt = self.ptradd(p, VNONE, 0, step);
            self.store(nxt, ap, 0, false);
            self.memcpy(dst, p, ti.size);
            return true;
        }
        if cc == "sysv" {
            // System V AMD64: va_list = { gp_offset: u32 @0, fp_offset: u32 @4, overflow_arg_area: ptr @8, reg_save_area: ptr @16 }.
            let step = ti.size + 7 & ~7u32;
            let a = al.max(8);
            let mut reg_ok = ti.size <= 16 && nl > 0;
            let mut eb_any: [bool; 2] = [false; 2];
            let mut eb_gp: [bool; 2] = [false; 2];
            if reg_ok {
                for k in 0..nl {
                    let off = lf[k as usize].0;
                    let mt = lf[k as usize].1;
                    let mb = type_bytes(mt, self.pkg.ptr_bytes);
                    let ma = type_align(mt, self.pkg.ptr_bytes);
                    if ma > 1 && (off & ma - 1) != 0 || off + mb > 16 {
                        reg_ok = false;
                        break;
                    }
                    let e0 = (off / 8) as usize;
                    let e1 = ((off + mb - 1) / 8) as usize;
                    for eb in e0..e1 + 1 {
                        eb_any[eb] = true;
                        if mt != T_F32 && mt != T_F64 {
                            eb_gp[eb] = true;
                        }
                    }
                }
            }
            if !reg_ok {
                let p0 = self.load(T_PTR, ap, 8, false);
                let p = if a > 8 {
                    self.align_ptr(p0, a)
                } else {
                    p0
                };
                let nxt = self.ptradd(p, VNONE, 0, step);
                self.store(nxt, ap, 8, false);
                self.memcpy(dst, p, ti.size);
                return true;
            }
            let n_eb: usize = if ti.size > 8 {
                2
            } else {
                1
            };
            let mut ngp: u32 = 0;
            let mut nfp: u32 = 0;
            for eb in 0..n_eb {
                if eb_any[eb] && !eb_gp[eb] {
                    nfp += 1;
                } else {
                    ngp += 1;
                }
            }
            let mut cond = self.iconst(T_I8, 1);
            let mut gp = VNONE;
            let mut fp = VNONE;
            if ngp > 0 {
                gp = self.load(T_I32, ap, 0, false);
                let lim = self.iconst(T_I32, 48 - ngp * 8);
                cond = self.icmp(C_ULE, gp, lim);
            }
            if nfp > 0 {
                fp = self.load(T_I32, ap, 4, false);
                let lim = self.iconst(T_I32, 176 - nfp * 16);
                let fc = self.icmp(C_ULE, fp, lim);
                cond = if ngp > 0 {
                    self.inst(O_AND, T_I8, 0, cond, fc, VNONE)
                } else {
                    fc
                };
            }
            let reg_b = self.block();
            let ovf_b = self.block();
            let done_b = self.block();
            let er = self.edge(reg_b, NONE, NONE);
            let eo = self.edge(ovf_b, NONE, NONE);
            let _ = self.inst(O_BR, T_NONE, 0, cond, er, eo);
            self.b.begin(reg_b);
            let rsa = self.load(T_PTR, ap, 16, false);
            let mut cur_gp = gp;
            let mut cur_fp = fp;
            let c8 = self.iconst(T_I32, 8);
            let c16 = self.iconst(T_I32, 16);
            for eb in 0..n_eb {
                let copy_sz = (ti.size - eb as u32 * 8).min(8);
                let d_eb = if eb == 0 {
                    dst
                } else {
                    self.ptradd(dst, VNONE, 0, 8)
                };
                if eb_any[eb] && !eb_gp[eb] {
                    let off64 = self.inst(O_ZEXT, T_I64, 0, cur_fp, VNONE, VNONE);
                    let src = self.ptradd(rsa, off64, 1, 0);
                    self.memcpy(d_eb, src, copy_sz);
                    cur_fp = self.inst(O_ADD, T_I32, 0, cur_fp, c16, VNONE);
                } else {
                    let off64 = self.inst(O_ZEXT, T_I64, 0, cur_gp, VNONE, VNONE);
                    let src = self.ptradd(rsa, off64, 1, 0);
                    self.memcpy(d_eb, src, copy_sz);
                    cur_gp = self.inst(O_ADD, T_I32, 0, cur_gp, c8, VNONE);
                }
            }
            if ngp > 0 {
                self.store(cur_gp, ap, 0, false);
            }
            if nfp > 0 {
                self.store(cur_fp, ap, 4, false);
            }
            let ed1 = self.edge(done_b, NONE, NONE);
            let _ = self.inst(O_JMP, T_NONE, 0, ed1, VNONE, VNONE);
            self.b.begin(ovf_b);
            let p0 = self.load(T_PTR, ap, 8, false);
            let p = if a > 8 {
                self.align_ptr(p0, a)
            } else {
                p0
            };
            let nxt = self.ptradd(p, VNONE, 0, step);
            self.store(nxt, ap, 8, false);
            self.memcpy(dst, p, ti.size);
            let ed2 = self.edge(done_b, NONE, NONE);
            let _ = self.inst(O_JMP, T_NONE, 0, ed2, VNONE, VNONE);
            self.b.begin(done_b);
            return true;
        }
        if cc == "aapcs64" {
            // Standard AAPCS64 (Linux): va_list = { __stack: ptr @0, __gr_top: ptr @8, __vr_top: ptr @16, __gr_offs: i32 @24, __vr_offs: i32 @28 }.
            let (hfa_n, hfa_sz) = self.va_hfa(&lf, ti.size);
            if ti.size > 16 && hfa_n == 0 {
                let src = self.inst(O_VAARG, T_PTR, 0, ap, VNONE, VNONE);
                self.memcpy(dst, src, ti.size);
                return true;
            }
            let step = ti.size + 7 & ~7u32;
            let a = al.max(8);
            let zero = self.iconst(T_I32, 0);
            let reg_b = self.block();
            let stk_b = self.block();
            let done_b = self.block();
            if hfa_n > 0 {
                let offs = self.load(T_I32, ap, 28, false);
                let in_reg = self.icmp(C_SLT, offs, zero);
                let inc = self.iconst(T_I32, hfa_n * 16);
                let noffs = self.inst(O_ADD, T_I32, 0, offs, inc, VNONE);
                let fits = self.icmp(C_SLE, noffs, zero);
                let ok = self.inst(O_AND, T_I8, 0, in_reg, fits, VNONE);
                let er = self.edge(reg_b, NONE, NONE);
                let es = self.edge(stk_b, NONE, NONE);
                let _ = self.inst(O_BR, T_NONE, 0, ok, er, es);
                self.b.begin(reg_b);
                self.store(noffs, ap, 28, false);
                let vtop = self.load(T_PTR, ap, 16, false);
                let o64 = self.inst(O_SEXT, T_I64, 0, offs, VNONE, VNONE);
                let base = self.ptradd(vtop, o64, 1, 0);
                for q in 0..hfa_n {
                    let dq = if q == 0 {
                        dst
                    } else {
                        self.ptradd(dst, VNONE, 0, q * hfa_sz)
                    };
                    let sq = if q == 0 {
                        base
                    } else {
                        self.ptradd(base, VNONE, 0, q * 16)
                    };
                    self.memcpy(dq, sq, hfa_sz);
                }
                let ed1 = self.edge(done_b, NONE, NONE);
                let _ = self.inst(O_JMP, T_NONE, 0, ed1, VNONE, VNONE);
                self.b.begin(stk_b);
                self.store(zero, ap, 28, false);
            } else {
                let offs0 = self.load(T_I32, ap, 24, false);
                let in_reg = self.icmp(C_SLT, offs0, zero);
                let offs = if al >= 16 {
                    let c15 = self.iconst(T_I32, 15);
                    let cm16 = self.iconst(T_I32, 0xFFFFFFF0u64);
                    let sum = self.inst(O_ADD, T_I32, 0, offs0, c15, VNONE);
                    self.inst(O_AND, T_I32, 0, sum, cm16, VNONE)
                } else {
                    offs0
                };
                let inc = self.iconst(T_I32, step);
                let noffs = self.inst(O_ADD, T_I32, 0, offs, inc, VNONE);
                let fits = self.icmp(C_SLE, noffs, zero);
                let ok = self.inst(O_AND, T_I8, 0, in_reg, fits, VNONE);
                let er = self.edge(reg_b, NONE, NONE);
                let es = self.edge(stk_b, NONE, NONE);
                let _ = self.inst(O_BR, T_NONE, 0, ok, er, es);
                self.b.begin(reg_b);
                self.store(noffs, ap, 24, false);
                let gtop = self.load(T_PTR, ap, 8, false);
                let o64 = self.inst(O_SEXT, T_I64, 0, offs, VNONE, VNONE);
                let base = self.ptradd(gtop, o64, 1, 0);
                self.memcpy(dst, base, ti.size);
                let ed1 = self.edge(done_b, NONE, NONE);
                let _ = self.inst(O_JMP, T_NONE, 0, ed1, VNONE, VNONE);
                self.b.begin(stk_b);
                self.store(zero, ap, 24, false);
            }
            let p0 = self.load(T_PTR, ap, 0, false);
            let p = if a > 8 {
                self.align_ptr(p0, a)
            } else {
                p0
            };
            let nxt = self.ptradd(p, VNONE, 0, step);
            self.store(nxt, ap, 0, false);
            self.memcpy(dst, p, ti.size);
            let ed2 = self.edge(done_b, NONE, NONE);
            let _ = self.inst(O_JMP, T_NONE, 0, ed2, VNONE, VNONE);
            self.b.begin(done_b);
            return true;
        }
        return self.fail("rvalue-memory");
    }

    // An array operand used as a slice view: `{ &array, N }`; false when `opid` is no array or `want`
    // no view.
    fn arr_view(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32, want: TypeId, dst: Value) bool {
        let op = b.operand(opid);
        if op.kind == irc::OP_CONST {
            return false;
        }
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, op.ty, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_ARRAY {
            return false;
        }
        let n = c.mg.arr_len(rm, &y);
        let mut wm = b.module;
        let mut wt = TYPE_NONE;
        let wy = Lower::resolved(c, b.module, want, &mut wm, &mut wt);
        let nm = Lower::agg_name(c, wm, wt);
        if wy.kind != TypeKind::TYPE_INSTANCE || nm != "Slice" && nm != "SliceMut" || n < 0 {
            return false;
        }
        let a = self.place_addr(c, b, op.data);
        if a == VNONE {
            return false;
        }
        let len = self.iconst(self.ptr_int(), n as u64);
        self.store(a, dst, 0, false);
        self.store(len, dst, self.pkg.ptr_bytes, false);
        return true;
    }

    // A struct, tuple, payload-carrying variant or array literal at `dst`.
    fn aggregate(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        dst: Value,
        ti: TyI,
        place_ty: TypeId,
    ) bool {
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let ty = Lower::resolved(c, b.module, rv.target, &mut rm, &mut rt);
        if rv.c == irc::AGG_ARRAY {
            // An array literal coerced to a view: the elements in a slot of their own, then the view.
            let mut pm = b.module;
            let mut pt = TYPE_NONE;
            let py = Lower::resolved(c, b.module, place_ty, &mut pm, &mut pt);
            let pn = Lower::agg_name(c, pm, pt);
            let view = py.kind == TypeKind::TYPE_INSTANCE && (pn == "Slice" || pn == "SliceMut");
            let mut ei = TyI { cls: 0 };
            let et = if view {
                Lower::ast(c, pm).instance(py.as_data.inst).args[0]
            } else if ty.kind == TypeKind::TYPE_ARRAY {
                ty.as_data.arr.elem
            } else {
                TYPE_NONE
            };
            let em = ast::pick(view, pm, rm);
            if et == TYPE_NONE || !self.ty(c, em, et, &mut ei) {
                return self.fail("array-literal");
            }
            let base = if view {
                let at = TyI {
                    cls: VC_MEM,
                    mty: T_NONE,
                    size: ast::pick(ei.size * rv.b == 0, 1u32, ei.size * rv.b),
                    align: ei.align,
                };
                self.new_slot(at)
            } else {
                dst
            };
            let mut holes = false;
            for i in 0..rv.b {
                holes = holes || b.oper_arg((rv.a + i) as usize) == irc::IR_NONE;
            }
            if holes {
                self.memset0(base, ei.size * rv.b);
            }
            for i in 0..rv.b {
                let opid = b.oper_arg((rv.a + i) as usize);
                if opid == irc::IR_NONE {
                    continue;
                }
                let ea = self.ptradd(base, VNONE, 0, i * ei.size);
                if !self.operand_into(c, b, opid, ea, ei) {
                    return false;
                }
            }
            if view {
                let len = self.iconst(self.ptr_int(), rv.b);
                self.store(base, dst, 0, false);
                self.store(len, dst, self.pkg.ptr_bytes, false);
            }
            return true;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return self.fail("aggregate-fields");
        }
        if rv.c == irc::AGG_VARIANT {
            let mut d: i64 = 0;
            let mut el = EnumL { ok: false };
            if !self.variant_value(c, rv.item.module, rv.item.node, &mut d) || !self.enum_of(c, rm, rt, &mut el) {
                return false;
            }
            if el.niche.kind != lay::NK_NONE && rv.item.node != el.some {
                // A niche enum's `none` variant is identified solely by its niche word: no other byte of
                // `none` is ever read by safe code.
                let w = self.iconst(niche_int(el.niche), el.niche.none);
                self.store(w, dst, el.niche.off, false);
                self.give_fields(fl);
                return true;
            }
            if el.niche.kind == lay::NK_NONE {
                let tag = self.iconst(el.tag, d as u64);
                self.store_tagged(tag, dst, 0, false, self.tag_of_type(c, el.tag, rm, rt, false));
            }
            let mut k: u32 = 0;
            for j in 0..fl.len() {
                let f = fl[j];
                if f.variant != rv.item.node || f.idx == 0xFFFFFFFF {
                    continue;
                }
                if k >= rv.b {
                    break;
                }
                let opid = b.oper_arg((rv.a + k) as usize);
                k += 1;
                if opid == irc::IR_NONE {
                    continue;
                }
                let mut fi = TyI { cls: 0 };
                if !self.ty(c, f.m, f.t, &mut fi) {
                    return false;
                }
                let fa = self.ptradd(dst, VNONE, 0, f.off);
                if !self.operand_into(c, b, opid, fa, fi) {
                    return false;
                }
            }
            self.give_fields(fl);
            return true;
        }
        // Struct and tuple members by offset, as the code generators pair a store only with the next one
        // (no operand reads `dst`: `direct`); an omitted member is 0.
        let mut holes = rv.b != fl.len() as u32;
        for i in 0..rv.b {
            holes = holes || b.oper_arg((rv.a + i) as usize) == irc::IR_NONE;
        }
        if holes {
            self.memset0(dst, ti.size);
        }
        self.ls.ag_ord.truncate(0);
        for i in 0..rv.b.min(fl.len() as u32) {
            self.ls.ag_ord.push(fl[i as usize].off as u64 << 32 | i as u64);
        }
        self.ls.ag_ord.sort();
        for k in 0..self.ls.ag_ord.len() {
            let i = self.ls.ag_ord[k] as u32;
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == irc::IR_NONE {
                continue;
            }
            let f = fl[i as usize];
            let mut fi = TyI { cls: 0 };
            if !self.ty(c, f.m, f.t, &mut fi) {
                return false;
            }
            let fa = self.ptradd(dst, VNONE, 0, f.off);
            if fi.cls == VC_SCALAR && f.packed {
                let v = self.operand(c, b, opid);
                if v == VNONE {
                    return self.fail("aggregate-member");
                }
                self.store(v, fa, 0, true);
                continue;
            }
            if !self.operand_into(c, b, opid, fa, fi) {
                return false;
            }
        }
        self.give_fields(fl);
        return true;
    }

    // `[v; n]` at `dst`: a fill for a scalar whose bits are all zero, stores up to 16 elements, else a loop.
    fn repeat(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value, place_ty: TypeId) bool {
        // The element type is the array's: the operand converts to it.
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, place_ty, &mut rm, &mut rt);
        let mut n: i64 = -1;
        if !self.const_int(c, b, rv.b, &mut n) || n < 0 {
            n = ast::pick(y.kind == TypeKind::TYPE_ARRAY, c.mg.arr_len(rm, &y), -1);
        }
        if n < 0 {
            return self.fail("repeat-count");
        }
        let mut em = b.module;
        let mut et = Lower::op_ty(b, rv.a);
        if y.kind == TypeKind::TYPE_ARRAY {
            em = rm;
            et = y.as_data.arr.elem;
        }
        let mut ei = TyI { cls: 0 };
        if !self.ty(c, em, et, &mut ei) {
            return false;
        }
        if ei.cls == VC_ZST || n == 0 {
            return true;
        }
        let scalar = ei.cls == VC_SCALAR;
        let mut fv = VNONE;
        if scalar {
            // The element's value, made once: every element stores it.
            self.hint = ei;
            let v = self.operand(c, b, rv.a);
            if v == VNONE {
                return self.fail("operand");
            }
            let ot = Lower::op_ty(b, rv.a);
            fv = self.fit(v, ei.mty, ot != TYPE_NONE && Lower::signed(c, b.module, ot));
            // A constant whose bits are all zero (an integer 0, a null pointer, `false`, +0.0): one fill.
            let k = const_bits(&self.b, fv);
            if k.is_some() && k.unwrap() == 0 {
                self.memset0(dst, ei.size * n as u32);
                return true;
            }
            // A repeated scalar of 16..=256 bytes (a multiple of 16): one vector splat and 16-byte stores
            // (so wide `Simd::splat` forwards through registers without a scalar fill loop).
            if (is_int(ei.mty) && ei.mty != T_I128 || is_float(ei.mty)) && n >= 2 && n <= 256 {
                let total = ei.size * n as u32;
                if total >= 16 && (total & 15) == 0 && total <= 256 {
                    let vt = vec_type(ei.mty, 16 / ei.size);
                    let sv = self.inst(O_SPLAT, vt, 0, fv, VNONE, VNONE);
                    let mut off: u32 = 0;
                    while off < total {
                        self.store(sv, dst, off, true);
                        off += 16;
                    }
                    return true;
                }
            }
        }
        if n <= 16 {
            for i in 0..n as u32 {
                let ea = self.ptradd(dst, VNONE, 0, i * ei.size);
                if scalar {
                    self.store(fv, ea, 0, false);
                } else if !self.operand_into(c, b, rv.a, ea, ei) {
                    return false;
                }
            }
            return true;
        }
        // A loop over the elements (a counter in memory): a scalar's value into each; else the first element,
        // then a copy of it into the others.
        if !scalar && !self.operand_into(c, b, rv.a, dst, ei) {
            return false;
        }
        let pi = self.ptr_int();
        let cnt = self.new_slot(TyI { cls: VC_SCALAR, mty: pi, size: self.pkg.ptr_bytes, align: self.pkg.ptr_bytes });
        let first = self.iconst(pi, (!scalar) as u64);
        self.store(first, cnt, 0, false);
        let head = self.block();
        let body = self.block();
        let done = self.block();
        self.jmp(head);
        self.b.begin(head);
        let i = self.load(pi, cnt, 0, false);
        let lim = self.iconst(pi, n as u64);
        let more = self.icmp(C_ULT, i, lim);
        self.br(more, body, done);
        self.b.begin(body);
        let i2 = self.load(pi, cnt, 0, false);
        let ea = self.ptradd(dst, i2, ei.size, 0);
        if scalar {
            self.store(fv, ea, 0, false);
        } else {
            self.memcpy(ea, dst, ei.size);
        }
        let one = self.iconst(pi, 1);
        let nx = self.arith(O_ADD, i2, one);
        self.store(nx, cnt, 0, false);
        self.jmp(head);
        self.b.begin(done);
        return true;
    }

    // A view of part of a place: `{ storage + start, end - start }`, its end the place's length when
    // absent.
    fn slice(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value, place_ty: TypeId) bool {
        let bpl = b.place(rv.a);
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let by = Lower::resolved(c, b.module, bpl.ty, &mut rm, &mut rt);
        let nm = Lower::agg_name(c, rm, rt);
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, rv.a, &mut p) || p.kind != PR_MEM && p.kind != PR_ZST {
            return self.fail("slice-base");
        }
        let pi = self.ptr_int();
        let mut ptr = p.addr;
        let mut len = VNONE;
        let mut et = TYPE_NONE;
        let mut em = rm;
        let mut f = FIELD_NONE;
        if by.kind == TypeKind::TYPE_ARRAY {
            len = self.iconst(pi, c.mg.arr_len(rm, &by) as u64);
            et = by.as_data.arr.elem;
        } else if nm == "Array" {
            if !self.named_field(c, rm, rt, "data", &mut f) {
                return self.fail("slice-array");
            }
            ptr = self.ptradd(p.addr, VNONE, 0, f.off);
            let mut fm = f.m;
            let mut ft = TYPE_NONE;
            let fy = Lower::resolved(c, f.m, f.t, &mut fm, &mut ft);
            len = self.iconst(pi, c.mg.arr_len(fm, &fy) as u64);
            et = fy.as_data.arr.elem;
            em = fm;
        } else {
            if !self.named_field(c, rm, rt, "ptr", &mut f) {
                return self.fail("slice-ptr");
            }
            ptr = self.load(T_PTR, p.addr, f.off, false);
            let mut fm = f.m;
            let mut ft = TYPE_NONE;
            let fy = Lower::resolved(c, f.m, f.t, &mut fm, &mut ft);
            et = fy.as_data.elem;
            em = fm;
            if nm == "str" {
                et = TYPE_NONE;
            }
            if !self.named_field(c, rm, rt, "len", &mut f) {
                return self.fail("slice-len");
            }
            len = self.load(pi, p.addr, f.off, false);
        }
        // The view's element type names the element where the base's field names a parameter.
        let mut vm = b.module;
        let mut vt = TYPE_NONE;
        let vy = Lower::resolved(c, b.module, place_ty, &mut vm, &mut vt);
        if et != TYPE_NONE && vy.kind == TypeKind::TYPE_INSTANCE {
            et = Lower::ast(c, vm).instance(vy.as_data.inst).args[0];
            em = vm;
        }
        let mut esz: u32 = 1;
        if et != TYPE_NONE {
            let mut ei = TyI { cls: 0 };
            if !self.ty(c, em, et, &mut ei) {
                return false;
            }
            esz = ei.size;
        }
        let mut start = VNONE;
        if rv.b != irc::IR_NONE {
            let s = self.operand(c, b, rv.b);
            start = self.int_to(s, pi, false);
            ptr = self.ptradd(ptr, start, esz, 0);
        }
        if rv.item.node != irc::IR_NONE {
            let e = self.operand(c, b, rv.item.node);
            len = self.int_to(e, pi, false);
        }
        if start != VNONE {
            len = self.arith(O_SUB, len, start);
        }
        self.store(ptr, dst, 0, false);
        self.store(len, dst, self.pkg.ptr_bytes, false);
        return true;
    }

    // A closure's env at `dst`: each capture's value, or the address of a captured binding the body
    // mutates or borrows.
    fn closure_env(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value) bool {
        let a = Lower::ast(c, rv.item.module);
        let cf = switch a.closure_fact_ref(rv.item.node) {
            Some(cf) => *cf,
            None => {
                return self.fail("closure-caps");
            },
        };
        if cf.ncaps != rv.b {
            return self.fail("closure-caps");
        }
        let by = cf.mut_caps | cf.ref_caps;
        let mut off: u32 = 0;
        let mut any = false;
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            let mut oi = TyI { cls: 0 };
            if !self.ty(c, b.module, Lower::op_ty(b, opid), &mut oi) {
                return false;
            }
            if oi.cls == VC_ZST {
                continue;
            }
            any = true;
            let byref = (by >> i as u64 & 1) != 0;
            let sz = ast::pick(byref, self.pkg.ptr_bytes, oi.size);
            let al = ast::pick(byref, self.pkg.ptr_bytes, oi.align);
            off = round_up(off, al);
            let fa = self.ptradd(dst, VNONE, 0, off);
            if byref {
                let pa = self.place_addr_op(c, b, opid);
                if pa == VNONE {
                    return false;
                }
                self.store(pa, fa, 0, false);
            } else if !self.operand_into(c, b, opid, fa, oi) {
                return false;
            }
            off += sz;
        }
        if !any {
            let z = self.iconst(T_I8, 0);
            self.store(z, dst, 0, false);
        }
        return true;
    }

    // A dyn value at `dst`: the data pointer and the table of the erased type's conformance.
    fn dyn_value(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value) bool {
        let ot = Lower::op_ty(b, rv.a);
        let mut om = b.module;
        let mut ott = TYPE_NONE;
        let oy = Lower::resolved(c, b.module, ot, &mut om, &mut ott);
        let mut dm = b.module;
        let mut dt = TYPE_NONE;
        let _ = Lower::resolved(c, b.module, rv.target, &mut dm, &mut dt);
        let mut pair = String::new();
        let pb = self.pkg.ptr_bytes;
        if oy.kind == TypeKind::TYPE_DYN {
            // An upcast: the data pointer stays; the table is the superinterface's the source's names.
            let fat = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * pb, align: pb };
            let fa = self.operand_addr(c, b, rv.a, fat);
            if fa == VNONE {
                return false;
            }
            let slot = c.super_slot(om, ott, dm, dt);
            if slot == NONE {
                return self.fail("dyn-upcast");
            }
            let d = self.load(T_PTR, fa, 0, false);
            let vt = self.load(T_PTR, fa, pb, false);
            let sv = self.load(T_PTR, vt, slot * pb, false);
            self.store(d, dst, 0, false);
            self.store(sv, dst, pb, false);
            return true;
        }
        if oy.kind == TypeKind::TYPE_REFERENCE || oy.kind == TypeKind::TYPE_POINTER {
            let mut em = om;
            let mut et = TYPE_NONE;
            let ey = Lower::resolved(c, om, oy.as_data.elem, &mut em, &mut et);
            if ey.kind == TypeKind::TYPE_DYN {
                // A borrow of an owned dyn value of the same interface (`&Box<dyn I>` as `&dyn I`): its
                // data and table.
                let p = self.operand(c, b, rv.a);
                if p == VNONE {
                    return false;
                }
                let d = self.load(T_PTR, p, 0, false);
                let vt = self.load(T_PTR, p, pb, false);
                self.store(d, dst, 0, false);
                self.store(vt, dst, pb, false);
                return true;
            }
            if !c.dyn_pair(dm, dt, em, et, false, 0, TYPE_NONE, &mut pair) {
                return self.fail("dyn-pair");
            }
            let d = self.operand(c, b, rv.a);
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(d, dst, 0, false);
            self.store(vt, dst, pb, false);
            return true;
        }
        if oy.kind == TypeKind::TYPE_FUNCTION {
            // A closure erased to `dyn fn`: its env moves to the heap.
            let mut ei = TyI { cls: 0 };
            if !self.ty(c, om, ott, &mut ei) || !c.dyn_pair(dm, dt, om, ott, true, 0, TYPE_NONE, &mut pair) {
                return self.fail("dyn-closure");
            }
            let pa = self.sentinel1(c);
            let sz = self.iconst(self.ptr_int(), ast::pick(ei.size == 0, 1u32, ei.size));
            let al = self.iconst(self.ptr_int(), ast::pick(ei.align == 0, 1u32, ei.align));
            let args: []Value = [pa, sz, al];
            let tys: []u32 = [T_PTR as u32, self.ptr_int() as u32, self.ptr_int() as u32];
            let p = self.call_sym("Global__alloc", args, tys, T_PTR);
            if !self.operand_into(c, b, rv.a, p, ei) {
                return false;
            }
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(p, dst, 0, false);
            self.store(vt, dst, pb, false);
            return true;
        }
        // An owned Box: its payload pointer moves into the dyn value.
        if oy.kind == TypeKind::TYPE_INSTANCE && Lower::agg_name(c, om, ott) == "Box" {
            let it = *Lower::ast(c, om).instance(oy.as_data.inst);
            let mut em = om;
            let mut et = TYPE_NONE;
            let _ = Lower::resolved(c, om, it.args[0], &mut em, &mut et);
            let mut alm = b.module;
            let mut alt = rv.b;
            if alt != TYPE_NONE {
                let _ = Lower::resolved(c, b.module, rv.b, &mut alm, &mut alt);
                if c.mg.is_global(alm, alt) {
                    alt = TYPE_NONE;
                }
            }
            if !c.dyn_pair(dm, dt, em, et, true, alm, alt, &mut pair) {
                return self.fail("dyn-pair");
            }
            let mut oi = TyI { cls: 0 };
            if !self.ty(c, om, ott, &mut oi) {
                return false;
            }
            let ba = self.operand_addr(c, b, rv.a, oi);
            let mut f = FIELD_NONE;
            if ba == VNONE || !self.named_field(c, om, ott, "ptr", &mut f) {
                return self.fail("dyn-box");
            }
            let d = self.load(T_PTR, ba, f.off, false);
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(d, dst, 0, false);
            self.store(vt, dst, pb, false);
            return true;
        }
        return self.fail("dyn-owned");
    }

    // The 1-aligned sentinel's address (the `Global` allocator's receiver).
    fn sentinel1(self: &mut Self, c: &mut cbe::CEmit) Value {
        let _ = self.sentinel_sym(c, 1);
        return self.symaddr("__sc_zst_1", SK_DATA);
    }

    // A conversion method's call on operand `rv.a`: its result, or at `dst` in memory.
    fn coerce(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value, ti: TyI) Value {
        let cvr = Lower::op_ty(b, rv.a);
        let ga = Lower::ast(c, rv.item.module);
        let own = ga.at_const(rv.item.node).kind == NodeKind::NODE_FUNCTION && ga.ext(rv.item.node).function.generics.len != 0;
        let mut s = String::new();
        let ok = if own {
            c.conv_sym(b, rv.item, cvr, rv.target, &mut s)
        } else {
            c.callee_sym(b, rv.item, 0, 0, cvr, rv.target, TYPE_NONE, TYPE_NONE, &mut s)
        };
        if !ok {
            return self.fail_v("coerce-sym");
        }
        let mut args = Vector::<Value>::new();
        let mut tys = Vector::<u32>::new();
        if !self.call_arg(c, b, rv.item, rv.item, 0, rv.a, &mut args, &mut tys) {
            return VNONE;
        }
        return self.emit_call(&s, VNONE, &args, &tys, tys.len() as u32, false, ti, c, b.module, rv.target, dst);
    }
}

extend Lower {
    // ---- Calls ----

    // How argument `i` (operand `opid`) of a call of `callee` passes: the adjustments the C emitter
    // makes from the parameter's declared type.
    // The callee's parameter type reads its instance's bindings (`bind_callee`); the argument's type
    // reads the caller's, which those would shadow.
    fn arg_mode(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, callee: DefId, i: u32, opid: u32) u8 {
        self.pmty = T_NONE;
        let mut pm = callee.module;
        let mut pty = TYPE_NONE;
        let mut clos_n: usize = 0;
        if callee.node == NODE_NONE {
            // An indirect call: a function pointer's signature, else a closure's declaration.
            if self.ind_t == TYPE_NONE {
                return AM_VAL;
            }
            let ia = Lower::ast(c, self.ind_m);
            let iy = *ia.type_at(self.ind_t);
            if iy.fn_sig() {
                if i >= ia.sig_len(&iy, false) {
                    return AM_VAL;
                }
                pm = self.ind_m;
                pty = ia.sig_at(&iy, false, i);
            } else if iy.kind == TypeKind::TYPE_FUNCTION {
                // A closure: its declaration's facts hold its parameter types; a named function's value:
                // its declaration's parameters, as a direct call reads them.
                let da = Lower::ast(c, iy.module);
                switch da.closure_fact_ref(iy.as_data.decl) {
                    Some(cf) => {
                        if i >= cf.nparams {
                            return AM_VAL;
                        }
                        pty = da.cap_facts[(cf.cap_start + cf.ncaps + i) as usize].ty;
                        clos_n = c.mg.push_closure_subs(self.ind_m, &iy);
                    },
                    None => {
                        let fnn = da.at_const(iy.as_data.decl);
                        if fnn.kind != NodeKind::NODE_FUNCTION || i >= da.ext(iy.as_data.decl).function.params.len {
                            return AM_VAL;
                        }
                        let pn = da.at_const(da.list(da.ext(iy.as_data.decl).function.params)[i as usize]);
                        if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
                            return AM_VAL;
                        }
                        pty = da.type_of(pn.as_data.parameter.ty);
                    },
                }
                pm = iy.module;
            } else {
                return AM_VAL;
            }
        } else {
            let fa = Lower::ast(c, callee.module);
            let fnn = fa.at_const(callee.node);
            if fnn.kind != NodeKind::NODE_FUNCTION {
                return AM_VAL;
            }
            let ps = fa.ext(callee.node).function.params;
            if i >= ps.len {
                return ast::pick(fa.ext(callee.node).function.is_variadic(), AM_VARARG, AM_VAL);
            }
            let pn = fa.at_const(fa.list(ps)[i as usize]);
            if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
                return AM_VAL;
            }
            pty = fa.type_of(pn.as_data.parameter.ty);
        }
        if pty == TYPE_NONE {
            if clos_n != 0 {
                c.mg.pop_subs(clos_n);
            }
            return AM_VAL;
        }
        let pk0 = Lower::ast(c, pm).type_at(pty).kind;
        if pk0 == TypeKind::TYPE_GENERIC || pk0 == TypeKind::TYPE_ASSOC {
            // A generic parameter decides by its bound type; an unbound one decides nothing.
            let mut xm = pm;
            let mut xt = pty;
            self.push_binds(c);
            let grounded = c.mg.resolve(pm, pty, &mut xm, &mut xt);
            c.mg.pop_subs(self.binds.len());
            let xk = Lower::ast(c, xm).type_at(xt).kind;
            if !grounded || xk == TypeKind::TYPE_GENERIC || xk == TypeKind::TYPE_ASSOC {
                if clos_n != 0 {
                    c.mg.pop_subs(clos_n);
                }
                return AM_VAL;
            }
            pty = xt;
            pm = xm;
        }
        let py = *Lower::ast(c, pm).type_at(pty);
        let aty = Lower::op_ty(b, opid);
        {
            // The prototype's type: C converts a scalar argument to it.
            let mut pi = TyI { cls: 0 };
            let e0 = self.err;
            self.push_binds(c);
            if self.ty(c, pm, pty, &mut pi) && pi.cls == VC_SCALAR {
                self.pmty = pi.mty;
                self.psgn = Lower::signed(c, pm, pty);
            }
            c.mg.pop_subs(self.binds.len());
            self.err = e0;
        }
        if clos_n != 0 {
            c.mg.pop_subs(clos_n);
        }
        if py.kind == TypeKind::TYPE_BUILTIN && py.builtin() == BuiltinType::BT_F64 && Lower::builtin(c, b.module, aty) == BuiltinType::BT_F32 {
            return AM_F64;
        }
        if callee.node == NODE_NONE {
            // Through a pointer only the prototype's scalar conversions apply.
            return AM_VAL;
        }
        if py.kind != TypeKind::TYPE_REFERENCE && py.kind != TypeKind::TYPE_POINTER {
            if py.kind == TypeKind::TYPE_BUILTIN {
                let op = b.operand(opid);
                if op.kind == irc::OP_CONST && b.constant(op.data).kind == irc::CK_WIDE {
                    return AM_WIDE;
                }
            }
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            return ast::pick(
                aty != TYPE_NONE && Lower::resolved(c, b.module, aty, &mut rm, &mut rt).kind == TypeKind::TYPE_REFERENCE,
                AM_DEREF,
                AM_VAL,
            );
        }
        if py.kind != TypeKind::TYPE_REFERENCE {
            return AM_VAL;
        }
        let mut param_box = false;
        let pe = py.as_data.elem;
        let pa = Lower::ast(c, pm);
        if pe != TYPE_NONE && pa.type_at(pe).kind == TypeKind::TYPE_GENERIC {
            param_box = true;
        } else if pe != TYPE_NONE && pa.type_at(pe).kind == TypeKind::TYPE_INSTANCE {
            let pit = *pa.instance(pa.type_at(pe).as_data.inst);
            let pn2 = Lower::ast(c, pit.module).at_const(pit.decl);
            param_box = (pn2.kind == NodeKind::NODE_STRUCT || pn2.kind == NodeKind::NODE_ENUM) && Lower::decl_name(
                c,
                pit.module,
                pit.decl,
            ) == "Box";
        }
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let mut ay = Lower::resolved(c, b.module, aty, &mut rm, &mut rt);
        let mut through = false;
        if ay.kind == TypeKind::TYPE_REFERENCE || ay.kind == TypeKind::TYPE_POINTER {
            let mut em = rm;
            let mut et = TYPE_NONE;
            if !c.mg.resolve(rm, ay.as_data.elem, &mut em, &mut et) {
                return AM_VAL;
            }
            let ey = *Lower::ast(c, em).type_at(et);
            if ey.kind != TypeKind::TYPE_INSTANCE {
                return AM_VAL;
            }
            rm = em;
            rt = et;
            ay = ey;
            through = true;
        }
        if ay.kind == TypeKind::TYPE_INSTANCE && !param_box && Lower::agg_name(c, rm, rt) == "Box" {
            return ast::pick(through, AM_BOXREF, AM_BOX);
        }
        if through {
            return AM_VAL;
        }
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, b.module, aty, &mut ti) {
            return AM_VAL;
        }
        return ast::pick(
            ti.cls == VC_ZST && aty != TYPE_NONE && Lower::builtin(c, b.module, aty) != BuiltinType::BT_VOID && ay.kind != TypeKind::TYPE_NEVER,
            AM_ZST_REF,
            AM_REF,
        );
    }

    // The name of declaration `(m, d)`.
    fn decl_name(c: &cbe::CEmit, m: ModuleId, d: NodeId) str<'static> {
        let a = Lower::ast(c, m);
        let sp = a.at_const(a.ext_name(d)).as_data.name.text;
        return Lower::p(c).modules.at(m as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
    }

    // Argument `i` (operand `opid`) of a call of `callee` (`pcallee` the declaration its parameters
    // come from): its value and type into `args` and `tys`; nothing for a zero-sized value. An
    // aggregate passes as the address of a copy the callee owns.
    fn call_arg(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        callee: DefId,
        pcallee: DefId,
        i: u32,
        opid: u32,
        args: &mut Vector<Value>,
        tys: &mut Vector<u32>,
    ) bool {
        let _ = callee;
        let am = self.arg_mode(c, b, pcallee, i, opid);
        let aty = Lower::op_ty(b, opid);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, b.module, aty, &mut ti) {
            return false;
        }
        if aty == TYPE_NONE && self.pmty != T_NONE {
            // An untyped argument (`null`) is of its parameter's type.
            let n = type_bytes(self.pmty, self.pkg.ptr_bytes);
            ti = TyI { cls: VC_SCALAR, mty: self.pmty, size: n, align: n };
        }
        let mut v = VNONE;
        let mut t: u32 = 0;
        if am == AM_REF || am == AM_ZST_REF {
            let op = b.operand(opid);
            if am == AM_ZST_REF {
                v = self.sentinel(c, b.module, aty);
            } else if op.kind == irc::OP_CONST || ti.cls != VC_MEM {
                let p = PlaceRef { kind: 0 };
                let _ = p;
                v = self.operand_addr(c, b, opid, ti);
            } else {
                v = self.place_addr(c, b, op.data);
            }
            t = T_PTR;
        } else if am == AM_BOX || am == AM_BOXREF {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let mut y = Lower::resolved(c, b.module, aty, &mut rm, &mut rt);
            let ba = if am == AM_BOXREF {
                let p = self.operand(c, b, opid);
                y = Lower::resolved(c, rm, y.as_data.elem, &mut rm, &mut rt);
                p
            } else {
                self.operand_addr(c, b, opid, ti)
            };
            let mut f = FIELD_NONE;
            if ba == VNONE || !self.named_field(c, rm, rt, "ptr", &mut f) {
                return self.fail("box-arg");
            }
            let _ = y;
            v = self.load(T_PTR, ba, f.off, false);
            t = T_PTR;
        } else if am == AM_DEREF {
            let p = self.operand(c, b, opid);
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let y = Lower::resolved(c, b.module, aty, &mut rm, &mut rt);
            let mut ei = TyI { cls: 0 };
            if p == VNONE || !self.ty(c, rm, y.as_data.elem, &mut ei) {
                return self.fail("deref-arg");
            }
            if ei.cls == VC_ZST {
                return true;
            }
            if ei.cls == VC_SCALAR {
                v = self.load(ei.mty, p, 0, false);
                t = ei.mty;
            } else {
                v = self.new_slot(ei);
                if !self.copy_small_agg(c, rm, y.as_data.elem, v, p, ei, true, false, true) {
                    self.memcpy(v, p, ei.size);
                }
                t = self.param_sig(c, rm, y.as_data.elem, ei);
            }
        } else if am == AM_WIDE {
            let k = b.constant(b.operand(opid).data);
            let w = *Lower::ast(c, b.module).wide_lits.at(k.val as usize);
            v = self.iconst(T_I64, w.limbs[0]);
            t = T_I64;
        } else {
            if ti.cls == VC_ZST {
                return true;
            }
            if ti.cls == VC_SCALAR {
                self.hint = ti;
                v = self.operand(c, b, opid);
                t = ti.mty;
                if am == AM_VAL && self.pmty != T_NONE && self.pmty != t && v != VNONE {
                    v = self.fit(v, self.pmty, aty != TYPE_NONE && Lower::signed(c, b.module, aty));
                    t = self.pmty;
                }
                if am == AM_F64 {
                    v = self.inst(O_FPEXT, T_F64, 0, v, VNONE, VNONE);
                    t = T_F64;
                } else if am == AM_VARARG && (ti.mty == T_F32 || ti.mty == T_I8 || ti.mty == T_I16) {
                    // C's default argument promotions.
                    if ti.mty == T_F32 {
                        v = self.inst(O_FPEXT, T_F64, 0, v, VNONE, VNONE);
                        t = T_F64;
                    } else {
                        v = self.int_to(v, T_I32, Lower::signed(c, b.module, aty));
                        t = T_I32;
                    }
                }
            } else {
                // A copy the callee owns; a moved local's own memory when its address never escapes.
                let op = b.operand(opid);
                let pl = if op.kind == irc::OP_CONST {
                    irc::Place { base: 0, proj_start: 0, proj_len: 1, ty: TYPE_NONE }
                } else {
                    b.place(op.data)
                };
                if Lower::is_sysv_valist(c, b.module, aty) && op.kind != irc::OP_CONST {
                    // On System V AMD64, `va_list` decays to a pointer to the caller's `struct __va_list_tag[1]`.
                    v = self.operand_addr(c, b, opid, ti);
                } else if op.kind == irc::OP_MOVE && pl.proj_len == 0 && self.li[pl.base as usize].kind == LK_MEM && !self.escaped[pl.base as usize] && pl.base >= b.returns + b.args {
                    v = self.li[pl.base as usize].addr;
                } else {
                    v = self.new_slot(ti);
                    if op.kind != irc::OP_CONST && self.opt && ti.size > 0 && ti.size <= 32 {
                        let a = self.operand_addr(c, b, opid, ti);
                        if a == VNONE {
                            return false;
                        }
                        if !self.copy_small_agg(c, b.module, aty, v, a, ti, (a & VPARAM) == 0, false, true) {
                            self.memcpy(v, a, ti.size);
                        }
                    } else if !self.operand_into(c, b, opid, v, ti) {
                        return false;
                    }
                }
                t = self.param_sig(c, b.module, aty, ti);
            }
        }
        if v == VNONE {
            return self.fail("argument");
        }
        args.push(v);
        if t == T_I8 as u32 || t == T_I16 as u32 {
            let s = ast::pick(self.pmty != T_NONE, self.psgn, aty != TYPE_NONE && Lower::signed(c, b.module, aty));
            t |= ast::pick(s, SIG_SEXT, 0);
        }
        tys.push(t);
        return true;
    }

    // A call of `name` (or of function value `fv`) with `args` of types `tys`, the first `nfixed`
    // fixed; its result of type `ti` (`(m, t)`), in memory at `dst` (a temporary when VNONE).
    // A dyn call whose interface has one conformance (`CEmit::sole_slot`): when the value's table `vt` is
    // that type's (`tab`), a call of its thunk `th`, which the optimizer makes direct and may inline, else
    // the call through the table's word at `off`: code built apart from this build may hand over a value
    // of another type (RyuJIT's guarded devirtualization). As `emit_call`, of which it makes both calls,
    // into one result.
    fn guarded_call(
        self: &mut Self,
        name: str,
        off: u32,
        vt: Value,
        tab: Value,
        th: Value,
        args: &Vector<Value>,
        tys: &Vector<u32>,
        nfixed: u32,
        variadic: bool,
        ti: TyI,
        c: &mut cbe::CEmit,
        m: ModuleId,
        t: TypeId,
        dst: Value,
    ) Value {
        let out = if ti.cls == VC_MEM && dst == VNONE {
            self.new_slot(ti)
        } else {
            dst
        };
        let slot = if ti.cls == VC_SCALAR {
            self.new_slot(ti)
        } else {
            VNONE
        };
        let same = self.icmp(C_EQ, vt, tab);
        let bd = self.block();
        let bt = self.block();
        let bj = self.block();
        self.br(same, bd, bt);
        for k in 0..2 {
            self.b.begin(ast::pick(k == 0, bd, bt));
            let f = if k == 0 {
                th
            } else {
                self.load(T_PTR, vt, off, false)
            };
            let r = self.emit_call(name, f, args, tys, nfixed, variadic, ti, c, m, t, out);
            if slot != VNONE {
                self.store(r, slot, 0, false);
            }
            self.jmp(bj);
        }
        self.b.begin(bj);
        return if slot != VNONE {
            self.load(ti.mty, slot, 0, false)
        } else {
            out
        };
    }

    fn emit_call(
        self: &mut Self,
        name: str,
        fv: Value,
        args: &Vector<Value>,
        tys: &Vector<u32>,
        nfixed: u32,
        variadic: bool,
        ti: TyI,
        c: &mut cbe::CEmit,
        m: ModuleId,
        t: TypeId,
        dst: Value,
    ) Value {
        let mut ret = T_NONE as u32;
        let mut all = replace(&mut self.ls.ct_all, Vector::<Value>::new());
        all.truncate(0);
        all.extend_copy(args);
        let mut out = VNONE;
        if ti.cls == VC_SCALAR {
            ret = ret_code(c, m, t, ti.mty);
        } else if ti.cls == VC_MEM {
            out = dst;
            if out == VNONE {
                out = self.new_slot(ti);
            }
            ret = AGG | self.layout_of(c, m, t, ti);
            all.push(out);
        }
        let sg = self.b.signature(tys[0..tys.len()], nfixed, variadic, ret);
        let at = self.b.pool_list(all[0..all.len()]);
        let rty = ast::pick(ti.cls == VC_SCALAR, ti.mty, T_NONE);
        let r = if fv != VNONE {
            self.inst(O_CALLIND, rty, all.len() as u16, fv, sg, at)
        } else {
            let k = self.sym(name, SK_FUNC);
            self.inst(O_CALL, rty, all.len() as u16, k, sg, at)
        };
        self.ls.ct_all = all;
        return ast::pick(ti.cls == VC_SCALAR, r, out);
    }
}

extend Lower {
    // ---- Blocks and statements ----

    fn lower_block(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, blk: u32) bool {
        let bb = b.block_ref(blk);
        for k in 0..bb.stmt_len {
            let s = b.stmt_ref(bb.stmt_start + k);
            self.loc = self.loc_at(c, s.span.start);
            if !self.stmt(c, b, *s) {
                if self.dbg {
                    eprint("lir-debug at bb{} statement {}\n", blk, k);
                }
                return false;
            }
        }
        self.loc = self.loc_at(c, bb.term.span.start);
        self.fresh = NONE;
        if bb.stmt_len != 0 {
            let s = b.stmt_ref(bb.stmt_start + bb.stmt_len - 1);
            if s.kind == irc::ST_STORAGE_LIVE {
                self.fresh = s.a;
            }
        }
        let ok = self.term(c, b, blk, bb.term);
        if !ok && self.dbg {
            eprint("lir-debug at bb{} terminator\n", blk);
        }
        return ok;
    }

    fn stmt(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, s: irc::Statement) bool {
        if s.kind == irc::ST_STORAGE_DEAD && s.a as usize < self.li.len() && self.li[s.a as usize].kind == LK_MEM && !self.dropped[s.a as usize] {
            self.dead_stores(self.li[s.a as usize].addr, self.escaped[s.a as usize]);
        }
        if s.kind != irc::ST_ASSIGN {
            return true;
        }
        let rv = b.rvalue(s.rvalue);
        if rv.kind == irc::RV_INTRINSIC {
            if rv.c == irc::IN_SAFEPOINT {
                self.tick(false);
                return true;
            }
            if rv.c == irc::IN_SAFEPOINT_C {
                let r = self.tick(true);
                let mut p = PlaceRef { kind: 0 };
                return self.place(c, b, s.place, &mut p) && self.write(c, p, r);
            }
            if rv.c == irc::IN_VOLATILE_STORE {
                return self.volatile_store(c, b, rv);
            }
            if rv.c == irc::IN_NT_STORE || rv.c == irc::IN_SIMD_STORE_NT {
                return self.nt_store(c, b, rv);
            }
            if rv.c == irc::IN_SIMD_STORE_INTERLEAVED {
                return self.simd_interleaved(c, b, rv, VNONE, false);
            }
            if rv.c == irc::IN_PREFETCH_READ || rv.c == irc::IN_PREFETCH_WRITE {
                let a = self.operand(c, b, b.oper_arg(rv.a as usize));
                if a == VNONE {
                    return false;
                }
                let mut loc: i64 = 3;
                if rv.b >= 2 {
                    let lop = b.operand(b.oper_arg((rv.a + 1) as usize));
                    if lop.kind == irc::OP_CONST && b.constant(lop.data).kind == irc::CK_INT {
                        loc = b.constant(lop.data).val;
                    }
                }
                let op = if rv.c == irc::IN_PREFETCH_READ {
                    switch loc {
                        0 => SYS_PREFETCH_RNTA,
                        1 => SYS_PREFETCH_R2,
                        2 => SYS_PREFETCH_R1,
                        _ => SYS_PREFETCH_R0,
                    }
                } else {
                    switch loc {
                        0 => SYS_PREFETCH_WNTA,
                        1 => SYS_PREFETCH_W2,
                        2 => SYS_PREFETCH_W1,
                        _ => SYS_PREFETCH_W0,
                    }
                };
                let _ = self.inst(O_SYS, T_NONE, op, a, VNONE, VNONE);
                return true;
            }
            if rv.c == irc::IN_SFENCE {
                let _ = self.inst(O_SYS, T_NONE, SYS_SFENCE, VNONE, VNONE, VNONE);
                return true;
            }
            if rv.c == irc::IN_ASM {
                return self.asm_stmt(c, b, rv);
            }
            if rv.c == irc::IN_VA_START || rv.c == irc::IN_VA_END {
                let a = self.place_addr(c, b, s.place);
                if a == VNONE {
                    return false;
                }
                let _ = self.inst(ast::pick(rv.c == irc::IN_VA_START, O_VASTART, O_VAEND), T_NONE, 0, a, VNONE, VNONE);
                return true;
            }
        }
        let pty = b.place(s.place).ty;
        let mut ti = TyI { cls: 0 };
        if pty == TYPE_NONE {
            // A place of an untyped local: the type its walk ends at.
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, s.place, &mut p) || b.local(b.place(s.place).base).ty != TYPE_NONE {
                return self.fail("untyped-place");
            }
            ti = p.ti;
        } else if !self.ty(c, b.module, pty, &mut ti) {
            return false;
        }
        if ti.cls == VC_ZST {
            // A vector store has no value but its effect.
            if rv.kind == irc::RV_SIMD && irc::simd_op(rv.c).effect != irc::SM_NONE {
                return self.simd(c, b, rv, ti, VNONE) != VNONE || self.err.len() == 0;
            }
            return true;
        }
        if rv.kind == irc::RV_USE {
            let op = b.operand(rv.a);
            if op.kind == irc::OP_CONST && b.constant(op.data).kind == irc::CK_UNIT {
                return true;
            }
            if op.kind != irc::OP_CONST && op.ty != TYPE_NONE {
                let mut rm = b.module;
                let mut rt = TYPE_NONE;
                if Lower::resolved(c, b.module, op.ty, &mut rm, &mut rt).kind == TypeKind::TYPE_NEVER {
                    return true;
                }
            }
        }
        if ti.cls == VC_SCALAR {
            self.hint = ti;
            let mut v = self.rvalue(c, b, s.rvalue, ti);
            if v == VNONE {
                return self.fail("rvalue-value");
            }
            // C's implicit conversion at the assignment.
            let st = if rv.kind == irc::RV_USE {
                Lower::op_ty(b, rv.a)
            } else {
                rv.target
            };
            v = self.fit(v, ti.mty, st != TYPE_NONE && Lower::signed(c, b.module, st));
            let mut p = PlaceRef { kind: 0 };
            return self.place(c, b, s.place, &mut p) && self.write(c, p, v);
        }
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, s.place, &mut p) {
            return false;
        }
        if p.kind != PR_MEM {
            return self.fail("memory-place");
        }
        // Built in place unless the rvalue may read the destination.
        if self.direct(b, s.place, s.rvalue) {
            return self.rvalue_into(c, b, s.rvalue, p.addr, ti, pty);
        }
        let t = self.new_slot(ti);
        if !self.rvalue_into(c, b, s.rvalue, t, ti, pty) {
            return false;
        }
        if !self.copy_small_agg(c, b.module, pty, p.addr, t, ti, false, p.packed, false) {
            self.memcpy(p.addr, t, ti.size);
        }
        return true;
    }

    // Whether rvalue `rid` can build straight into place `pid`: a whole local whose address never
    // escapes and that no operand reads.
    const fn direct(self: &Self, b: &irc::CoreBody, pid: u32, rid: u32) bool {
        let pl = b.place(pid);
        if pl.proj_len != 0 || self.escaped[pl.base as usize] || self.li[pl.base as usize].kind != LK_MEM {
            return false;
        }
        let rv = b.rvalue(rid);
        if rv.kind == irc::RV_USE {
            return true; // a copy, overlapping or not
        }
        let mut lo: u32 = 0;
        let mut n: u32 = 0;
        if rv.kind == irc::RV_AGGREGATE || rv.kind == irc::RV_CLOSURE {
            lo = rv.a;
            n = rv.b;
        } else if rv.kind == irc::RV_REPEAT || rv.kind == irc::RV_CAST || rv.kind == irc::RV_DYN {
            return !Lower::reads(b, rv.a, pl.base);
        } else if rv.kind == irc::RV_SLICE {
            return b.place(rv.a).base != pl.base;
        } else if rv.kind == irc::RV_BINARY {
            return !Lower::reads(b, rv.a, pl.base) && !Lower::reads(b, rv.b, pl.base);
        }
        for i in 0..n {
            let opid = b.oper_arg((lo + i) as usize);
            if opid != irc::IR_NONE && Lower::reads(b, opid, pl.base) {
                return false;
            }
        }
        return true;
    }

    // Whether operand `opid` reads local `l`.
    const fn reads(b: &irc::CoreBody, opid: u32, l: u32) bool {
        let op = b.operand(opid);
        return op.kind != irc::OP_CONST && b.place(op.data).base == l;
    }

    // A preemption tick: the counter goes down on every path (`TICK_STEP`), and the runtime's check runs
    // each time it reaches 0, so no path merges two counts and the join holds no counter. The
    // combined form also asks for a pending cancellation (its result, 0 on the hot path, which passes the
    // cold path through memory).
    fn tick(self: &mut Self, cancel: bool) Value {
        if self.spc == NONE {
            return self.iconst(T_I32, 0);
        }
        let n = self.read_var(self.spc, self.cur);
        let step = self.iconst(T_I32, TICK_STEP);
        let m = self.arith(O_SUB, n, step);
        self.write_var(self.spc, m);
        let z = self.zero(T_I32);
        let r = if cancel {
            let t = self.new_slot(TyI { cls: VC_SCALAR, mty: T_I32, size: 4, align: 4 });
            self.store(z, t, 0, false);
            t
        } else {
            VNONE
        };
        let hit = self.icmp(C_EQ, m, z);
        let cold = self.block();
        self.b.blocks.index_mut(cold as usize).flags = BLOCK_UNLIKELY;
        let join = self.block();
        self.br(hit, cold, join);
        self.b.begin(cold);
        let none: []Value = [];
        let nt: []u32 = [];
        let _ = self.call_sym("__sc_preempt_check", none, nt, T_I32);
        if cancel {
            let cr = self.call_sym("__sc_cancel_tick", none, nt, T_I32);
            self.store(cr, r, 0, false);
        }
        self.jmp(join);
        self.b.begin(join);
        if !cancel {
            return z;
        }
        let rv = self.load(T_I32, r, 0, false);
        self.tick_val = rv;
        return rv;
    }
}

extend Lower {
    // ---- Terminators ----

    fn goto(self: &mut Self, to: u32) {
        let e = self.edge(self.lblk[to as usize], self.cur, to);
        let _ = self.inst(O_JMP, T_NONE, 0, e, VNONE, VNONE);
    }

    fn term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, blk: u32, t: irc::Terminator) bool {
        let k = t.kind;
        if k == irc::TM_GOTO {
            self.goto(t.t0);
            return true;
        }
        if k == irc::TM_SWITCH {
            return self.switch_term(c, b, t);
        }
        if k == irc::TM_CALL {
            return self.call_term(c, b, t);
        }
        if k == irc::TM_RETURN {
            return self.ret(c, b, t);
        }
        if k == irc::TM_DROP {
            if !self.drop_term(c, b, t) {
                return false;
            }
            self.goto(t.t0);
            return true;
        }
        if k == irc::TM_ASSERT {
            return self.assert_term(c, b, t);
        }
        if k == irc::TM_UNREACHABLE {
            self.abort();
            return true;
        }
        let _ = blk;
        return self.fail("terminator");
    }

    // `abort()`: the end of a path that cannot be reached, or of a function that does not return.
    fn abort(self: &mut Self) {
        let none: []Value = [];
        let nt: []u32 = [];
        let _ = self.call_sym("abort", none, nt, T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
    }

    // Whether a block that returns follows core block `from` on a path that does not take the edge from
    // the block being lowered to its successor `not`.
    fn returns_past(self: &mut Self, b: &irc::CoreBody, from: u32, not: u32) bool {
        if self.ls.rp_seen.len() < b.blocks_len() {
            fill(&mut self.ls.rp_seen, b.blocks_len(), false);
        }
        self.ls.rp_work.truncate(0);
        self.ls.rp_work.push(from);
        self.ls.rp_seen[from as usize] = true;
        let mut found = false;
        let mut at: usize = 0;
        // Each block enters the list once.
        while at < self.ls.rp_work.len() && !found {
            let k = self.ls.rp_work[at];
            at += 1;
            found = b.block(k).term.kind == irc::TM_RETURN;
            for e in self.sat[k as usize]..self.sat[k as usize + 1] {
                let x = self.sl[e as usize];
                if !self.ls.rp_seen[x as usize] && (k != self.cur || x != not) {
                    self.ls.rp_seen[x as usize] = true;
                    self.ls.rp_work.push(x);
                }
            }
        }
        for q in 0..self.ls.rp_work.len() {
            self.ls.rp_seen[self.ls.rp_work[q] as usize] = false;
        }
        return found;
    }

    fn switch_term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        let mut v = self.operand(c, b, t.a);
        if v == VNONE {
            return self.fail("switch-operand");
        }
        if self.vty(v) == T_PTR {
            v = self.int_to(v, self.ptr_int(), false);
        }
        let ty = b.operand(t.a).ty;
        if t.sw_len == 1 && ty != TYPE_NONE && Lower::builtin(c, b.module, ty) == BuiltinType::BT_BOOL {
            // A bool's one case: a two-way branch, which the code generator fuses with its comparison.
            let pr = b.switch_pair(t.sw_start as usize);
            let to = pr as u32;
            let ec = self.edge(self.lblk[to as usize], self.cur, to);
            let ed = self.edge(self.lblk[t.t0 as usize], self.cur, t.t0);
            // A hinted condition: the side it makes rare is unlikely. Not a side every return passes
            // through after the branch (a loop's one exit): it runs as often as the branch's function
            // returns.
            let (yes, no) = if pr >> 32 == 0 {
                (t.t0, to)
            } else {
                (to, t.t0)
            };
            let mut rare = NONE;
            for q in 0..self.hints.len() {
                if (self.hints[q] >> 1) as u32 == v {
                    let (r, warm) = if (self.hints[q] & 1) != 0 {
                        (no, yes)
                    } else {
                        (yes, no)
                    };
                    if yes != no && self.lblk[r as usize] != NONE && self.returns_past(b, warm, r) {
                        rare = r;
                    }
                    break;
                }
            }
            // The rare side's block when the branch alone enters it; else an unlikely block of the edge's
            // own, which jumps on: the mark is the edge's, not the block's the other edges enter too.
            let mut own = NONE;
            if rare != NONE && self.npred[rare as usize + 1] - self.npred[rare as usize] == 1 {
                self.b.blocks.index_mut(self.lblk[rare as usize] as usize).flags |= BLOCK_UNLIKELY;
            } else if rare != NONE {
                own = self.block();
                self.b.blocks.index_mut(own as usize).flags = BLOCK_UNLIKELY;
            }
            let (bc, bd) = if own == NONE {
                (ec, ed)
            } else if rare == to {
                (self.edge(own, NONE, NONE), ed)
            } else {
                (ec, self.edge(own, NONE, NONE))
            };
            if pr >> 32 == 0 {
                let _ = self.inst(O_BR, T_NONE, 0, v, bd, bc);
            } else {
                let _ = self.inst(O_BR, T_NONE, 0, v, bc, bd);
            }
            if own != NONE {
                self.b.begin(own);
                let _ = self.inst(O_JMP, T_NONE, 0, ast::pick(rare == to, ec, ed), VNONE, VNONE);
            }
            return true;
        }
        let signed = ty != TYPE_NONE && Lower::signed(c, b.module, ty);
        if t.sw_len == 1 {
            // One case (an enum's tag tested once): a branch on the equality.
            let pr = b.switch_pair(t.sw_start as usize);
            let mut cv = (pr >> 32) as i64;
            if cv >= 2147483648 && signed {
                cv -= 4294967296;
            }
            let to = pr as u32;
            let ec = self.edge(self.lblk[to as usize], self.cur, to);
            let ed = self.edge(self.lblk[t.t0 as usize], self.cur, t.t0);
            let eq = if cv == 1 && v == self.tick_val {
                self.icmp(C_NE, v, self.iconst(self.vty(v), 0))
            } else {
                self.icmp(C_EQ, v, self.iconst(self.vty(v), cv as u64))
            };
            let _ = self.inst(O_BR, T_NONE, 0, eq, ec, ed);
            return true;
        }
        let w0 = self.b.words.len() as u32;
        let mut es = Vector::<u32>::new();
        for k in 0..t.sw_len {
            let pr = b.switch_pair((t.sw_start + k) as usize);
            let mut cv = (pr >> 32) as i64;
            if cv >= 2147483648 && signed {
                cv -= 4294967296;
            }
            self.b.words.push(cv as u64);
            let to = pr as u32;
            es.push(self.edge(self.lblk[to as usize], self.cur, to));
        }
        if t.proved == irc::CP_SW_COVERED {
            let ub = self.block();
            self.b.blocks.index_mut(ub as usize).flags = BLOCK_COLD;
            es.push(self.edge(ub, NONE, NONE));
            let el = self.b.pool_list(es[0..es.len()]);
            let _ = self.inst(O_SWITCH, T_NONE, t.sw_len as u16, v, w0, el);
            self.b.begin(ub);
            let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        es.push(self.edge(self.lblk[t.t0 as usize], self.cur, t.t0));
        let el = self.b.pool_list(es[0..es.len()]);
        let _ = self.inst(O_SWITCH, T_NONE, t.sw_len as u16, v, w0, el);
        return true;
    }

    // Resolve a 1- or 2-level struct field fact (`f_idx`, `sub_idx`) into a `FieldAt` with cumulative offset.
    // Bit 31 set encodes a named field's declaration `NodeId` (`FieldAt.node`); clear encodes `FieldAt.idx`.
    fn resolve_field_fact_at(self: &mut Self, c: &mut cbe::CEmit, flds: &Vector<FieldAt>, f_idx: u32, sub_idx: u32) (
        bool,
        FieldAt
    ) {
        let mut f_ix = flds.len();
        let f_by_node = (f_idx & 0x80000000u32) != 0;
        let f_key = f_idx & 0x7FFFFFFFu32;
        for q in 0..flds.len() {
            if f_by_node && flds[q].node == f_key || !f_by_node && flds[q].idx == f_idx {
                f_ix = q;
                break;
            }
        }
        if f_ix >= flds.len() {
            return false, FIELD_NONE;
        }
        let mut fa = flds[f_ix];
        if sub_idx == irc::IR_NONE {
            if fa.mty == T_NONE && fa.t != TYPE_NONE {
                let err0 = self.err;
                let mut ti = TyI { cls: 0 };
                if self.ty(c, fa.m, fa.t, &mut ti) && ti.cls == VC_SCALAR {
                    fa.mty = ti.mty;
                }
                self.err = err0;
            }
            return true, fa;
        }
        let mut sub_flds = self.take_fields();
        let ok = self.fields_of(c, fa.m, fa.t, &mut sub_flds);
        let mut res = FIELD_NONE;
        let mut found = false;
        if ok {
            let s_by_node = (sub_idx & 0x80000000u32) != 0;
            let s_key = sub_idx & 0x7FFFFFFFu32;
            for q in 0..sub_flds.len() {
                if s_by_node && sub_flds[q].node == s_key || !s_by_node && sub_flds[q].idx == sub_idx {
                    res = sub_flds[q];
                    res.off += fa.off;
                    res.packed = res.packed || fa.packed;
                    if res.mty == T_NONE && res.t != TYPE_NONE {
                        let err0 = self.err;
                        let mut ti = TyI { cls: 0 };
                        if self.ty(c, res.m, res.t, &mut ti) && ti.cls == VC_SCALAR {
                            res.mty = ti.mty;
                        }
                        self.err = err0;
                    }
                    found = true;
                    break;
                }
            }
        }
        self.give_fields(sub_flds);
        return found, res;
    }

    // Lower proved struct invariant field facts (`b.field_facts`) into zero-instruction `Body.field_ranges`
    // and `Body.field_rels` metadata (falling back to entry `O_ASSUME` only for `FFK_FIELD_REM_ZERO`).
    fn emit_field_facts(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, b0: u32, pl: &Vector<u32>) {
        let mut flds = self.take_fields();
        let mut last_param: u32 = NONE;
        let mut last_pk: usize = pl.len();
        let mut last_rm: ModuleId = 0;
        let mut last_rt: TypeId = TYPE_NONE;
        let mut last_ok = false;
        for fi in 0..b.field_facts.len() {
            let ff = b.field_facts[fi];
            if ff.param != last_param {
                last_param = ff.param;
                last_pk = pl.len();
                last_rm = 0;
                last_rt = TYPE_NONE;
                last_ok = false;
                for k in 0..pl.len() {
                    if pl[k] == ff.param {
                        last_pk = k;
                        break;
                    }
                }
                if last_pk < pl.len() && last_pk as u64 < FREL_K_MASK {
                    let base = self.b.param(b0, last_pk as u32);
                    if self.vty(base) == T_PTR {
                        let mut sty = b.local(ff.param).ty;
                        let (mut rm, mut rt) = (b.module, TYPE_NONE);
                        let y0 = Lower::resolved(c, b.module, sty, &mut rm, &mut rt);
                        if y0.kind == TypeKind::TYPE_REFERENCE {
                            sty = y0.as_data.elem;
                            let _ = Lower::resolved(c, rm, sty, &mut rm, &mut rt);
                        }
                        flds.truncate(0);
                        last_rm = rm;
                        last_rt = rt;
                        last_ok = self.fields_of(c, rm, rt, &mut flds);
                    }
                }
            }
            if !last_ok {
                continue;
            }
            let pk = last_pk as u32;
            let (ok1, fa1) = self.resolve_field_fact_at(c, &flds, ff.f1, ff.sub1);
            if !ok1 {
                continue;
            }
            if fa1.mty == T_NONE || fa1.mty == T_I128 || is_vec(fa1.mty) || is_float(fa1.mty) {
                continue;
            }
            if ff.kind == irc::FFK_FIELD_NONNULL && fa1.mty == T_PTR {
                let nhead = pk as u64 << 40 | fa1.off as u64 << 8 | T_PTR as u64 << 1;
                let mut found = false;
                for x in 0..self.b.field_ranges.len() / 3 {
                    if self.b.field_ranges[3 * x] == nhead {
                        found = true;
                        break;
                    }
                }
                if !found {
                    self.b.field_ranges.push(nhead);
                    self.b.field_ranges.push(1);
                    self.b.field_ranges.push(u64::MAX);
                }
            } else if ff.kind == irc::FFK_FIELD_CMP_FIELD && is_int(fa1.mty) {
                let (ok2, fa2) = self.resolve_field_fact_at(c, &flds, ff.f2, ff.sub2);
                if ok2 && fa2.mty == fa1.mty && fa1.off as u64 <= FREL_OFF_MASK && fa2.off as u64 <= FREL_OFF_MASK {
                    let sg1 = Lower::signed(c, fa1.m, fa1.t);
                    let sg2 = Lower::signed(c, fa2.m, fa2.t);
                    let op = ff.op as tt::TokenType;
                    let eq_op = op == tt::TokenType::EqualEqual || op == tt::TokenType::BangEqual;
                    if sg1 == sg2 || eq_op {
                        let (mut off1, mut off2, mut rop) = (fa1.off, fa2.off, 255u64);
                        if op == tt::TokenType::EqualEqual {
                            rop = REL_EQ;
                        } else if op == tt::TokenType::BangEqual {
                            rop = REL_NE;
                        } else if op == tt::TokenType::LessThan {
                            rop = REL_LT;
                        } else if op == tt::TokenType::LessThanEqual {
                            rop = REL_LE;
                        } else if op == tt::TokenType::GreaterThan {
                            off1 = fa2.off;
                            off2 = fa1.off;
                            rop = REL_LT;
                        } else if op == tt::TokenType::GreaterThanEqual {
                            off1 = fa2.off;
                            off2 = fa1.off;
                            rop = REL_LE;
                        }
                        if rop <= REL_LE {
                            let w0 = FREL_IS_FIELD | pk as u64 << FREL_K_SHIFT | off1 as u64 << FREL_OFF_SHIFT | fa1.mty as u64 << 9 | sg1 as u64 << 8 | rop;
                            let w1 = FREL_IS_FIELD | pk as u64 << FREL_K_SHIFT | off2 as u64 << FREL_OFF_SHIFT;
                            let mut dup = false;
                            for x in 0..self.b.field_rels.len() / 2 {
                                if self.b.field_rels[2 * x] == w0 && self.b.field_rels[2 * x + 1] == w1 {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                self.b.field_rels.push(w0);
                                self.b.field_rels.push(w1);
                            }
                        }
                    }
                }
            } else if ff.kind == irc::FFK_FIELD_CMP_CONST && is_int(fa1.mty) {
                let sg1 = Lower::signed(c, fa1.m, fa1.t);
                let w = type_bits(fa1.mty, self.pkg.ptr_bytes);
                let op = ff.op as tt::TokenType;
                let mut ok = false;
                let (mut lo, mut hi) = (0u64, 0u64);
                if sg1 {
                    let smin = sign_extend(1u64 << (w - 1) as u64, w);
                    let smax = ((1u64 << (w - 1) as u64) - 1) as i64;
                    let sv = sign_extend(ff.val, w);
                    if op == tt::TokenType::EqualEqual {
                        lo = sv as u64;
                        hi = sv as u64;
                        ok = true;
                    } else if op == tt::TokenType::LessThan && sv > smin {
                        lo = smin as u64;
                        hi = (sv - 1) as u64;
                        ok = true;
                    } else if op == tt::TokenType::LessThanEqual {
                        lo = smin as u64;
                        hi = sv as u64;
                        ok = true;
                    } else if op == tt::TokenType::GreaterThan && sv < smax {
                        lo = (sv + 1) as u64;
                        hi = smax as u64;
                        ok = true;
                    } else if op == tt::TokenType::GreaterThanEqual {
                        lo = sv as u64;
                        hi = smax as u64;
                        ok = true;
                    }
                } else {
                    let umax = mask_of(w);
                    let uv = ff.val & umax;
                    if op == tt::TokenType::EqualEqual {
                        lo = uv;
                        hi = uv;
                        ok = true;
                    } else if op == tt::TokenType::LessThan && uv > 0 {
                        lo = 0;
                        hi = uv - 1;
                        ok = true;
                    } else if op == tt::TokenType::LessThanEqual {
                        lo = 0;
                        hi = uv;
                        ok = true;
                    } else if op == tt::TokenType::GreaterThan && uv < umax {
                        lo = uv + 1;
                        hi = umax;
                        ok = true;
                    } else if op == tt::TokenType::GreaterThanEqual {
                        lo = uv;
                        hi = umax;
                        ok = true;
                    } else if op == tt::TokenType::BangEqual && uv == 0 {
                        lo = 1;
                        hi = umax;
                        ok = true;
                    }
                }
                if ok {
                    let nhead = pk as u64 << 40 | fa1.off as u64 << 8 | fa1.mty as u64 << 1 | sg1 as u64;
                    let mut merged = false;
                    for x in 0..self.b.field_ranges.len() / 3 {
                        if self.b.field_ranges[3 * x] == nhead {
                            let olo = self.b.field_ranges[3 * x + 1];
                            let ohi = self.b.field_ranges[3 * x + 2];
                            if sg1 {
                                let nlo = (olo as i64).max(lo as i64);
                                let nhi = (ohi as i64).min(hi as i64);
                                if nlo <= nhi {
                                    self.b.field_ranges[3 * x + 1] = nlo as u64;
                                    self.b.field_ranges[3 * x + 2] = nhi as u64;
                                }
                            } else {
                                let nlo = olo.max(lo);
                                let nhi = ohi.min(hi);
                                if nlo <= nhi {
                                    self.b.field_ranges[3 * x + 1] = nlo;
                                    self.b.field_ranges[3 * x + 2] = nhi;
                                }
                            }
                            merged = true;
                            break;
                        }
                    }
                    if !merged {
                        self.b.field_ranges.push(nhead);
                        self.b.field_ranges.push(lo);
                        self.b.field_ranges.push(hi);
                    }
                }
            } else if ff.kind == irc::FFK_FIELD_LE_DIV_TPARAM && is_int(fa1.mty) && !Lower::signed(c, fa1.m, fa1.t) && last_rt != TYPE_NONE {
                let (grm, grt) = self.grounded(c, last_rm, last_rt);
                let gy = *Lower::ast(c, grm).type_at(grt);
                if gy.kind == TypeKind::TYPE_INSTANCE {
                    let it = *Lower::ast(c, grm).instance(gy.as_data.inst);
                    if ff.f2 as usize < it.n as usize {
                        let targ = it.args[ff.f2 as usize];
                        let err0 = self.err;
                        let mut ti = TyI { cls: 0 };
                        let ok_t = self.ty(c, grm, targ, &mut ti);
                        self.err = err0;
                        if ok_t && ti.cls != VC_ZST && ti.size != 0 {
                            let umax = mask_of(type_bits(fa1.mty, self.pkg.ptr_bytes));
                            let hi = (ff.val & umax) / ti.size as u64;
                            if hi < umax {
                                let nhead = pk as u64 << 40 | fa1.off as u64 << 8 | fa1.mty as u64 << 1;
                                let mut merged = false;
                                for x in 0..self.b.field_ranges.len() / 3 {
                                    if self.b.field_ranges[3 * x] == nhead {
                                        let ohi = self.b.field_ranges[3 * x + 2];
                                        let nhi = ohi.min(hi);
                                        if self.b.field_ranges[3 * x + 1] <= nhi {
                                            self.b.field_ranges[3 * x + 2] = nhi;
                                        }
                                        merged = true;
                                        break;
                                    }
                                }
                                if !merged {
                                    self.b.field_ranges.push(nhead);
                                    self.b.field_ranges.push(0);
                                    self.b.field_ranges.push(hi);
                                }
                            }
                        }
                    }
                }
            } else if ff.kind == irc::FFK_FIELD_REM_ZERO && is_int(fa1.mty) && ff.val > 1 {
                let base = self.b.param(b0, pk);
                let v1 = self.load_tagged(fa1.mty, base, fa1.off, fa1.packed, tbaa_of(fa1.mty));
                let sg1 = Lower::signed(c, fa1.m, fa1.t);
                let kv = self.iconst(fa1.mty, ff.val);
                let rem = self.arith(ast::pick(sg1, O_SREM, O_UREM), v1, kv);
                let z = self.iconst(fa1.mty, 0);
                let cmp = self.icmp(C_EQ, rem, z);
                let _ = self.inst(O_ASSUME, T_NONE, AK_COND, cmp, VNONE, VNONE);
            }
        }
        self.give_fields(flds);
    }

    fn ret(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        if self.noret && t.args_len != irc::RET_CANCEL {
            self.abort();
            return true;
        }
        if b.returns != 1 || self.li[0].ti.cls != VC_SCALAR {
            let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        if t.args_len == irc::RET_CANCEL {
            // A cancellation return: the caller, unwinding too, never reads the value.
            let z = self.zero(self.li[0].ti.mty);
            let _ = self.inst(O_RET, T_NONE, 0, z, VNONE, VNONE);
            return true;
        }
        let info = self.li[0];
        let v = if info.kind == LK_VAR {
            self.read_var(info.var, self.cur)
        } else {
            self.load(info.ti.mty, info.addr, 0, false)
        };
        let _ = c;
        let _ = self.inst(O_RET, T_NONE, 0, v, VNONE, VNONE);
        return true;
    }

    // `assert`: on failure, the runtime's report of the assertion's text and location.
    fn assert_term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        let cond = self.operand(c, b, t.a);
        if cond == VNONE {
            return self.fail("assert-operand");
        }
        if t.proved == irc::CP_ASSUME {
            if self.vty(cond) == T_I8 {
                let _ = self.inst(O_ASSUME, T_NONE, AK_COND, cond, VNONE, VNONE);
            }
            self.goto(t.t0);
            return true;
        }
        let fail = self.block();
        self.b.blocks.index_mut(fail as usize).flags = BLOCK_COLD;
        let eo = self.edge(self.lblk[t.t0 as usize], self.cur, t.t0);
        let ef = self.edge(fail, NONE, NONE);
        let _ = self.inst(O_BR, T_NONE, 0, cond, eo, ef);
        self.b.begin(fail);
        let pk = Lower::p(c);
        let src = pk.modules.at(b.module as usize).source.as_str();
        let mut head = String::from_str("assertion failed: `");
        let msg = t.args_len == 1;
        if t.args_len == 4 {
            let l = b.constant(b.operand(b.oper_arg((t.args_start + 2) as usize)).data);
            let r = b.constant(b.operand(b.oper_arg((t.args_start + 3) as usize)).data);
            if t.sw_len == 4 || t.sw_len == 5 {
                head.push_str("allocs(");
                push_src(src.slice(l.raw.start as usize, l.raw.end as usize), &mut head);
                if t.sw_len == 4 {
                    head.push_str(") <= 0");
                } else {
                    head.push_str(") <= ");
                    push_src(src.slice(r.raw.start as usize, r.raw.end as usize), &mut head);
                }
            } else {
                push_src(src.slice(l.raw.start as usize, l.raw.end as usize), &mut head);
                head.push_str(ast::pick(t.sw_len == 2, " == ", " != "));
                push_src(src.slice(r.raw.start as usize, r.raw.end as usize), &mut head);
            }
        } else {
            push_src(src.slice(t.span.start as usize, t.span.end as usize), &mut head);
        }
        head.push_str(ast::pick(msg, "`: ", "`"));
        let mut tail = String::from_str("\n  at ");
        tail.push_str(pk.assert_file(b.module as usize));
        tail.push_str(":");
        tail.push_u64(self.b.lines[self.loc as usize].line);
        tail.push_str("\n");
        if t.args_len == 4 {
            // `assert_eq`/`assert_ne`: the operands, as C prints them (`__sc_assert_vals`).
            head.push_str("\n");
            let hv = self.cstr(&head);
            let tv = self.cstr(tail.as_str().slice(1, tail.len()));
            let mut kind: u64 = 0;
            let mut w: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
            for k in 0..2u32 {
                let opid = b.oper_arg((t.args_start + k) as usize);
                let ot = b.operand(opid).ty;
                let bt = Lower::builtin(c, b.module, ot);
                let mut v = VNONE;
                let mut n = self.iconst(T_I64, 0);
                if bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64 || Lower::is_int_bt(
                    bt,
                ) {
                    v = self.operand(c, b, opid);
                    if v == VNONE {
                        return false;
                    }
                    if bt == BuiltinType::BT_BOOL {
                        kind = 4;
                        v = self.int_to(v, T_I64, false);
                    } else if bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64 {
                        kind = 3;
                        if bt == BuiltinType::BT_F32 {
                            v = self.inst(O_FPEXT, T_F64, 0, v, VNONE, VNONE);
                        }
                        v = self.inst(O_BITCAST, T_I64, 0, v, VNONE, VNONE);
                    } else {
                        let sg = Lower::signed(c, b.module, ot);
                        kind = ast::pick(sg, 1u64, 2u64);
                        v = self.int_to(v, T_I64, sg);
                    }
                } else if Lower::is_str(c, b.module, ot) {
                    kind = 5;
                    let strt = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * self.pkg.ptr_bytes, align: self.pkg.ptr_bytes };
                    let sa = self.operand_addr(c, b, opid, strt);
                    if sa == VNONE {
                        return false;
                    }
                    v = self.int_to(self.load(T_PTR, sa, 0, false), T_I64, false);
                    n = self.int_to(self.load(self.ptr_int(), sa, self.pkg.ptr_bytes, false), T_I64, false);
                } else {
                    v = self.iconst(T_I64, 0);
                }
                w[(2 * k) as usize] = v;
                w[(2 * k + 1) as usize] = n;
            }
            let kv = self.iconst(T_I32, kind);
            let vargs: []Value = [hv, kv, w[0], w[1], w[2], w[3], tv];
            let vtys: []u32 = [
                T_PTR as u32,
                T_I32 as u32,
                T_I64 as u32,
                T_I64 as u32,
                T_I64 as u32,
                T_I64 as u32,
                T_PTR as u32,
            ];
            let _ = self.call_sym("__sc_assert_vals", vargs, vtys, T_NONE);
            let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        let hp = self.cstr(&head);
        let tp = self.cstr(&tail);
        let mut mp = self.iconst(T_PTR, 0);
        let mut ml = self.zero(self.ptr_int());
        if msg {
            let strt = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * self.pkg.ptr_bytes, align: self.pkg.ptr_bytes };
            let sa = self.operand_addr(c, b, b.oper_arg(t.args_start as usize), strt);
            if sa == VNONE {
                return false;
            }
            mp = self.load(T_PTR, sa, 0, false);
            ml = self.load(self.ptr_int(), sa, self.pkg.ptr_bytes, false);
        }
        let args: []Value = [hp, mp, ml, tp];
        let tys: []u32 = [T_PTR as u32, T_PTR as u32, self.ptr_int() as u32, T_PTR as u32];
        let _ = self.call_sym("__sc_assert_fail", args, tys, T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    // A scheduled drop: the free glue of the value at the place (its flag first, when guarded), a dyn
    // value's table entry, each element of an array.
    fn drop_term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        let pl = b.place(t.a);
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, pl.ty, &mut rm, &mut rt);
        let is_ptr = y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE;
        let uk = Lower::ast(c, b.module).type_at(pl.ty).kind;
        if is_ptr && uk != TypeKind::TYPE_POINTER && uk != TypeKind::TYPE_REFERENCE {
            // A generic value that is a reference in this instance owns nothing (the C emitter's
            // `drop_emits_nothing`); a drop through a place typed as a pointer frees the pointee.
            return true;
        }
        let mut em = rm;
        let mut et = rt;
        if is_ptr && !c.mg.resolve(rm, y.as_data.elem, &mut em, &mut et) {
            return true;
        }
        if is_ptr && !c.is_destructible(em, et) {
            return true;
        }
        if !is_ptr && (y.kind == TypeKind::TYPE_DYN && !y.dyn_owns() || y.kind != TypeKind::TYPE_DYN && !c.is_destructible(
            rm,
            rt,
        )) {
            return true;
        }
        if y.kind == TypeKind::TYPE_BUILTIN {
            return true;
        }
        let mut join = NONE;
        if t.args_len == 1 {
            // A drop guarded by its move flag.
            let fl = self.li[t.args_start as usize];
            let f = if fl.kind == LK_VAR {
                self.read_var(fl.var, self.cur)
            } else {
                self.load(T_I8, fl.addr, 0, false)
            };
            let body = self.block();
            join = self.block();
            self.br(f, body, join);
            self.b.begin(body);
        }
        let mut ok = true;
        if is_ptr {
            let p = self.place_addr_or_value(c, b, t.a);
            ok = p != VNONE && self.drop_at(c, em, et, p, 0);
        } else {
            let mut p = PlaceRef { kind: 0 };
            ok = self.place(c, b, t.a, &mut p) && self.drop_at(c, rm, rt, p.addr, 0);
        }
        if !ok {
            return false;
        }
        if join != NONE {
            self.jmp(join);
            self.b.begin(join);
        }
        return true;
    }

    // The value of pointer place `pid`.
    fn place_addr_or_value(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32) Value {
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, pid, &mut p) {
            return VNONE;
        }
        return self.read(c, p);
    }

    // Free the value of resolved type `(rm, rt)` at `addr`.
    fn drop_at(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, addr: Value, depth: u32) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        let pb = self.pkg.ptr_bytes;
        if y.kind == TypeKind::TYPE_DYN {
            if !y.dyn_owns() {
                return true; // a borrowed dyn
            }
            let d = self.load(T_PTR, addr, 0, false);
            let vt = self.load(T_PTR, addr, pb, false);
            let fp = self.load(T_PTR, vt, 0, false);
            let tys: []u32 = [T_PTR as u32];
            let sg = self.b.signature(tys, 1, false, T_NONE);
            let args: []Value = [d];
            let at = self.b.pool_list(args);
            let _ = self.inst(O_CALLIND, T_NONE, 1, fp, sg, at);
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let mut em = rm;
            let mut et = TYPE_NONE;
            if !c.mg.resolve(rm, y.as_data.arr.elem, &mut em, &mut et) || depth > 8 {
                return self.fail("drop-array");
            }
            let n = c.mg.arr_len(rm, &y);
            let mut ei = TyI { cls: 0 };
            if n < 0 || !self.ty(c, em, et, &mut ei) {
                return self.fail("drop-array");
            }
            // One element at a time, the counter in memory.
            let pi = self.ptr_int();
            let cnt = self.new_slot(TyI { cls: VC_SCALAR, mty: pi, size: pb, align: pb });
            let z = self.zero(pi);
            self.store(z, cnt, 0, false);
            let head = self.block();
            let body = self.block();
            let done = self.block();
            self.jmp(head);
            self.b.begin(head);
            let i = self.load(pi, cnt, 0, false);
            let lim = self.iconst(pi, n as u64);
            let more = self.icmp(C_ULT, i, lim);
            self.br(more, body, done);
            self.b.begin(body);
            let i2 = self.load(pi, cnt, 0, false);
            let ea = self.ptradd(addr, i2, ei.size, 0);
            if !self.drop_at(c, em, et, ea, depth + 1) {
                return false;
            }
            let i3 = self.load(pi, cnt, 0, false);
            let one = self.iconst(pi, 1);
            let nx = self.arith(O_ADD, i3, one);
            self.store(nx, cnt, 0, false);
            self.jmp(head);
            self.b.begin(done);
            return true;
        }
        let mut fs = String::new();
        let user = c.user_free_covers(rm, rt);
        if !c.mg.free_target(rm, rt, user, &mut fs) {
            return self.fail("drop-target");
        }
        if c.collect_demand {
            c.note_free(rm, rt, &fs);
        }
        let a = if c.mg.is_zst(rm, rt) {
            self.sentinel(c, rm, rt)
        } else {
            addr
        };
        let args: []Value = [a];
        let tys: []u32 = [T_PTR as u32];
        let _ = self.call_sym(&fs, args, tys, T_NONE);
        return true;
    }
}

// Append source text `t` of an assertion, cut at the C path's limit on a character boundary.
fn push_src(t: str, out: &mut String) {
    let mut n = t.len();
    if n > cbe::ASSERT_SRC_MAX {
        n = cbe::ASSERT_SRC_MAX;
        while n > 0 && (t.byte_at(n) & 0xC0) == 0x80 {
            n -= 1;
        }
    }
    out.push_str(t.slice(0, n));
}

extend Lower {
    // A call: a verified intrinsic as its LIR operation; a dyn receiver or a `dyn fn` through its
    // table; a closure directly, a capturing one with its env first; a function value indirectly; else
    // the symbol.
    fn call_term(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        if t.intr != irc::CI_NONE {
            if !self.intrinsic_call(c, b, t) {
                return false;
            }
            self.after_call(c, t);
            return true;
        }
        if t.proved == irc::CP_BOUNDS && t.callee.node != NODE_NONE {
            let r = self.proved_bounds_call(c, b, t);
            if r == 1 {
                self.after_call(c, t);
                return true;
            }
            if r == 2 {
                return false;
            }
        }
        let mut args = replace(&mut self.ls.ct_args, Vector::<Value>::new());
        let mut tys = replace(&mut self.ls.ct_tys, Vector::<u32>::new());
        let mut name = replace(&mut self.ls.ct_name, String::new());
        args.truncate(0);
        tys.truncate(0);
        name.clear();
        let ok = self.call_term_in(c, b, t, &mut args, &mut tys, &mut name);
        self.ls.ct_args = args;
        self.ls.ct_tys = tys;
        self.ls.ct_name = name;
        return ok;
    }

    // `call_term` with its argument values and types and the callee's name in the buffers it passes.
    fn call_term_in(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        t: irc::Terminator,
        args: &mut Vector<Value>,
        tys: &mut Vector<u32>,
        name: &mut String,
    ) bool {
        let mut fv = VNONE;
        // A dyn call's guard (`guarded_call`): the value's table, the one conformance's table and thunk.
        let mut gvt = VNONE;
        let mut gtab = VNONE;
        let mut gfn = VNONE;
        let mut goff: u32 = 0;
        let mut first: u32 = 0;
        let mut snapped = false; // `binds` holds the callee's bindings (`bind_callee`)
        let mut pcallee = t.callee;
        let mut nfixed = NONE;
        let mut variadic = t.is_variadic;
        let mut ext = false; // the callee is an extern declaration's (`Sym.ext`)
        let mut cold = false; // the callee is `@cold`
        let pb = self.pkg.ptr_bytes;
        let fat = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * pb, align: pb };
        if t.callee.node == NODE_NONE {
            let ct = b.operand(t.a).ty;
            let mut cm = b.module;
            let mut ctt = TYPE_NONE;
            let mut cenv: usize = 0;
            if !c.mg.resolve_env(b.module, ct, &mut cm, &mut ctt, &mut cenv) {
                cm = b.module;
                ctt = ct;
                cenv = c.mg.subs.len();
            }
            let mut cy = *Lower::ast(c, cm).type_at(ctt);
            if cy.fn_inst() {
                let h0 = c.mg.hide_from(cenv, cm, ctt);
                let mut gct = TYPE_NONE;
                if c.mg.ground(cm, ctt, b.module, &mut gct) {
                    cm = b.module;
                    ctt = gct;
                    cy = *Lower::ast(c, cm).type_at(ctt);
                }
                c.mg.unhide(h0);
            }
            self.ind_m = cm;
            self.ind_t = ctt;
            if cy.kind == TypeKind::TYPE_DYN {
                self.ind_t = Lower::ast(c, cm).dyn_fn_sig(&cy);
                let fa = self.operand_addr(c, b, t.a, fat);
                if fa == VNONE {
                    return false;
                }
                let d = self.load(T_PTR, fa, 0, false);
                let vt = self.load(T_PTR, fa, pb, false);
                fv = self.load(T_PTR, vt, pb, false);
                args.push(d);
                tys.push(T_PTR);
            } else if cy.kind == TypeKind::TYPE_FUNCTION && !cy.fn_sig() && Lower::ast(c, cy.module).closure_fact_ref(
                cy.as_data.decl,
            ).is_some() {
                // A closure's type names its body: a direct call, which the optimizer may inline.
                if !c.mg.closure_sym_ty(cm, &cy, name) {
                    return self.fail("closure-sym");
                }
                if Lower::closure_caps(c, cy) != 0 {
                    let mut ei = TyI { cls: 0 };
                    if !self.ty(c, cm, ctt, &mut ei) {
                        return false;
                    }
                    let ea = self.operand_addr(c, b, t.a, ei);
                    if ea == VNONE {
                        return false;
                    }
                    args.push(ea);
                    tys.push(T_PTR);
                }
            } else {
                fv = self.operand(c, b, t.a);
                if fv == VNONE {
                    return self.fail("callee-value");
                }
                // The callee may be code built apart (`DYN_OUT`).
                if c.mg.reaches_dyn(cm, ctt) {
                    self.dyn_use(DYN_OUT);
                }
            }
        } else {
            let mut om = b.module;
            let mut ot = TYPE_NONE;
            let mut stars: u32 = 0;
            let recv = c.dyn_recv_of(b, &t, &mut om, &mut ot, &mut stars);
            if recv != irc::IR_NONE {
                // The receiver's data pointer takes `self`; the method comes from the table.
                let mut fa = VNONE;
                if stars == 0 {
                    fa = self.operand_addr(c, b, recv, fat);
                } else {
                    fa = self.operand(c, b, recv);
                    for _ in 1..stars {
                        fa = self.load(T_PTR, fa, 0, false);
                    }
                }
                let slot = c.vt_slot(om, ot, t.callee);
                if fa == VNONE || slot == NONE {
                    return self.fail("dyn-call");
                }
                let mut stem = String::new();
                if !c.mg.dyn_stem(om, Lower::ast(c, om).type_at(ot), &mut stem) {
                    return self.fail("dyn-call");
                }
                self.dyn_use(dyn_key(ast::fnv(&stem), slot));
                let d = self.load(T_PTR, fa, 0, false);
                let vt = self.load(T_PTR, fa, pb, false);
                fv = self.load(T_PTR, vt, slot * pb, false);
                // The interface's one conformance: its table and thunk guard the call (`sole_slot`,
                // `guarded_call`); a `Free::free` call (slot 0) reads the table alone.
                let mut th = String::new();
                let mut tab = String::new();
                if slot >= 2 && c.sole_slot(om, ot, t.callee, &mut tab, &mut th) {
                    gvt = vt;
                    gtab = self.symaddr(&tab, SK_DATA);
                    gfn = self.symaddr(&th, SK_FUNC);
                    goff = slot * pb;
                }
                args.push(d);
                tys.push(T_PTR);
                first = 1;
            } else {
                // A generic callee's bindings come with its symbol (`bind_callee`).
                let ok = if self.generic_callee(c, t.callee) {
                    c.term_callee_sym_binds(b, &t, name, &mut self.binds, &mut snapped)
                } else {
                    c.term_callee_sym(b, &t, true, name)
                };
                if !ok {
                    return self.fail("callee-sym");
                }
                // An intrinsic the backend expands is a call of its name (`target::intrin`).
                let isa = tgt::isa(Lower::p(c).arch).name;
                if Lower::p(c).c_fns.contains(&(t.callee.module as u64 << 32 | t.callee.node as u64)) && !intrin::has(
                    isa,
                    name.as_str(),
                ) && intrin::lane_form(isa, name.as_str()) == 0 {
                    // Named as the extern block declares it.
                    let ca = Lower::ast(c, t.callee.module);
                    let nm = ca.at_const(ca.ext_name(t.callee.node)).as_data.name.text;
                    self.pend_c = "calls a function no object defines (a C header's `static` function, or an intrinsic the native backend lacks)";
                    self.pend_name = String::from_str(
                        Lower::p(c).modules.at(t.callee.module as usize).source.as_str().slice(
                            nm.start as usize,
                            nm.end as usize,
                        ),
                    );
                }
                if c.mg.in_interface(t.callee.module, t.callee.node) != NODE_NONE && c.mg.last_method_def.node != NODE_NONE {
                    pcallee = c.mg.last_method_def;
                }
            }
            let fd = Lower::ast(c, pcallee.module).at_const(pcallee.node);
            if fd.kind == NodeKind::NODE_FUNCTION && Lower::ast(c, pcallee.module).ext(pcallee.node).function.is_variadic() {
                variadic = true;
            }
            ext = fd.kind == NodeKind::NODE_FUNCTION && Lower::ast(c, pcallee.module).ext(pcallee.node).function.is_extern();
            cold = fd.kind == NodeKind::NODE_FUNCTION && Lower::ast(c, pcallee.module).attr_of(
                pcallee.node,
                AttrKind::ATTR_COLD,
            ) != null;
            if ext && c.mg.takes_secret(pcallee.module, pcallee.node) {
                self.mark_sec(name.as_str());
            }
            if ext && c.mg.sig_reaches_dyn(pcallee.module, pcallee.node) {
                self.dyn_use(DYN_OUT);
            }
            if fd.kind == NodeKind::NODE_FUNCTION && !ext {
                let s = self.pkg.symbol(name.as_str(), SK_FUNC);
                self.ref_attrs(c, s, pcallee.module, pcallee.node);
            }
        }
        // A generic callee's parameter types read the bindings of its instance (`arg_mode`); the
        // arguments read the caller's.
        self.bind_callee(c, b, &t, snapped);
        for i in first..t.args_len {
            let opid = b.oper_arg((t.args_start + i) as usize);
            if variadic && nfixed == NONE && t.callee.node != NODE_NONE {
                let fd = Lower::ast(c, pcallee.module).at_const(pcallee.node);
                if fd.kind == NodeKind::NODE_FUNCTION && i >= Lower::ast(c, pcallee.module).ext(pcallee.node).function.params.len {
                    nfixed = args.len() as u32;
                }
            }
            if !self.call_arg(c, b, t.callee, pcallee, i, opid, args, tys) {
                self.binds.clear();
                self.ind_t = TYPE_NONE;
                return false;
            }
        }
        self.binds.clear();
        self.ind_t = TYPE_NONE;
        if nfixed == NONE {
            nfixed = args.len() as u32;
        }
        // A call of a `@cold` function runs rarely: so does its block (`BLOCK_UNLIKELY`).
        if cold {
            let cb = self.b.current();
            self.b.blocks.index_mut(cb as usize).flags |= BLOCK_UNLIKELY;
        }
        // The result: one value or memory, or a pack of several.
        let mut ti = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
        let mut dty = TYPE_NONE;
        let mut dst = VNONE;
        let mut dplace = PlaceRef { kind: PR_ZST };
        if t.dests_len == 1 {
            let dp = b.dest_arg(t.dests_start as usize);
            dty = b.place(dp).ty;
            let ub = b.place(dp).base;
            if b.local(ub).ty == TYPE_NONE && b.place(dp).proj_len == 0 && self.upack.contains_key(&ub) {
                // Several results into an untyped local: its memory takes them; zero-sized ones return
                // nothing.
                let lt = (*self.upack.get(&ub).unwrap() >> 32) as u32;
                let sg = self.b.signature(tys[0..tys.len()], nfixed, variadic, ast::pick(lt == NONE, T_NONE, AGG | lt));
                if lt != NONE {
                    args.push(self.li[ub as usize].addr);
                }
                let at = self.b.pool_list(args[0..args.len()]);
                let _ = if fv != VNONE {
                    self.inst(O_CALLIND, T_NONE, args.len() as u16, fv, sg, at)
                } else {
                    let k = self.sym(name.as_str(), SK_FUNC);
                    self.inst(O_CALL, T_NONE, args.len() as u16, k, sg, at)
                };
                self.after_call(c, t);
                return true;
            }
            if dty == TYPE_NONE {
                return self.fail("untyped-dest");
            }
            if !self.ty(c, b.module, dty, &mut ti) {
                return false;
            }
            if ti.cls == VC_MEM {
                if !self.place(c, b, dp, &mut dplace) {
                    return false;
                }
                let pl = b.place(dp);
                // A local whose storage just became live holds no value an escaped pointer may read.
                let unseen = !self.escaped[pl.base as usize] || self.fresh == pl.base;
                // A result in registers comes in words (`result_words`): the call writes a temporary.
                if pl.proj_len == 0 && unseen && self.li[pl.base as usize].kind == LK_MEM && !Lower::moved_arg(
                    b,
                    &t,
                    pl.base,
                ) && !self.word_result(c, b.module, dty, ti, fv != VNONE || ext) {
                    dst = dplace.addr;
                }
            }
        } else if t.dests_len > 1 {
            let mut rtys = Vector::<TypeId>::new();
            for r in 0..t.dests_len {
                rtys.push(b.place(b.dest_arg((t.dests_start + r) as usize)).ty);
            }
            let saved = replace(&mut self.ret_off, Vector::<u32>::new());
            let lt = self.pack(c, b.module, &rtys);
            let offs = replace(&mut self.ret_off, saved);
            if lt == NONE {
                if self.err.len() != 0 {
                    return false;
                }
            } else {
                let pti = TyI {
                    cls: VC_MEM,
                    mty: T_NONE,
                    size: self.b.pool[lt as usize],
                    align: 1u32 << self.b.pool[lt as usize + 1],
                };
                let tmp = self.new_slot(pti);
                args.push(tmp);
                let sg = self.b.signature(tys[0..tys.len()], nfixed, variadic, AGG | lt);
                let at = self.b.pool_list(args[0..args.len()]);
                let _ = if fv != VNONE {
                    self.inst(O_CALLIND, T_NONE, args.len() as u16, fv, sg, at)
                } else {
                    let k = self.sym(name.as_str(), SK_FUNC);
                    self.inst(O_CALL, T_NONE, args.len() as u16, k, sg, at)
                };
                for r in 0..t.dests_len {
                    let dp = b.dest_arg((t.dests_start + r) as usize);
                    let mut ri = TyI { cls: 0 };
                    if !self.ty(c, b.module, rtys[r as usize], &mut ri) {
                        return false;
                    }
                    if ri.cls == VC_ZST {
                        continue;
                    }
                    let mut p = PlaceRef { kind: 0 };
                    if !self.place(c, b, dp, &mut p) {
                        return false;
                    }
                    if ri.cls == VC_SCALAR {
                        let v = self.load(ri.mty, tmp, offs[r as usize], false);
                        if !self.write(c, p, v) {
                            return false;
                        }
                    } else {
                        let src = self.ptradd(tmp, VNONE, 0, offs[r as usize]);
                        if !self.copy_small_agg(
                            c,
                            b.module,
                            rtys[r as usize],
                            p.addr,
                            src,
                            ri,
                            pti.align < ri.align,
                            p.packed,
                            false,
                        ) {
                            self.memcpy(p.addr, src, ri.size);
                        }
                    }
                }
                self.after_call(c, t);
                return true;
            }
        }
        let mut r = VNONE;
        let nm = name.as_str();
        if fv == VNONE && ext && ti.cls == VC_SCALAR && args.len() == 1 && (nm == "sqrt" && ti.mty == T_F64 || nm == "sqrtf" && ti.mty == T_F32) && self.vty(
            args[0],
        ) == ti.mty {
            // The C library's square root, correctly rounded as the instruction is.
            r = self.inst(O_FSQRT, ti.mty, 0, args[0], VNONE, VNONE);
        } else if fv == VNONE && ext && self.pkg.cpu_of(&self.b).fma && ti.cls == VC_SCALAR && args.len() == 3 && (nm == "fma" && ti.mty == T_F64 || nm == "fmaf" && ti.mty == T_F32) && self.vty(
            args[0],
        ) == ti.mty && self.vty(args[1]) == ti.mty && self.vty(args[2]) == ti.mty {
            // The C library's fused multiply-add on a processor that has the instruction: one rounding too.
            r = self.inst(O_FMA, ti.mty, 0, args[0], args[1], args[2]);
        } else if fv != VNONE || !self.rt_prim(nm, &*args, &mut r) && !self.mem_intrin(c, nm, &*args, &*tys, ti, &mut r) && !self.lanes_intrin(
            c,
            nm,
            &*args,
            ti,
            &mut r,
        ) {
            r = if gfn != VNONE {
                self.guarded_call(nm, goff, gvt, gtab, gfn, &*args, &*tys, nfixed, variadic, ti, c, b.module, dty, dst)
            } else {
                self.emit_call(nm, fv, &*args, &*tys, nfixed, variadic, ti, c, b.module, dty, dst)
            };
            if ext && fv == VNONE {
                self.mark_ext(nm);
            }
        }
        if t.dests_len == 1 && ti.cls == VC_SCALAR {
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, b.dest_arg(t.dests_start as usize), &mut p) || !self.write(c, p, r) {
                return false;
            }
        } else if t.dests_len == 1 && ti.cls == VC_MEM && r != dst {
            if self.word_result(c, b.module, dty, ti, fv != VNONE || ext) {
                let f64_hfa = self.is_f64_hfa(c, b.module, dty, ti);
                self.result_words(ti, dplace.addr, r, f64_hfa);
            } else {
                self.memcpy(dplace.addr, r, ti.size);
            }
        }
        // A C function the standard declares `_Noreturn` ends the path.
        if ext && fv == VNONE && (nm == "abort" || nm == "exit" || nm == "_Exit" || nm == "quick_exit") {
            let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        self.after_call(c, t);
        return true;
    }

    // Whether the target returns a call's aggregate result `(m, t)` (`ti`) in registers whose words the code
    // generators take as values: integer registers (`Package.ret_regs`, `c_ret_regs` for a call under C's
    // convention, `cconv`; its leaves integers or pointers) of 1, 2, 4 or 8 bytes each, or a vector register
    // of std's 128-bit integer, whose 8-byte halves they move (`codegen::place::half_part`). The call writes
    // it into a temporary and `result_words` copies it. Only for the optimizer (`opt`), which promotes the
    // copy's slots; a build without it copies the memory.
    fn word_result(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI, cconv: bool) bool {
        if !self.opt {
            return false;
        }
        if cconv && ti.size > self.pkg.c_ret_regs && !(ti.size == 16 && self.int128(c, m, t)) {
            return false;
        }
        if ti.size == 0 || ti.size > self.pkg.ret_regs {
            return false;
        }
        for w in 0..(ti.size + 7) / 8 {
            let n = (ti.size - 8 * w).min(8);
            if (n & n - 1) != 0 {
                return false;
            }
        }
        let l = self.layout_of(c, m, t, ti) as usize;
        let nl = self.b.pool[l + 2] as usize;
        for q in 0..nl {
            let lt = self.b.pool[l + 4 + 2 * q] as u8;
            if !is_int(lt) && lt != T_PTR && !is_float(lt) {
                return false;
            }
        }
        return nl != 0;
    }

    // Whether `(m, t)` (`ti`) is a homogeneous `f64` aggregate of 1..4 `f64` leaves (`d0..d3` / `xmm0..xmm3`).
    fn is_f64_hfa(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI) bool {
        if t == TYPE_NONE || ti.size == 0 || ti.size > 32 || ti.size % 8 != 0 {
            return false;
        }
        let l = self.layout_of(c, m, t, ti) as usize;
        let nl = self.b.pool[l + 2] as usize;
        if nl == 0 || nl > 4 || ti.size != (8 * nl) as u32 {
            return false;
        }
        for q in 0..nl {
            if self.b.pool[l + 3 + 2 * q] != (8 * q) as u32 || self.b.pool[l + 4 + 2 * q] as u8 != T_F64 {
                return false;
            }
        }
        return true;
    }

    // The copy of a call's aggregate result (`ti`, `word_result`) from its temporary `src` to `dst`: one load
    // and one store per word, no copy of memory. The optimizer reads each word from its register
    // (`lir::opt` `res_chunk`), and promotes `dst` when it is a slot: a word that goes on to the body's own
    // result before its return goes into the result's register (`ret_chunks`).
    fn result_words(self: &mut Self, ti: TyI, dst: Value, src: Value, f64_hfa: bool) {
        // The loads right after the call, which the code generators take from its registers
        // (`codegen::place::result_loads`), then the stores. A word wider than the result's alignment: an
        // access of no alignment.
        let mut ws = [VNONE, VNONE, VNONE, VNONE];
        for w in 0..(ti.size + 7) / 8 {
            let n = (ti.size - 8 * w).min(8);
            let ty = if f64_hfa {
                T_F64
            } else {
                int_type(n)
            };
            ws[w as usize] = self.load(ty, src, 8 * w, ti.align < n);
        }
        for w in 0..(ti.size + 7) / 8 {
            let n = (ti.size - 8 * w).min(8);
            self.store(ws[w as usize], dst, 8 * w, ti.align < n || self.addr_unaligned(dst, 8 * w, n));
        }
    }

    // An intrinsic that only loads or stores one vector (`intrin::mem_form`) as that load or store, with
    // no alignment; one of no instruction as its argument's bytes (a bitcast, a vector's low half, else
    // through a slot: a low part, or a wider value whose other bytes are zero; an argument through memory,
    // `tys` its signature type, is read from its bytes); one scalar in every lane as a `splat`
    // (`intrin::splat_form`); a lane read at a constant index as a `vextract` (`intrin::lane_read`): true,
    // with the value in `out` (VNONE for a store), when `name` is one.
    fn mem_intrin(
        self: &mut Self,
        c: &cbe::CEmit,
        name: str,
        a: &Vector<Value>,
        tys: &Vector<u32>,
        ti: TyI,
        out: &mut Value,
    ) bool {
        *out = VNONE;
        let isa = tgt::isa(Lower::p(c).arch).name;
        if !intrin::has(isa, name) {
            return false;
        }
        if intrin::find(isa, name).len() == 0 && a.len() == 1 && ti.cls == VC_SCALAR && (tys[0] & AGG) != 0 {
            // The argument's address: its low bytes, the rest of a wider result zero.
            let asz = self.b.pool[(tys[0] & ~AGG) as usize];
            let tb = type_bytes(ti.mty, self.pkg.ptr_bytes);
            if tb <= asz {
                *out = self.load(ti.mty, a[0], 0, false);
            } else {
                let s = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: tb, align: 16 });
                self.store(self.zero(ti.mty), s, 0, false);
                self.memcpy(s, a[0], asz);
                *out = self.load(ti.mty, s, 0, false);
            }
            return true;
        }
        if intrin::find(isa, name).len() == 0 && a.len() == 1 && ti.cls == VC_SCALAR {
            let from = self.vty(a[0]);
            let fb = type_bytes(from, self.pkg.ptr_bytes);
            let tb = type_bytes(ti.mty, self.pkg.ptr_bytes);
            if from == ti.mty {
                *out = a[0];
            } else if fb == tb {
                *out = self.inst(O_BITCAST, ti.mty, 0, a[0], VNONE, VNONE);
            } else if is_vec(from) && is_vec(ti.mty) && lane_type(from) == lane_type(ti.mty) && fb == 2 * tb {
                // A low half (`vget_low_f32`): the vector operation, which a backend computes in registers.
                *out = self.vop((irc::OP_SIMD + irc::SIMD_LOW_HALF as u32) as u16, ti.mty, [a[0]], VNONE);
            } else {
                let big = ast::pick(fb > tb, from, ti.mty);
                let s = self.new_slot(
                    TyI { cls: VC_MEM, mty: T_NONE, size: type_bytes(big, self.pkg.ptr_bytes), align: 16 },
                );
                if tb > fb {
                    self.store(self.zero(ti.mty), s, 0, false);
                }
                self.store(a[0], s, 0, false);
                *out = self.load(ti.mty, s, 0, false);
            }
            return true;
        }
        // One scalar in every lane (`intrin::splat_form`), of the lanes' type or a wider integer.
        let (sb, sf) = intrin::splat_form(name);
        if (sb != 0 || !sf) && a.len() == 1 && ti.cls == VC_SCALAR && is_vec(ti.mty) {
            let rb = type_bytes(ti.mty, 8);
            let lt = if sb == 0 {
                lane_type(ti.mty)
            } else if sf {
                ast::pick(sb == 4, T_F32, T_F64)
            } else {
                int_type(sb)
            };
            let vt = vec_type(lt, rb / type_bytes(lt, 8));
            let at = self.vty(a[0]);
            if at == lt || is_int(lt) && is_int(at) && type_bytes(at, 8) > type_bytes(lt, 8) {
                let x = if at == lt {
                    a[0]
                } else {
                    self.inst(O_TRUNC, lt, 0, a[0], VNONE, VNONE)
                };
                let v = self.inst(O_SPLAT, vt, 0, x, VNONE, VNONE);
                *out = if vt == ti.mty {
                    v
                } else {
                    self.inst(O_BITCAST, ti.mty, 0, v, VNONE, VNONE)
                };
                return true;
            }
        }
        // A lane read at a constant index (`intrin::lane_read`).
        if intrin::lane_read(name) && a.len() == 2 && ti.cls == VC_SCALAR && is_vec(self.vty(a[0])) && lane_type(
            self.vty(a[0]),
        ) == ti.mty && (a[1] & (VPARAM | VFLAG)) == 0 && self.b.insts[a[1] as usize].op == O_ICONST {
            let k = self.b.insts[a[1] as usize].a;
            if k < lanes(self.vty(a[0])) {
                *out = self.inst(O_VEXTRACT, ti.mty, k as u16, a[0], VNONE, VNONE);
                return true;
            }
        }
        let f = intrin::mem_form(name);
        if f == intrin::MF_LOAD && a.len() == 1 && ti.cls == VC_SCALAR && is_vec(ti.mty) {
            *out = self.load(ti.mty, a[0], 0, true);
            return true;
        }
        if f == intrin::MF_STORE && a.len() == 2 && is_vec(self.vty(a[1])) {
            self.store(a[1], a[0], 0, true);
            return true;
        }
        return false;
    }

    // An x86 vector of the lanes its scalar arguments give (`intrin::lane_form`): one of constant lanes
    // loaded from read-only data, as a C compiler does, else stored lane by lane and loaded. True, with the
    // vector in `out`, when `name` is one.
    fn lanes_intrin(self: &mut Self, c: &cbe::CEmit, name: str, a: &Vector<Value>, ti: TyI, out: &mut Value) bool {
        if ti.cls != VC_SCALAR || !is_vec(ti.mty) {
            return false;
        }
        let lb = intrin::lane_form(tgt::isa(Lower::p(c).arch).name, name);
        let n = a.len();
        if lb == 0 || n as u32 * lb != ti.size {
            return false;
        }
        let lt = switch lb {
            1 => T_I8,
            2 => T_I16,
            4 => T_I32,
            _ => T_I64,
        };
        let mut konst = true;
        for k in 0..n {
            konst = konst && (a[k] & (VPARAM | VFLAG)) == 0 && self.b.insts[a[k] as usize].op == O_ICONST;
        }
        if konst {
            let mut bytes = String::new();
            for j in 0..n {
                let d = self.b.insts[a[j] as usize];
                let u = d.b as u64 << 32 | d.a as u64;
                for q in 0..lb {
                    bytes.push_byte((u >> 8 * q) as u8);
                }
            }
            let s = self.rodata(&mut bytes);
            let k = self.sym_of(s);
            let at = self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
            *out = self.load(ti.mty, at, 0, true);
            return true;
        }
        let s = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: ti.size, align: ti.align });
        for j in 0..n {
            let mut v = a[j];
            if self.vty(v) != lt {
                v = self.inst(O_TRUNC, lt, 0, v, VNONE, VNONE);
            }
            self.store(v, s, j as u32 * lb, false);
        }
        *out = self.load(ti.mty, s, 0, false);
        return true;
    }

    // A processor or runtime primitive `sc_sys_<name>` (`O_SYS`): its operation over arguments `a`, the
    // value in `out` (VNONE for none). False when `name` names none.
    fn sys_prim(self: &mut Self, name: str, a: &Vector<Value>, out: &mut Value) bool {
        let code = switch name.slice(7, name.len()) {
            "spin" => SYS_SPIN,
            "barrier" => SYS_BARRIER,
            "keep" => SYS_KEEP,
            "cycles" => SYS_CYCLES,
            "fp_save" => SYS_FPSAVE,
            "gs_load" => SYS_GSLOAD,
            "gs_store" => SYS_GSSTORE,
            "cpuid" => SYS_CPUID,
            "xgetbv" => SYS_XGETBV,
            "svl" => SYS_SVL,
            "ctx_swap" => SYS_CTXSWAP,
            "ctx_entry" => SYS_CTXENTRY,
            "tpidrro" => SYS_TPIDRRO,
            "prefetch_r0" => SYS_PREFETCH_R0,
            "prefetch_r1" => SYS_PREFETCH_R1,
            "prefetch_r2" => SYS_PREFETCH_R2,
            "prefetch_rnta" => SYS_PREFETCH_RNTA,
            "prefetch_w0" => SYS_PREFETCH_W0,
            "prefetch_w1" => SYS_PREFETCH_W1,
            "prefetch_w2" => SYS_PREFETCH_W2,
            "prefetch_wnta" => SYS_PREFETCH_WNTA,
            "sfence" => SYS_SFENCE,
            _ => SYS_COUNT,
        };
        if code == SYS_COUNT || a.len() != sys_arity(code) as usize {
            return false;
        }
        let ty = ast::pick(
            code == SYS_CYCLES || code == SYS_GSLOAD || code == SYS_XGETBV || code == SYS_SVL || code == SYS_TPIDRRO,
            T_I64,
            T_NONE,
        );
        let mut ops: [Value; 3] = [VNONE, VNONE, VNONE];
        for k in 0..a.len() {
            ops[k] = a[k];
        }
        let v = self.inst(O_SYS, ty, code, ops[0], ops[1], ops[2]);
        if ty != T_NONE {
            *out = v;
        }
        return true;
    }

    // A primitive of the C runtime (`super_rt.h`: `std::core`'s bit counts and wrapping arithmetic over 64
    // bits, `std::int`'s 128-bit limb operations and traps, `std::float`'s binary128 probe) as operations:
    // true, with the value in `out` (VNONE for none), when `name` is one.
    fn rt_prim(self: &mut Self, name: str, a: &Vector<Value>, out: &mut Value) bool {
        *out = VNONE;
        if !name.starts_with("sc_") {
            return false;
        }
        let n = a.len();
        if name.starts_with("sc_sys_") {
            return self.sys_prim(name, a, out);
        }
        if n == 0 {
            if name == "sc_has_i128" || name == "sc_has_f128" {
                // The native backends have 128-bit integers and no binary128 floats (Apple's C compilers on
                // arm64 neither), so the limb code of `std::float` stands.
                *out = self.iconst(T_I32, ast::pick(name == "sc_has_i128", 1u64, 0u64));
                return true;
            }
            if name == "sc_has_f16" {
                // The processor converts binary16 values (`Package.half`): `std::float`'s f16 computes in f32.
                *out = self.iconst(T_I32, ast::pick(self.pkg.cpu_of(&self.b).half != HALF_NONE, 1u64, 0u64));
                return true;
            }
            return false;
        }
        if n == 1 && (name == "sc_clz64" || name == "sc_ctz64" || name == "sc_popcount64") {
            let op = ast::pick(name == "sc_clz64", O_CLZ, ast::pick(name == "sc_ctz64", O_CTZ, O_POPCNT));
            let c = self.inst(op, T_I64, 0, a[0], VNONE, VNONE);
            *out = self.inst(O_TRUNC, T_I32, 0, c, VNONE, VNONE);
            return true;
        }
        if n == 1 && (name == "sc_int_overflow" || name == "sc_int_div_zero" || name == "sc_int_div_overflow") {
            // A trap with the operator's message; overflow wraps instead in a build without overflow checks.
            if !self.wrap || name != "sc_int_overflow" {
                let _ = self.call_sym("__sc_panic", a[0..1], [T_PTR as u32][0..1], T_NONE);
            }
            return true;
        }
        if n == 2 && (name == "sc_wadd64" || name == "sc_wsub64" || name == "sc_wmul64") {
            *out = self.arith(
                ast::pick(name == "sc_wadd64", O_ADD, ast::pick(name == "sc_wsub64", O_SUB, O_MUL)),
                a[0],
                a[1],
            );
            return true;
        }
        if n == 2 && (name == "sc_wshl64" || name == "sc_wshr64" || name == "sc_wsar64") {
            let s = self.inst(O_ZEXT, T_I64, 0, a[1], VNONE, VNONE);
            *out = self.arith(
                ast::pick(name == "sc_wshl64", O_SHL, ast::pick(name == "sc_wshr64", O_LSHR, O_ASHR)),
                a[0],
                s,
            );
            return true;
        }
        if n == 2 && (name == "sc_mulo_u64" || name == "sc_mulo_i64") {
            *out = VFLAG | self.inst(O_MULO, T_I64, ast::pick(name == "sc_mulo_i64", OV_SIGNED, 0), a[0], a[1], VNONE);
            return true;
        }
        if n == 3 && name == "sc_mul64" {
            // The full product: the low half returned, the high half stored. On targets with native
            // `O_MULHU` (arm64, x86-64), emit `T_I64` directly so `twin_product` fuses into one `mulq`
            // without introducing `T_I128` values or forcing `split_pairs`.
            if self.pkg.mul_high {
                let lo = self.arith(O_MUL, a[0], a[1]);
                let hi = self.arith(O_MULHU, a[0], a[1]);
                self.store(hi, a[2], 0, false);
                *out = lo;
                return true;
            }
            let p = self.arith(O_MUL, self.wide(a[0]), self.wide(a[1]));
            self.store(self.high(p), a[2], 0, false);
            *out = self.inst(O_TRUNC, T_I64, 0, p, VNONE, VNONE);
            return true;
        }
        if n == 4 && name == "sc_div128by64" {
            let u = self.pair(a[1], a[0]);
            let v = self.wide(a[2]);
            self.store(self.inst(O_TRUNC, T_I64, 0, self.arith(O_UREM, u, v), VNONE, VNONE), a[3], 0, false);
            *out = self.inst(O_TRUNC, T_I64, 0, self.arith(O_UDIV, u, v), VNONE, VNONE);
            return true;
        }
        if n == 7 && (name == "sc_i128_add" || name == "sc_i128_sub") {
            // Limb by limb: the carry (borrow) of the low limbs into the high ones, out of either, joined as
            // the native backends read a carry chain (`codegen::live::FOLD_ADC`).
            let op = ast::pick(name == "sc_i128_add", O_ADDO, O_SUBO);
            let lo = self.inst(op, T_I64, 0, a[0], a[2], VNONE);
            let c0 = self.inst(O_ZEXT, T_I64, 0, VFLAG | lo, VNONE, VNONE);
            let hi0 = self.inst(op, T_I64, 0, a[1], a[3], VNONE);
            let ch = self.inst(O_ZEXT, T_I64, 0, VFLAG | hi0, VNONE, VNONE);
            let hi = self.inst(op, T_I64, 0, hi0, c0, VNONE);
            let c = self.arith(O_OR, ch, self.inst(O_ZEXT, T_I64, 0, VFLAG | hi, VNONE, VNONE));
            self.store(lo, a[4], 0, false);
            self.store(hi, a[5], 0, false);
            self.store(c, a[6], 0, false);
            return true;
        }
        if n == 8 && name == "sc_i128_mul" {
            // On targets with native `O_MULHU` (arm64, x86-64), emit the 256-bit product directly on
            // `T_I64` limbs: GVN immediately folds zero high limbs (`u64 * u64 -> u128` becomes one
            // `O_MUL` + `O_MULHU`) and dead high stores vanish without introducing `T_I128`.
            if self.pkg.mul_high {
                let p0_lo = self.arith(O_MUL, a[0], a[2]);
                let p0_hi = self.arith(O_MULHU, a[0], a[2]);
                let p1_lo = self.arith(O_MUL, a[0], a[3]);
                let p1_hi = self.arith(O_MULHU, a[0], a[3]);
                let p2_lo = self.arith(O_MUL, a[1], a[2]);
                let p2_hi = self.arith(O_MULHU, a[1], a[2]);
                let p3_lo = self.arith(O_MUL, a[1], a[3]);
                let p3_hi = self.arith(O_MULHU, a[1], a[3]);
                let s1a = self.inst(O_ADDO, T_I64, 0, p0_hi, p1_lo, VNONE);
                let c1a = self.inst(O_ZEXT, T_I64, 0, VFLAG | s1a, VNONE, VNONE);
                let r1 = self.inst(O_ADDO, T_I64, 0, s1a, p2_lo, VNONE);
                let c1b = self.inst(O_ZEXT, T_I64, 0, VFLAG | r1, VNONE, VNONE);
                let c1 = self.arith(O_ADD, c1a, c1b);
                let s2a = self.inst(O_ADDO, T_I64, 0, p1_hi, p2_hi, VNONE);
                let c2a = self.inst(O_ZEXT, T_I64, 0, VFLAG | s2a, VNONE, VNONE);
                let s2b = self.inst(O_ADDO, T_I64, 0, s2a, p3_lo, VNONE);
                let c2b = self.inst(O_ZEXT, T_I64, 0, VFLAG | s2b, VNONE, VNONE);
                let r2 = self.inst(O_ADDO, T_I64, 0, s2b, c1, VNONE);
                let c2c = self.inst(O_ZEXT, T_I64, 0, VFLAG | r2, VNONE, VNONE);
                let c2 = self.arith(O_ADD, self.arith(O_ADD, c2a, c2b), c2c);
                let r3 = self.arith(O_ADD, p3_hi, c2);
                self.store(p0_lo, a[4], 0, false);
                self.store(r1, a[5], 0, false);
                self.store(r2, a[6], 0, false);
                self.store(r3, a[7], 0, false);
                return true;
            }
            // The 256-bit product from four 64 x 64 partials (`super_rt.h`'s order): m1 cannot overflow; m2
            // can, and its carry lands 128 bits up.
            let p0 = self.arith(O_MUL, self.wide(a[0]), self.wide(a[2]));
            let m1 = self.arith(O_ADD, self.arith(O_MUL, self.wide(a[0]), self.wide(a[3])), self.high_wide(p0));
            let m2 = self.arith(O_ADD, m1, self.arith(O_MUL, self.wide(a[1]), self.wide(a[2])));
            let cy = self.inst(O_ZEXT, T_I128, 0, self.icmp(C_ULT, m2, m1), VNONE, VNONE);
            let h0 = self.arith(O_ADD, self.arith(O_MUL, self.wide(a[1]), self.wide(a[3])), self.high_wide(m2));
            let hi = self.arith(O_ADD, h0, self.arith(O_SHL, cy, self.w128(64)));
            self.store(self.inst(O_TRUNC, T_I64, 0, p0, VNONE, VNONE), a[4], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, m2, VNONE, VNONE), a[5], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, hi, VNONE, VNONE), a[6], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, self.high_wide(hi), VNONE, VNONE), a[7], 0, false);
            return true;
        }
        if n == 8 && name == "sc_i128_divmod" {
            let x = self.pair(a[0], a[1]);
            let y = self.pair(a[2], a[3]);
            let q = self.arith(O_UDIV, x, y);
            let r = self.arith(O_UREM, x, y);
            self.store(self.inst(O_TRUNC, T_I64, 0, q, VNONE, VNONE), a[4], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, self.high_wide(q), VNONE, VNONE), a[5], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, r, VNONE, VNONE), a[6], 0, false);
            self.store(self.inst(O_TRUNC, T_I64, 0, self.high_wide(r), VNONE, VNONE), a[7], 0, false);
            return true;
        }
        if n == 1 && (name == "sc_f16_to_f32" || name == "sc_f32_to_f16") {
            let to_f = name == "sc_f16_to_f32";
            if self.pkg.cpu_of(&self.b).half == HALF_NONE {
                // Unreachable behind `sc_has_f16` (0): an abort, as the C stubs, then a zero of the result's
                // type for the code after it.
                let _ = self.call_sym("abort", a[0..0], [T_PTR as u32][0..0], T_NONE);
                *out = if to_f {
                    self.fconst(T_F32, 0)
                } else {
                    self.iconst(T_I16, 0)
                };
                return true;
            }
            *out = self.inst(ast::pick(to_f, O_HTOF, O_FTOH), ast::pick(to_f, T_F32, T_I16), 0, a[0], VNONE, VNONE);
            return true;
        }
        if name.starts_with("sc_f128_") {
            // Unreachable behind `sc_has_f128` (0): the C stubs abort.
            let _ = self.call_sym("abort", a[0..0], [T_PTR as u32][0..0], T_NONE);
            return true;
        }
        return false;
    }

    // The 128-bit constant `v`.
    fn w128(self: &mut Self, v: u64) Value {
        let w = self.b.words.len() as u32;
        self.b.words.push(v);
        self.b.words.push(0);
        return self.inst(O_WCONST, T_I128, 0, w, 2, VNONE);
    }

    // 64-bit `v` zero-extended to 128 bits.
    fn wide(self: &mut Self, v: Value) Value {
        return self.inst(O_ZEXT, T_I128, 0, v, VNONE, VNONE);
    }

    // The 128-bit value of 64-bit limbs `lo` and `hi`.
    fn pair(self: &mut Self, lo: Value, hi: Value) Value {
        return self.arith(O_OR, self.arith(O_SHL, self.wide(hi), self.w128(64)), self.wide(lo));
    }

    // The high 64 bits of 128-bit `v`, as a 128-bit value.
    fn high_wide(self: &mut Self, v: Value) Value {
        return self.arith(O_LSHR, v, self.w128(64));
    }

    // The high 64 bits of 128-bit `v`.
    fn high(self: &mut Self, v: Value) Value {
        return self.inst(O_TRUNC, T_I64, 0, self.high_wide(v), VNONE, VNONE);
    }

    // Continue after a call: to its successor, or nowhere when it does not return (no successor, or a
    // `@noreturn` callee, whose returns abort).
    fn after_call(self: &mut Self, c: &cbe::CEmit, t: irc::Terminator) {
        let m = t.callee.module as usize;
        let pk = Lower::p(c);
        let nr = t.callee.node != NODE_NONE && m < pk.modules.len() && pk.modules.at(m).has_ast && Lower::ast(
            c,
            t.callee.module,
        ).attr_of(t.callee.node, AttrKind::ATTR_NORETURN) != null;
        if t.t0 == irc::IR_NONE || nr {
            let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            return;
        }
        self.goto(t.t0);
    }

    // Whether call `t` moves local `l` as an argument (its memory then passes to the callee).
    const fn moved_arg(b: &irc::CoreBody, t: &irc::Terminator, l: u32) bool {
        for i in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + i) as usize));
            if op.kind != irc::OP_CONST && b.place(op.data).base == l {
                return true;
            }
        }
        return false;
    }

    // The capture count of closure type `y`.
    fn closure_caps(c: &cbe::CEmit, y: Ty) u32 {
        return switch Lower::ast(c, y.module).closure_fact_ref(y.as_data.decl) {
            Some(cf) => cf.ncaps,
            None => 0,
        };
    }

    // Record a prover-eliminated bounds check for `--opt-report`.
    fn record_proved_bce(self: &mut Self, c: &cbe::CEmit, b: &irc::CoreBody, sp: tok::Span, is_range: bool) {
        let rep = Lower::p(c).opt_rep;
        if rep == null || !unsafe (*rep).on {
            return;
        }
        let pk = Lower::p(c);
        let m = b.module as usize;
        let file = if m < pk.modules.len() {
            pk.modules.at(m).file.as_str()
        } else {
            "?"
        };
        let (line, col) = if m < pk.lines.len() {
            optr::span_line_col(&pk.lines[m], sp.start)
        } else {
            (0u32, 0u32)
        };
        self.rep_batch.push(
            optr::Entry {
                pass: optr::PASS_BOUNDS_CHECK,
                status: optr::ST_ELIMINATED,
                line: line,
                col: col,
                lanes: 0,
                copies: 0,
                file: String::from_str(file),
                function: self.rep_fn.clone(),
                callee: String::new(),
                kind: String::from_str(
                    if is_range {
                        "range"
                    } else {
                        "element"
                    },
                ),
                reason: String::from_str("prover"),
            },
        );
    }

    // Lower a prover-verified std container bounds/range/slice/set `TM_CALL` directly to unchecked
    // pointer arithmetic / slice construction (zero bounds-check branch). Returns 0 if not handled,
    // 1 on success, 2 on lowering error.
    fn proved_bounds_call(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) u8 {
        let sbk = inl::std_bounds_kind(Lower::p(c), t.callee, t.args_len);
        if sbk == irc::SBK_NONE {
            return 0;
        }
        // Only lower direct receiver calls (never dyn dispatch).
        let mut dm0 = b.module;
        let mut dt0 = TYPE_NONE;
        let mut ds0: u32 = 0;
        if c.dyn_recv_of(b, &t, &mut dm0, &mut dt0, &mut ds0) != irc::IR_NONE {
            return 0;
        }
        let op0 = b.oper_arg(t.args_start as usize);
        let aty0 = Lower::op_ty(b, op0);
        let mut rti = TyI { cls: 0 };
        if !self.ty(c, b.module, aty0, &mut rti) {
            return 2;
        }
        self.bind_callee(c, b, &t, false);
        let am0 = self.arg_mode(c, b, t.callee, 0, op0);
        let mut recv_ptr = VNONE;
        if sbk == irc::SBK_SLICE_SET {
            if am0 == AM_DEREF {
                recv_ptr = self.operand(c, b, op0);
            } else {
                recv_ptr = self.operand_addr(c, b, op0, rti);
            }
        } else if am0 == AM_REF {
            let op = b.operand(op0);
            recv_ptr = if op.kind == irc::OP_CONST || rti.cls != VC_MEM {
                self.operand_addr(c, b, op0, rti)
            } else {
                self.place_addr(c, b, op.data)
            };
        } else if am0 == AM_ZST_REF {
            recv_ptr = self.sentinel(c, b.module, aty0);
        } else if am0 == AM_BOX || am0 == AM_BOXREF {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let mut y = Lower::resolved(c, b.module, aty0, &mut rm, &mut rt);
            let ba = if am0 == AM_BOXREF {
                let p = self.operand(c, b, op0);
                y = Lower::resolved(c, rm, y.as_data.elem, &mut rm, &mut rt);
                p
            } else {
                self.operand_addr(c, b, op0, rti)
            };
            let mut f = FIELD_NONE;
            let _ = y;
            if ba != VNONE && self.named_field(c, rm, rt, "ptr", &mut f) {
                recv_ptr = self.load_tagged(T_PTR, ba, f.off, false, self.tag_of(T_PTR, false));
            }
        } else {
            recv_ptr = self.operand(c, b, op0);
        }
        self.binds.clear();
        if recv_ptr == VNONE {
            return 2;
        }
        let base = if sbk == irc::SBK_ARR_ELEM_PTR || sbk == irc::SBK_ARR_RANGE_SLICE || sbk == irc::SBK_ARR_SET {
            recv_ptr
        } else {
            self.load_tagged(T_PTR, recv_ptr, 0, false, self.tag_of(T_PTR, false))
        };
        let pi = self.ptr_int();
        let pb = self.pkg.ptr_bytes;
        if sbk == irc::SBK_ELEM_PTR || sbk == irc::SBK_ARR_ELEM_PTR {
            if t.dests_len != 1 {
                return 0;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            let dty = b.place(dp).ty;
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let ry = Lower::resolved(c, b.module, dty, &mut rm, &mut rt);
            if ry.kind != TypeKind::TYPE_REFERENCE && ry.kind != TypeKind::TYPE_POINTER {
                return 0;
            }
            let mut em = rm;
            let mut et = TYPE_NONE;
            if !c.mg.resolve(rm, ry.as_data.elem, &mut em, &mut et) {
                return 0;
            }
            let mut eti = TyI { cls: 0 };
            if !self.ty(c, em, et, &mut eti) {
                return 2;
            }
            let raw_idx = self.operand(c, b, b.oper_arg((t.args_start + 1) as usize));
            if raw_idx == VNONE {
                return 2;
            }
            let idx = self.int_to(raw_idx, pi, false);
            let n0 = self.b.insts.len() as u32;
            let mut ptr = if eti.cls == VC_ZST || eti.size == 0 {
                base
            } else {
                self.ptradd(base, idx, eti.size, 0)
            };
            if ry.kind == TypeKind::TYPE_REFERENCE {
                if (ptr & (VPARAM | VFLAG)) == 0 && ptr != VNONE && ptr >= n0 && self.b.insts[ptr as usize].op == O_PTRADD {
                    self.b.insts.index_mut(ptr as usize).aux |= PTR_NONNULL;
                } else {
                    ptr = self.nonnull_copy(ptr);
                }
            }
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, dp, &mut p) || !self.write(c, p, ptr) {
                return 2;
            }
            self.record_proved_bce(c, b, t.span, false);
            return 1;
        }
        if sbk == irc::SBK_STR_BYTE_AT {
            if t.dests_len != 1 {
                return 0;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            let raw_idx = self.operand(c, b, b.oper_arg((t.args_start + 1) as usize));
            if raw_idx == VNONE {
                return 2;
            }
            let idx = self.int_to(raw_idx, pi, false);
            let ep = self.ptradd(base, idx, 1, 0);
            let byte = self.load_tagged(T_I8, ep, 0, false, self.tag_of(T_I8, false));
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, dp, &mut p) || !self.write(c, p, byte) {
                return 2;
            }
            self.record_proved_bce(c, b, t.span, false);
            return 1;
        }
        if sbk == irc::SBK_STR_SLICE {
            if t.dests_len != 1 {
                return 0;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            let rlo = self.operand(c, b, b.oper_arg((t.args_start + 1) as usize));
            let rhi = self.operand(c, b, b.oper_arg((t.args_start + 2) as usize));
            if rlo == VNONE || rhi == VNONE {
                return 2;
            }
            let lo = self.int_to(rlo, pi, false);
            let hi = self.int_to(rhi, pi, false);
            let ptr = self.ptradd(base, lo, 1, 0);
            let len = self.arith(O_SUB, hi, lo);
            let mut dplace = PlaceRef { kind: 0 };
            if !self.place(c, b, dp, &mut dplace) {
                return 2;
            }
            self.store_tagged(ptr, dplace.addr, 0, false, self.tag_of(T_PTR, false));
            self.store_tagged(len, dplace.addr, pb, false, self.tag_of(pi, false));
            self.record_proved_bce(c, b, t.span, true);
            return 1;
        }
        if sbk == irc::SBK_RANGE_SLICE || sbk == irc::SBK_ARR_RANGE_SLICE {
            if t.dests_len != 1 {
                return 0;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            let dty = b.place(dp).ty;
            let mut esize: u32 = 1;
            if !Lower::is_str(c, b.module, dty) {
                let mut rm = b.module;
                let mut rt = TYPE_NONE;
                let ry = Lower::resolved(c, b.module, dty, &mut rm, &mut rt);
                if ry.kind != TypeKind::TYPE_INSTANCE {
                    return 0;
                }
                let inst = Lower::ast(c, rm).instance(ry.as_data.inst);
                if inst.n == 0 {
                    return 0;
                }
                let mut em = rm;
                let mut et = TYPE_NONE;
                if !c.mg.resolve(rm, inst.args[0], &mut em, &mut et) {
                    return 0;
                }
                let mut eti = TyI { cls: 0 };
                if !self.ty(c, em, et, &mut eti) {
                    return 2;
                }
                esize = ast::pick(eti.cls == VC_ZST, 0u32, eti.size);
            }
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let mut rati = TyI { cls: 0 };
            if !self.ty(c, b.module, Lower::op_ty(b, op1), &mut rati) {
                return 2;
            }
            let ra = self.operand_addr(c, b, op1, rati);
            if ra == VNONE {
                return 2;
            }
            let lo = self.load_tagged(pi, ra, 0, false, self.tag_of(pi, false));
            let end = self.load_tagged(pi, ra, pb, false, self.tag_of(pi, false));
            let inc = self.load(T_I8, ra, 2 * pb, false);
            let inc_u = self.int_to(inc, pi, false);
            let hi = self.arith(O_ADD, end, inc_u);
            let len = self.arith(O_SUB, hi, lo);
            let ptr = if esize == 0 {
                base
            } else {
                self.ptradd(base, lo, esize, 0)
            };
            let mut dplace = PlaceRef { kind: 0 };
            if !self.place(c, b, dp, &mut dplace) {
                return 2;
            }
            self.store_tagged(ptr, dplace.addr, 0, false, self.tag_of(T_PTR, false));
            self.store_tagged(len, dplace.addr, pb, false, self.tag_of(pi, false));
            self.record_proved_bce(c, b, t.span, true);
            return 1;
        }
        if sbk == irc::SBK_ELEM_SET || sbk == irc::SBK_SLICE_SET || sbk == irc::SBK_ARR_SET {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let op2 = b.oper_arg((t.args_start + 2) as usize);
            // Resolve element type from the receiver (never from `op2`, which may be an untyped/narrower
            // integer literal coerced to the element type at the call site).
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let mut ry = Lower::resolved(c, b.module, aty0, &mut rm, &mut rt);
            if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
                ry = Lower::resolved(c, rm, ry.as_data.elem, &mut rm, &mut rt);
            }
            let mut em = rm;
            let mut et = TYPE_NONE;
            if ry.kind == TypeKind::TYPE_ARRAY {
                if !c.mg.resolve(rm, ry.as_data.elem, &mut em, &mut et) {
                    return 0;
                }
            } else if ry.kind == TypeKind::TYPE_INSTANCE {
                let inst = Lower::ast(c, rm).instance(ry.as_data.inst);
                if inst.n == 0 || !c.mg.resolve(rm, inst.args[0], &mut em, &mut et) {
                    return 0;
                }
            } else {
                return 0;
            }
            let mut eti = TyI { cls: 0 };
            if !self.ty(c, em, et, &mut eti) {
                return 2;
            }
            let aty2 = Lower::op_ty(b, op2);
            let mut vti = TyI { cls: 0 };
            if !self.ty(c, b.module, aty2, &mut vti) {
                return 2;
            }
            if eti.cls == VC_SCALAR {
                if aty2 != TYPE_NONE && vti.cls != VC_SCALAR {
                    return 0;
                }
            } else if eti.cls == VC_MEM {
                if vti.cls != VC_MEM || vti.size != eti.size {
                    return 0;
                }
            }
            let raw_idx = self.operand(c, b, op1);
            if raw_idx == VNONE {
                return 2;
            }
            let idx = self.int_to(raw_idx, pi, false);
            let ep = if eti.cls == VC_ZST || eti.size == 0 {
                base
            } else {
                self.ptradd(base, idx, eti.size, 0)
            };
            let etag = self.tag_of_type(c, eti.mty, em, et, false);
            let need_drop = c.is_destructible(em, et);
            if need_drop {
                if eti.cls == VC_ZST {
                    if !self.drop_at(c, em, et, ep, 0) {
                        return 2;
                    }
                } else {
                    let tmp = self.new_slot(eti);
                    if eti.cls == VC_SCALAR {
                        let old = self.load_tagged(eti.mty, ep, 0, false, etag);
                        self.store_tagged(old, tmp, 0, false, etag);
                        self.hint = eti;
                        let mut nv = self.operand(c, b, op2);
                        if nv == VNONE {
                            return 2;
                        }
                        if aty2 != TYPE_NONE && vti.mty != eti.mty {
                            nv = self.fit(nv, eti.mty, Lower::signed(c, b.module, aty2));
                        }
                        self.store_tagged(nv, ep, 0, false, etag);
                    } else {
                        self.memcpy(tmp, ep, eti.size);
                        if !self.operand_into(c, b, op2, ep, eti) {
                            return 2;
                        }
                    }
                    if !self.drop_at(c, em, et, tmp, 0) {
                        return 2;
                    }
                }
            } else if eti.cls == VC_SCALAR {
                self.hint = eti;
                let mut nv = self.operand(c, b, op2);
                if nv == VNONE {
                    return 2;
                }
                if aty2 != TYPE_NONE && vti.mty != eti.mty {
                    nv = self.fit(nv, eti.mty, Lower::signed(c, b.module, aty2));
                }
                self.store_tagged(nv, ep, 0, false, etag);
            } else if eti.cls == VC_MEM {
                if !self.operand_into(c, b, op2, ep, eti) {
                    return 2;
                }
            }
            self.record_proved_bce(c, b, t.span, false);
            return 1;
        }
        return 0;
    }

    // A verified intrinsic call: memory copy and fill, atomics and fences.
    fn intrinsic_call(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator) bool {
        let k = t.intr;
        let mut v = Vector::<Value>::new();
        for i in 0..t.args_len {
            let x = self.operand(c, b, b.oper_arg((t.args_start + i) as usize));
            if x == VNONE {
                return self.fail("intrinsic-argument");
            }
            v.push(x);
        }
        let mut res = VNONE;
        if k == irc::CI_MEMCPY || k == irc::CI_MEMMOVE {
            let n = self.int_to(v[2], self.ptr_int(), false);
            let _ = self.inst(O_MEMCPY, T_NONE, ast::pick(k == irc::CI_MEMMOVE, MEM_OVERLAP, 0), v[0], v[1], n);
            res = v[0];
        } else if k == irc::CI_MEMSET {
            let n = self.int_to(v[2], self.ptr_int(), false);
            let byte = self.int_to(v[1], T_I8, false);
            let _ = self.inst(O_MEMSET, T_NONE, 0, v[0], byte, n);
            res = v[0];
        } else if k == irc::CI_FENCE {
            return self.with_order(c, b, t, &v, 0, NONE);
        } else if k == irc::CI_ATOMIC_LOAD {
            return self.with_order(c, b, t, &v, 1, NONE);
        } else if k == irc::CI_ATOMIC_STORE || k == irc::CI_ATOMIC_RMW {
            return self.with_order(c, b, t, &v, 2, NONE);
        } else if k == irc::CI_ATOMIC_CAS {
            return self.with_order(c, b, t, &v, 4, 5);
        } else {
            return self.fail("intrinsic-call");
        }
        if t.dests_len == 1 && res != VNONE {
            let mut p = PlaceRef { kind: 0 };
            let mut ti = TyI { cls: 0 };
            let dp = b.dest_arg(t.dests_start as usize);
            if !self.ty(c, b.module, b.place(dp).ty, &mut ti) {
                return false;
            }
            if ti.cls == VC_SCALAR {
                return self.place(c, b, dp, &mut p) && self.write(c, p, res);
            }
        }
        return true;
    }

    // An atomic operation whose order is argument `oi` (and failure order `fi` for a compare and
    // exchange): constant orders lower to the operation; others to a switch over the five orders,
    // an invalid one trapping as the runtime does.
    fn with_order(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        t: irc::Terminator,
        v: &Vector<Value>,
        oi: u32,
        fi: u32,
    ) bool {
        let mut so: i64 = 0;
        let mut fo: i64 = 0;
        let sk = self.const_int(c, b, b.oper_arg((t.args_start + oi) as usize), &mut so);
        let fk = fi == NONE || self.const_int(c, b, b.oper_arg((t.args_start + fi) as usize), &mut fo);
        let mut dti = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
        if t.dests_len == 1 && !self.ty(c, b.module, b.place(b.dest_arg(t.dests_start as usize)).ty, &mut dti) {
            return false;
        }
        let mut rslot = VNONE;
        if dti.cls == VC_SCALAR {
            rslot = self.new_slot(dti);
        }
        if sk && fk {
            if !self.atomic(c, b, t, v, so, fo, rslot, dti.mty) {
                return false;
            }
        } else {
            // A runtime order: a block per code it can take, others trap.
            let done = self.block();
            let fcodes: []u64 = [0, 1, 4];
            let mut fbl = Vector::<u32>::new();
            if fk {
                let k = self.block();
                self.jmp(k);
                fbl.push(k);
            } else {
                self.order_switch(v[fi as usize], fcodes, &mut fbl);
            }
            for j in 0..fbl.len() {
                self.b.begin(fbl[j]);
                let f = ast::pick(fk, fo, fcodes[j] as i64);
                let scodes: []u64 = [0, 1, 2, 3, 4];
                let mut sbl = Vector::<u32>::new();
                if sk {
                    sbl.push(fbl[j]);
                } else {
                    self.order_switch(v[oi as usize], scodes, &mut sbl);
                }
                for i in 0..sbl.len() {
                    if !sk {
                        self.b.begin(sbl[i]);
                    }
                    if !self.atomic(c, b, t, v, ast::pick(sk, so, i as i64), f, rslot, dti.mty) {
                        return false;
                    }
                    self.jmp(done);
                }
            }
            self.b.begin(done);
        }
        if rslot != VNONE {
            let r = self.load(dti.mty, rslot, 0, false);
            let mut p = PlaceRef { kind: 0 };
            return self.place(c, b, b.dest_arg(t.dests_start as usize), &mut p) && self.write(c, p, r);
        }
        return true;
    }

    // A switch on memory order `ov` to a new block per code of `codes` (into `out`), any other code to the
    // trap.
    fn order_switch(self: &mut Self, ov: Value, codes: []u64, out: &mut Vector<u32>) {
        let mut es = Vector::<u32>::with_capacity(codes.len() + 1);
        let w0 = self.b.words.len() as u32;
        for i in 0..codes.len() {
            let k = self.block();
            out.push(k);
            es.push(self.edge(k, NONE, NONE));
            self.b.words.push(codes[i]);
        }
        let bad = self.panic_block("invalid memory order");
        es.push(self.edge(bad, NONE, NONE));
        let el = self.b.pool_list(es[0..es.len()]);
        let o = self.int_to(ov, T_I32, false);
        let _ = self.inst(O_SWITCH, T_NONE, codes.len() as u16, o, w0, el);
    }

    // One atomic operation with orders `so` and `fo`; its result into `rslot`.
    fn atomic(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        t: irc::Terminator,
        v: &Vector<Value>,
        so: i64,
        fo: i64,
        rslot: Value,
        rty: u8,
    ) bool {
        let k = t.intr;
        let valid = if k == irc::CI_ATOMIC_LOAD {
            so == 0 || so == 1 || so == 4
        } else if k == irc::CI_ATOMIC_STORE {
            so == 0 || so == 2 || so == 4
        } else {
            so >= 0 && so <= 4 && (fo == 0 || fo == 1 || fo == 4)
        };
        if !valid {
            // The runtime traps an order the operation cannot take.
            let one = self.iconst(T_I8, 1);
            self.check(one, "invalid memory order");
            let _ = c;
            return true;
        }
        let o = so as u16;
        let mut r = VNONE;
        if k == irc::CI_FENCE {
            let _ = self.inst(O_FENCE, T_NONE, o, VNONE, VNONE, VNONE);
        } else if k == irc::CI_ATOMIC_LOAD {
            let ld_o = if self.relaxed_acquire && o == 0 {
                1u16
            } else {
                o
            };
            r = self.inst(O_ALOAD, rty, ld_o, v[0], VNONE, 0);
        } else if k == irc::CI_ATOMIC_STORE {
            let _ = self.inst(O_ASTORE, T_NONE, o, v[0], v[1], 0);
        } else if k == irc::CI_ATOMIC_RMW {
            let mut s = String::new();
            let _ = c.term_callee_sym(b, &t, false, &mut s);
            let nm = s.as_str();
            let op = if nm.contains("_swap_") {
                RMW_XCHG
            } else if nm.contains("_add_") {
                RMW_ADD
            } else if nm.contains("_sub_") {
                RMW_SUB
            } else if nm.contains("_and_") {
                RMW_AND
            } else if nm.contains("_or_") {
                RMW_OR
            } else {
                RMW_XOR
            };
            r = self.inst(O_ARMW, self.vty(v[1]), o | op << 4, v[0], v[1], 0);
        } else {
            let mut wk: i64 = 0;
            let weak = self.const_int(c, b, b.oper_arg((t.args_start + 3) as usize), &mut wk) && wk != 0;
            let mut cas_so = o;
            let mut cas_fo = fo as u16;
            if self.relaxed_acquire && cas_fo == 0 {
                cas_fo = 1;
                if cas_so == 0 {
                    cas_so = 1;
                } else if cas_so == 2 {
                    cas_so = 3;
                }
            }
            r = self.inst(O_ACAS, T_I8, cas_so | cas_fo << 3 | ast::pick(weak, ACAS_WEAK, 0), v[0], v[1], v[2]);
        }
        if rslot != VNONE && r != VNONE {
            self.store(r, rslot, 0, false);
        }
        return true;
    }
}

extend Lower {
    // ---- Finishing ----

    // The phis' operands, the trivial phis replaced, the panic blocks, the block parameters and the
    // edges with their arguments: the draft becomes the body.
    fn finish(self: &mut Self, name: str) bool {
        let _ = name;
        // Each phi's operand per predecessor, read at that predecessor's end; a read may add phis.
        let mut k: usize = 0;
        while k < self.phis.len() {
            let ph = self.phis[k];
            let p0 = self.npred[ph.blk as usize];
            let p1 = self.npred[ph.blk as usize + 1];
            let ops = self.phi_ops.len() as u32;
            for q in p0..p1 {
                self.phi_ops.push(VNONE);
            }
            for q in p0..p1 {
                let v = self.read_var(ph.var, self.preds[q as usize]);
                self.phi_ops[(ops + q - p0) as usize] = v;
            }
            self.phis.index_mut(k).ops = ops;
            self.phis.index_mut(k).nops = p1 - p0;
            k += 1;
        }
        // A phi whose operands are one value (or itself) is that value; repeat until none changes.
        let mut changed = true;
        for _ in 0..self.phis.len() + 1 {
            if !changed {
                break;
            }
            changed = false;
            for i in 0..self.phis.len() {
                let ph = self.phis[i];
                if ph.repl != VNONE {
                    continue;
                }
                let me = VPARAM | PHI_TAG | i as u32;
                let mut same = VNONE;
                let mut trivial = true;
                for q in 0..ph.nops {
                    let v = self.find(self.phi_ops[(ph.ops + q) as usize]);
                    if v == me || v == same {
                        continue;
                    }
                    if same != VNONE {
                        trivial = false;
                        break;
                    }
                    same = v;
                }
                if trivial {
                    if same == VNONE {
                        same = self.zero(ph.ty);
                    }
                    self.phis.index_mut(i).repl = same;
                    changed = true;
                }
            }
        }
        // The panic blocks.
        for i in 0..self.pan_list.len() {
            let e = self.pan_list[i];
            self.b.begin((e >> 32) as u32);
            self.loc = self.pan_loc[i];
            let m = self.b.ref_msg(e as u32);
            let _ = self.inst(O_PANIC, T_NONE, 0, m, VNONE, VNONE);
        }
        // Block parameters: the entry's, then each core block's live phis.
        let np0 = self.b.blocks[0].param_len as u32;
        let mut pidx = replace(&mut self.ls.fi_pidx, Vector::<u32>::new());
        fill(&mut pidx, self.phis.len(), 0);
        let mut byblk = replace(&mut self.ls.fi_byblk, Vector::<u64>::new());
        byblk.truncate(0);
        for i in 0..self.phis.len() {
            if self.phis[i].repl == VNONE {
                byblk.push(self.phis[i].blk as u64 << 32 | i as u64);
            }
        }
        byblk.sort();
        self.b.params.truncate(np0 as usize);
        let mut j: usize = 0;
        for blk in 0..self.lblk.len() {
            let lb = self.lblk[blk];
            let st = self.b.params.len() as u32;
            while j < byblk.len() && (byblk[j] >> 32) as usize == blk {
                let i = byblk[j] as u32;
                pidx[i as usize] = self.b.params.len() as u32;
                self.b.params.push(self.phis[i as usize].ty);
                j += 1;
            }
            if lb != NONE {
                let bk = self.b.blocks.index_mut(lb as usize);
                bk.param_start = st;
                bk.param_len = (self.b.params.len() as u32 - st) as u16;
            }
        }
        for bi in 1..self.b.blocks.len() {
            let bk = self.b.blocks[bi];
            if bk.param_len == 0 {
                self.b.blocks.index_mut(bi).param_start = 0;
            }
        }
        if self.b.params.len() > 0x3FFFFFFF {
            self.ls.fi_pidx = pidx;
            self.ls.fi_byblk = byblk;
            return self.fail("parameters");
        }
        // Operands: a phi's value becomes its parameter (or its replacement's).
        for i in 0..self.b.insts.len() {
            let t = self.b.insts[i];
            let f = op_info(t.op).form;
            let a = self.fin(t.a, &pidx, lv::operand_a(f));
            let bb = self.fin(t.b, &pidx, lv::operand_b(f));
            let cc = self.fin(t.c, &pidx, lv::operand_c(f));
            let ins = self.b.insts.index_mut(i);
            ins.a = a;
            ins.b = bb;
            ins.c = cc;
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    let at = (t.c + q) as usize;
                    self.b.pool[at] = self.fin(self.b.pool[at], &pidx, true);
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    let at = (t.a + q) as usize;
                    self.b.pool[at] = self.fin(self.b.pool[at], &pidx, true);
                }
            }
        }
        // Edges: each passes its target's phis their values at the end of its source.
        let mut args = replace(&mut self.ls.fi_args, Vector::<Value>::new());
        for i in 0..self.b.insts.len() {
            let t = self.b.insts[i];
            if t.op == O_JMP {
                let e = self.real_edge(t.a, &pidx, &byblk, &mut args);
                self.b.insts.index_mut(i).a = e;
            } else if t.op == O_BR {
                let e1 = self.real_edge(t.b, &pidx, &byblk, &mut args);
                let e2 = self.real_edge(t.c, &pidx, &byblk, &mut args);
                self.b.insts.index_mut(i).b = e1;
                self.b.insts.index_mut(i).c = e2;
            } else if t.op == O_SWITCH {
                for q in 0..t.aux as u32 + 1 {
                    let at = (t.c + q) as usize;
                    let e = self.real_edge(self.b.pool[at], &pidx, &byblk, &mut args);
                    self.b.pool[at] = e;
                }
            }
        }
        self.ls.fi_pidx = pidx;
        self.ls.fi_byblk = byblk;
        self.ls.fi_args = args;
        return self.err.len() == 0;
    }

    // Draft value `v` as a body value; `is_value` false leaves a field that holds no value.
    const fn fin(self: &Self, v: Value, pidx: &Vector<u32>, is_value: bool) Value {
        if !is_value || v == VNONE {
            return v;
        }
        let x = self.find(v);
        if (x & VPARAM) != 0 && (x & PHI_TAG) != 0 {
            return VPARAM | pidx[(x & ~(VPARAM | PHI_TAG)) as usize];
        }
        return x;
    }

    // Draft edge `d` in the pool, with the argument of each live phi of its target.
    fn real_edge(self: &mut Self, d: u32, pidx: &Vector<u32>, byblk: &Vector<u64>, args: &mut Vector<Value>) u32 {
        let de = self.edges[d as usize];
        args.truncate(0);
        if de.dst != NONE {
            // The live phis of `dst` are a run of `byblk`.
            let mut lo: usize = 0;
            let mut hi = byblk.len();
            while lo < hi {
                let mid = (lo + hi) / 2;
                if byblk[mid] >> 32 < de.dst as u64 {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            while lo < byblk.len() && (byblk[lo] >> 32) as u32 == de.dst {
                let ph = self.phis[(byblk[lo] as u32) as usize];
                let p0 = self.npred[de.dst as usize];
                let mut v = VNONE;
                for q in 0..ph.nops {
                    if self.preds[(p0 + q) as usize] == de.src {
                        v = self.phi_ops[(ph.ops + q) as usize];
                    }
                }
                args.push(self.fin(v, pidx, true));
                lo += 1;
            }
        }
        return self.b.edge(de.to, args[0..args.len()]);
    }
}

extend Lower {
    /// The C chunk `what` of unit `unit` (a module) just landed: the functions lowered for it are that
    /// unit's, its `own` ones when the chunk is of the module's own items. A chunk with none (C text the
    /// lowering does not see, or a refused body) or one that needs C (`pend_c`) puts the unit on C.
    pub(package) fn claim(self: &mut Self, unit: u32, what: str, own: bool) {
        if self.pend.len() == 0 || self.pend_c.len() != 0 {
            self.conly.push(unit);
            let mut why = String::new();
            if self.pend_c.len() != 0 && self.pend.len() != 0 {
                let nm = self.pkg.spell(self.pkg.syms[self.pend[0] as usize].name);
                why.format_into("{} `{}` {}: `{}`", what, nm, self.pend_c, self.pend_name.as_str());
            } else if self.pend_c.len() != 0 {
                why.format_into("{} {}: `{}`", what, self.pend_c, self.pend_name.as_str());
            } else if self.fails.len() > self.fails_seen {
                let f = self.fails.at(self.fails.len() - 1);
                why.format_into("{} `{}` refused: {}", what, f.sym.as_str(), f.why);
            } else {
                why.format_into("{} has no LIR", what);
            }
            self.conly_why.push(why);
        }
        self.fails_seen = self.fails.len();
        self.pend_c = "";
        if own && self.pend_dyn.len() != 0 {
            while self.pkg.dyn_own.len() <= unit as usize {
                self.pkg.dyn_own.push(Vector::<u64>::new());
            }
            self.pkg.dyn_own.index_mut(unit as usize).extend_copy(&self.pend_dyn);
        }
        self.pend_dyn.truncate(0);
        for i in 0..self.pend.len() {
            let y = self.pkg.syms.index_mut(self.pend[i] as usize);
            y.unit = unit;
            y.own = own;
        }
        self.pend.truncate(0);
    }

    /// Item `(m, n)`'s `@used` and `@unsafe(link_section)` onto the symbol named `name`, when defined.
    pub(package) fn item_attrs_named(self: &mut Self, c: &mut cbe::CEmit, name: str, m: ModuleId, n: NodeId) {
        let s = self.pkg.find_symbol(name);
        if s != NONE {
            self.item_attrs(c, s, m, n);
        }
    }

    // A reference to function `(m, n)`, symbol `s`, states the item's attributes (`item_attrs`) once: a build
    // that replays the function's unit has no definition to take them from, and `Sym.used` decides the
    // convention a call or a function's address takes on Windows (`win64`).
    fn ref_attrs(self: &mut Self, c: &mut cbe::CEmit, s: u32, m: ModuleId, n: NodeId) {
        if self.attr_seen.contains(&s) {
            return;
        }
        self.attr_seen.insert(s);
        self.item_attrs(c, s, m, n);
    }

    // Item `(m, n)`'s `@used` and `@unsafe(link_section)` onto symbol `s`; an `@export` function is kept as
    // `@used` is: C reaches it by name, which no relocation of the link may show.
    fn item_attrs(self: &mut Self, c: &mut cbe::CEmit, s: u32, m: ModuleId, n: NodeId) {
        if n == NODE_NONE {
            return;
        }
        let a = Lower::ast(c, m);
        let mut has_ls = false;
        if let Some(ua) = a.attr_ref(n, AttrKind::ATTR_UNSAFE) {
            if (ua.arg & UNSAFE_LINK_SECTION) != 0 {
                let ss = ua.str_span;
                let spec = Lower::p(c).modules.at(m as usize).source.as_str().slice(ss.start as usize, ss.end as usize);
                self.pkg.set_section(s, spec);
                self.pkg.syms.index_mut(s as usize).used = true;
                has_ls = true;
            }
        }
        if !has_ls && a.attr_of(n, AttrKind::ATTR_USED) != null {
            self.pkg.syms.index_mut(s as usize).used = true;
            self.pkg.syms.index_mut(s as usize).no_retain = false;
        } else if a.attr_of(n, AttrKind::ATTR_EXPORT) != null {
            self.pkg.syms.index_mut(s as usize).used = true;
            if Lower::p(c).is_rt(m) {
                self.pkg.syms.index_mut(s as usize).no_retain = true;
            }
        }
        // C reaches an `@export` or `@used` item by name: its values may cross to code built apart.
        if a.attr_of(n, AttrKind::ATTR_USED) != null || a.attr_of(n, AttrKind::ATTR_EXPORT) != null {
            let nd = a.at_const(n);
            let out = if nd.kind == NodeKind::NODE_FUNCTION {
                c.mg.sig_reaches_dyn(m, n)
            } else {
                nd.kind == NodeKind::NODE_CONST && c.mg.reaches_dyn(m, a.type_of(nd.as_data.const_def.ty))
            };
            if out {
                self.dyn_use(DYN_OUT);
            }
        }
        if a.attr_of(n, AttrKind::ATTR_NOINLINE) != null {
            self.pkg.syms.index_mut(s as usize).noinline = true;
        }
        if a.attr_of(n, AttrKind::ATTR_ALWAYS_INLINE) != null {
            self.pkg.syms.index_mut(s as usize).always = true;
        }
        if a.attr_of(n, AttrKind::ATTR_COLD) != null && (a.unsafe_claims(n) & UNSAFE_NAKED) == 0 {
            self.pkg.syms.index_mut(s as usize).cold = true;
        }
        let y = self.pkg.syms[s as usize];
        let ct = a.container_of(n);
        let inherent = ct == NODE_NONE || a.at_const(ct).kind == NodeKind::NODE_EXTEND && a.ext(ct).extend_def.interface_type == NODE_NONE && a.ext(
            ct,
        ).extend_def.generics.len == 0;
        if a.at_const(n).kind == NodeKind::NODE_FUNCTION && !vis_exported(a.ext(n).function.vis) && a.ext(n).function.generics.len == 0 && inherent && !y.used && y.sect == NONE && self.pkg.spell(
            y.name,
        ) != "main" {
            self.pkg.syms.index_mut(s as usize).internal = true;
        }
    }

    /// Data symbol `name` belongs to unit `unit`; without a LIR definition the unit does not compile.
    pub(package) fn claim_data(self: &mut Self, name: str, unit: u32) {
        let s = self.pkg.find_symbol(name);
        if s != NONE && self.pkg.syms[s as usize].def != NONE {
            self.pkg.syms.index_mut(s as usize).unit = unit;
            return;
        }
        self.conly.push(unit);
        self.conly_why.push(format("`{}` has no LIR", name));
    }

    /// Whether a body lowered since the last claim needs what no object defines (`pend_c`), cleared.
    pub(package) const fn take_pend_c(self: &mut Self) bool {
        let r = self.pend_c.len() != 0;
        self.pend_c = "";
        return r;
    }

    /// Move `other`'s bodies, data and refusals into this lowering.
    pub(package) fn absorb(self: &mut Self, other: &mut Lower) {
        let _ = self.pkg.absorb_move(&mut other.pkg);
        for i in 0..other.conly.len() {
            self.conly.push(other.conly[i]);
            self.conly_why.push(replace(other.conly_why.index_mut(i), String::new()));
        }
        other.conly.truncate(0);
        other.conly_why.truncate(0);
        for i in 0..other.fails.len() {
            self.fails.push(LFail { sym: other.fails[i].sym.clone(), why: other.fails[i].why });
        }
        self.nbodies += other.nbodies;
        for i in 0..other.tests.len() {
            let t = &other.tests[i];
            self.tests.push(LTest { sym: t.sym.clone(), m: t.m, node: t.node });
        }
        other.tests.clear();
        other.pkg = Package::new(other.pkg.ptr_bytes);
        other.fids.truncate(0);
        other.fails.truncate(0);
        other.nbodies = 0;
    }

    /// The `SC_LIR` checks over the merged package, reported on stderr: every body lowered and every
    /// body verified, and under `SC_LIR_EVAL` each test's evaluator run agrees with CTFE (`ctfe_agrees`).
    /// True when all hold.
    /// The constant-time check of the `@constant_time` bodies, then the removal of the secret marks
    /// (`lir::ct`). Whether no body broke a rule.
    pub(package) fn ct_check(self: &mut Self, p: &mut loader::Package) bool {
        return lct::run(p, &mut self.pkg);
    }

    pub(package) fn check_all(self: &mut Self, pk: *const loader::Package) bool {
        // A body with inline assembly stays on the C path by design.
        let mut nasm: u64 = 0;
        for i in 0..self.fails.len() {
            if self.fails[i].why == "asm" {
                nasm += 1;
            }
        }
        let mut ok = self.fails.len() as u64 == nasm;
        let mut v = lv::Verifier::new();
        let mut nbad: u64 = 0;
        for i in 0..self.pkg.syms.len() {
            let s = self.pkg.syms[i];
            if s.def == NONE || s.kind != SK_FUNC {
                continue;
            }
            if !v.check(&self.pkg, self.pkg.spell(s.name), &self.pkg.bodies[s.def as usize]) || !v.check_calls(
                &self.pkg,
                self.pkg.spell(s.name),
                &self.pkg.bodies[s.def as usize],
            ) {
                if nbad < 20 {
                    eprint("lir: verify: {}\n", v.err.as_str());
                }
                if nbad < 3 && stdlib::getenv("SC_LIR_DUMP") != null {
                    let mut t = String::new();
                    lp::print_body(&self.pkg, self.pkg.spell(s.name), &self.pkg.bodies[s.def as usize], &mut t);
                    eprint("{}", t.as_str());
                }
                nbad += 1;
            }
        }
        // The refusals, by reason.
        let mut why = Vector::<str<'static>>::new();
        let mut cnt = Vector::<u64>::new();
        for i in 0..self.fails.len() {
            let w = self.fails[i].why;
            if w == "asm" {
                continue;
            }
            let mut k = why.len();
            for j in 0..why.len() {
                if why[j] == w {
                    k = j;
                }
            }
            if k == why.len() {
                why.push(w);
                cnt.push(0);
                eprint("lir: refused {}: {}\n", self.fails[i].sym.as_str(), w);
            }
            cnt[k] += 1;
        }
        for j in 0..why.len() {
            eprint("lir: {} bodies refused: {}\n", cnt[j], why[j]);
        }
        let ctfe_ok = self.ctfe_agrees(pk);
        if let Some(rn) = stdlib::get_env("SC_LIR_RUN") {
            // A debugging aid: one function run in the evaluator.
            let mut ev = le::Eval::new(&self.pkg);
            let o = ev.run(self.pkg.find_symbol(&rn), []);
            let mut lt = String::new();
            le::outcome_text(&self.pkg, &o, &mut lt);
            eprint("lir: run {}: {} value {}\n", rn.as_str(), lt.as_str(), o.value);
        }
        ok = ok && nbad == 0 && ctfe_ok;
        if ok && stdlib::getenv("SC_LIR_STATS") == null {
            return true;
        }
        eprint(
            "lir: {} bodies emitted, {} lowered, {} with inline assembly kept in C, {} refused, {} fail the verifier\n",
            self.nbodies,
            self.pkg.bodies.len(),
            nasm,
            self.fails.len() as u64 - nasm,
            nbad,
        );
        return ok;
    }
}

extend Lower {
    // Scalar `v` converted to type `to` as C converts at an assignment (`signed`: its source type is).
    fn fit(self: &mut Self, v: Value, to: u8, signed: bool) Value {
        let from = self.vty(v);
        if from == to || is_vec(from) || is_vec(to) {
            return v;
        }
        if (v & (VPARAM | VFLAG)) == 0 && is_int(from) && is_int(to) && self.b.insts[v as usize].op == O_ICONST {
            // A constant converts here.
            let k = self.b.insts[v as usize];
            let mut x = k.a as u64 | k.b as u64 << 32;
            let fb = type_bits(from, self.pkg.ptr_bytes);
            if signed && fb < 64 && (x >> (fb - 1) as u64 & 1) != 0 {
                x |= ~0u64 << fb as u64;
            }
            if v as usize + 1 != self.b.insts.len() {
                return self.iconst(to, x);
            }
            // The constant was made for this use: retype it in place.
            let tb = type_bits(to, self.pkg.ptr_bytes);
            if tb < 64 {
                x &= (1u64 << tb as u64) - 1;
            }
            let ins = self.b.insts.index_mut(v as usize);
            ins.ty = to;
            ins.a = x as u32;
            ins.b = (x >> 32) as u32;
            return v;
        }
        return self.convert(v, from, to, signed, signed, false);
    }
}

extend Lower {
    // The untyped locals a call of several results fills, and their copies, with the results' layout
    // and offsets. The results' types come from the body's projections of them where they name every
    // result, else from the callee's signature with its own arguments bound.
    fn untyped(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody) bool {
        let n = b.locals_len();
        // Each untyped local's call destination: itself for one, its source's for a copy.
        let mut root = Vector::<u32>::new();
        let mut any = false;
        for bi in 0..b.blocks_len() {
            let t = &b.block_ref(bi as u32).term;
            if t.kind != irc::TM_CALL || t.dests_len != 1 {
                continue;
            }
            let dp = b.place(b.dest_arg(t.dests_start as usize));
            if dp.proj_len == 0 && b.local(dp.base).ty == TYPE_NONE {
                if !any {
                    root.reserve(n);
                    for _ in 0..n {
                        root.push(NONE);
                    }
                    any = true;
                }
                root[dp.base as usize] = dp.base;
            }
        }
        if !any {
            return true;
        }
        let mut grew = true;
        for _ in 0..n {
            if !grew {
                break;
            }
            grew = false;
            for si in 0..b.stmts_len() {
                let st = b.stmt(si as u32);
                if st.kind != irc::ST_ASSIGN {
                    continue;
                }
                let dp = b.place(st.place);
                let rv = b.rvalue(st.rvalue);
                if dp.proj_len != 0 || root[dp.base as usize] != NONE || b.local(dp.base).ty != TYPE_NONE || rv.kind != irc::RV_USE {
                    continue;
                }
                let op = b.operand(rv.a);
                if op.kind != irc::OP_CONST && b.place(op.data).proj_len == 0 && root[b.place(op.data).base as usize] != NONE {
                    root[dp.base as usize] = root[b.place(op.data).base as usize];
                    grew = true;
                }
            }
        }
        // The projections' result types, per destination and result.
        let mut seen = Map::<u64, TypeId>::new();
        for pi in 0..b.places_len() {
            let pl = b.place(pi as u32);
            if pl.proj_len == 0 || root[pl.base as usize] == NONE {
                continue;
            }
            let pj = b.proj(pl.proj_start);
            if pj.kind == irc::PJ_FIELD && pj.ty != TYPE_NONE {
                seen.insert(root[pl.base as usize] as u64 << 32 | pj.data as u64, pj.ty);
            }
        }
        for bi in 0..b.blocks_len() {
            let t = &b.block_ref(bi as u32).term;
            if t.kind != irc::TM_CALL || t.dests_len != 1 {
                continue;
            }
            let l = b.place(b.dest_arg(t.dests_start as usize)).base;
            if root[l as usize] != l || self.upack.contains_key(&l) {
                continue;
            }
            let mut tys = Vector::<TypeId>::new();
            let mut tm = b.module;
            let mut nb: usize = 0;
            if t.callee.node != NODE_NONE {
                let fa = Lower::ast(c, t.callee.module);
                let fd = fa.ext(t.callee.node).function;
                let rs = fd.returns;
                for k in 0..rs.len {
                    tys.push(fa.type_of(fa.list(rs)[k as usize]));
                }
                tm = t.callee.module;
                // A generic callee's own arguments are the call's trailing ones.
                let own = fd.generics.len;
                let tn = ast::pick(own < t.targs_len, own, t.targs_len);
                for k in 0..tn {
                    let at = b.targ_pool[(t.targs_start + t.targs_len - tn + k) as usize];
                    c.mg.push_sub(tm, fa.list(fd.generics)[(own - tn + k) as usize], b.module, at);
                }
                nb = tn as usize;
            } else {
                let mut rm = b.module;
                let mut rt = TYPE_NONE;
                let mut renv: usize = 0;
                if !c.mg.resolve_env(b.module, b.operand(t.a).ty, &mut rm, &mut rt, &mut renv) {
                    rm = b.module;
                    rt = b.operand(t.a).ty;
                    renv = c.mg.subs.len();
                }
                let mut y = *Lower::ast(c, rm).type_at(rt);
                if y.fn_inst() {
                    let h0 = c.mg.hide_from(renv, rm, rt);
                    let mut grt = TYPE_NONE;
                    if c.mg.ground(rm, rt, b.module, &mut grt) {
                        rm = b.module;
                        rt = grt;
                        y = *Lower::ast(c, rm).type_at(rt);
                    }
                    c.mg.unhide(h0);
                }
                let a = Lower::ast(c, rm);
                if y.kind == TypeKind::TYPE_DYN {
                    // A `dyn fn`: its function type's results.
                    y = *a.type_at(a.dyn_fn_sig(&y));
                }
                let item = y.kind == TypeKind::TYPE_FUNCTION && !y.fn_sig();
                let da = Lower::ast(c, y.module);
                let mut is_clos = false;
                if item {
                    if let Some(cf) = da.closure_fact_ref(y.as_data.decl) {
                        // A closure: the result types its facts record after the captures and parameters.
                        let at = cf.cap_start + cf.ncaps + cf.nparams;
                        for r in 0..cf.nrets {
                            tys.push(da.cap_facts[(at + r) as usize].ty);
                        }
                        nb = c.mg.push_closure_subs(rm, &y);
                        tm = y.module;
                        is_clos = true;
                    }
                }
                if is_clos {} else if item {
                    // A function item: its declaration's results.
                    let rs = da.ext(y.as_data.decl).function.returns;
                    for k in 0..rs.len {
                        tys.push(da.type_of(da.list(rs)[k as usize]));
                    }
                    tm = y.module;
                } else {
                    for k in 0..a.sig_len(&y, true) {
                        tys.push(a.sig_at(&y, true, k));
                    }
                    tm = rm;
                }
            }
            let mut all = true;
            for k in 0..tys.len() {
                all = all && seen.contains_key(&(l as u64 << 32 | k as u64));
            }
            if all {
                c.mg.pop_subs(nb);
                nb = 0;
                tm = b.module;
                for k in 0..tys.len() {
                    tys[k] = *seen.get(&(l as u64 << 32 | k as u64)).unwrap();
                }
            }
            let lt = self.pack(c, tm, &tys);
            c.mg.pop_subs(nb);
            if lt == NONE && self.err.len() != 0 {
                return self.fail("untyped-results");
            }
            // NONE: every result is zero-sized.
            let e = lt as u64 << 32 | self.uoffs.len() as u64;
            for k in 0..self.ret_off.len() {
                self.uoffs.push(self.ret_off[k]);
            }
            for x in 0..n {
                if root[x] == l {
                    self.upack.insert(x as u32, e);
                }
            }
        }
        return true;
    }
}

extend Lower {
    // Under `SC_LIR_DEBUG`, the type a refusal names.
    fn debug_ty(self: &Self, c: &mut cbe::CEmit, why: str, m: ModuleId, t: TypeId) {
        if !self.dbg || self.err.len() != 0 {
            return;
        }
        let mut sp = String::new();
        let _ = c.mg.type_m(m, t, &mut sp);
        let y = *Lower::ast(c, m).type_at(t);
        let mut rm = m;
        let mut rt = t;
        let rs = c.mg.resolve(m, t, &mut rm, &mut rt);
        let lo = c.mg.layout_sub(m, t);
        eprint(
            "lir-debug {}: m{} t{} kind {} `{}` resolve {} -> m{} t{} layout ok {} unbound {} nsubs {}\n",
            why,
            m,
            t,
            y.kind as u32,
            sp.as_str(),
            rs,
            rm,
            rt,
            lo.ok,
            lo.unbound,
            c.mg.subs.len(),
        );
        if y.kind == TypeKind::TYPE_ARRAY {
            let ey = *Lower::ast(c, m).type_at(y.as_data.arr.elem);
            eprint("lir-debug   elem kind {} len {}\n", ey.kind as u32, c.mg.arr_len(m, &y));
        }
    }
}

extend Lower {
    // Member type `(m, t)` with the bindings in place substituted (into the body's module), so it
    // keeps its meaning after they are popped; itself when it names no parameter or cannot ground.
    fn grounded(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) (ModuleId, TypeId) {
        if Lower::ast(c, m).type_concrete(t) {
            if Lower::p(c).has_gen_syntax {
                let gm = Lower::p(c).gen_ty_of(t);
                if gm != TYPE_NONE {
                    return (m, gm);
                }
            }
            return (m, t);
        }
        let mut g = TYPE_NONE;
        if c.mg.ground(m, t, self.bm, &mut g) {
            return (self.bm, g);
        }
        return (m, t);
    }
}

extend Lower {
    // The address of the type descriptor of `(rm, rt)`.
    fn type_info(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId) Value {
        let mut s = String::new();
        if !c.ti_need(rm, rt, &mut s) {
            return self.fail_v("type-info");
        }
        return self.symaddr(&s, SK_DATA);
    }

    fn custom_attr(
        self: &mut Self,
        c: &mut cbe::CEmit,
        em: ModuleId,
        target: DefId,
        attr_ty: TypeId,
        res_ty: TypeId,
        mode: u8,
    ) Value {
        let mut s = String::new();
        if !c.ca_need(em, target, attr_ty, res_ty, mode, &mut s) {
            return self.fail_v("custom-attr");
        }
        return self.symaddr(&s, SK_DATA);
    }
}

extend Lower {
    // The layout of aggregate `(rm, rt)` from its members' offsets and classes, a `void` one empty.
    fn fields_layout(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId) lay::Layout {
        let y = *Lower::ast(c, rm).type_at(rt);
        let mut dm = y.module;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT {
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
        }
        if y.kind != TypeKind::TYPE_FUNCTION && (dn == NODE_NONE || Lower::ast(c, dm).attr_of(dn, AttrKind::ATTR_ALIGN) != null) {
            return lay::Layout { ok: false };
        }
        // The engine refuses a type that grows through its members for its depth: each level would
        // retry every member. The cases this serves nest a few levels.
        if self.fl_depth >= 8 {
            return lay::Layout { ok: false };
        }
        let mut fl = self.take_fields();
        self.fl_depth += 1;
        let ok = self.fields_of(c, rm, rt, &mut fl);
        self.fl_depth -= 1;
        if !ok {
            return lay::Layout { ok: false };
        }
        let mut size: u64 = 0;
        let mut al: u64 = 1;
        for k in 0..fl.len() {
            let f = fl[k];
            let mut ti = TyI {
                cls: VC_SCALAR,
                mty: f.mty,
                size: type_bytes(f.mty, self.pkg.ptr_bytes),
                align: type_bytes(f.mty, self.pkg.ptr_bytes),
            };
            let tok = f.t == TYPE_NONE || self.ty(c, f.m, f.t, &mut ti);
            if !tok {
                return lay::Layout { ok: false };
            }
            let end = f.off as u64 + ti.size as u64;
            if end > size {
                size = end;
            }
            if !f.packed && ti.align as u64 > al {
                al = ti.align;
            }
        }
        self.give_fields(fl);
        return lay::Layout { ok: true, size: round_up(size as u32, al as u32), align: al };
    }
}

extend Lower {
    // The members of the extern enum of variant `vd`, empty when no extern block declares it.
    fn extern_enum_members(a: &Ast, vd: NodeId) NodeList {
        let its = a.at_const(a.root).as_data.program.items;
        for i in 0..its.len {
            let n = a.at_const(a.list(its)[i as usize]);
            if n.kind != NodeKind::NODE_EXTERN_BLOCK {
                continue;
            }
            let inner = n.as_data.extern_block.items;
            for j in 0..inner.len {
                let e = a.at_const(a.list(inner)[j as usize]);
                if e.kind != NodeKind::NODE_ENUM {
                    continue;
                }
                let ms = a.ext(a.list(inner)[j as usize]).aggregate.members;
                for k in 0..ms.len {
                    if a.list(ms)[k as usize] == vd {
                        return ms;
                    }
                }
            }
        }
        return NodeList { start: 0, len: 0 };
    }
}

extend Lower {
    // Run the tests under the evaluator, spread over workers with an evaluator each. A test CTFE ran to
    // its end (no call it cannot run, no budget) must end alike: returning, or trapping with the same
    // class of trap at the same statement of the test. A test CTFE does not support must end as the
    // test expects. A test past a budget is not compared. A mismatch is reported; true when none.
    fn ctfe_agrees(self: &mut Self, pk: *const loader::Package) bool {
        if self.ctfe.len() == 0 {
            return true;
        }
        let mut by = Map::<u64, u32>::new();
        for i in 0..self.tests.len() {
            by.insert(self.tests[i].m as u64 << 32 | self.tests[i].node as u64, i as u32);
        }
        // The runs: the symbols of the tests to run, and per entry of `ctfe` its test, NONE for a test that
        // does not run (an FFI call, a body the emission did not lower, CTFE past a budget).
        let n = self.ctfe.len();
        let mut syms = Vector::<u32>::with_capacity(n);
        let mut test_of = Vector::<u32>::with_capacity(n);
        for i in 0..n {
            let r = self.ctfe.at(i);
            let ti = by.get(&(r.m as u64 << 32 | r.node as u64));
            if r.ffi || ti.is_none() || ctfe_budget(r.kind) {
                test_of.push(NONE);
            } else {
                test_of.push(*ti.unwrap());
                syms.push(self.pkg.find_symbol(&self.tests[(*ti.unwrap()) as usize].sym));
            }
        }
        let nr = syms.len();
        let jobs = (unsafe (*pk).jobs) as usize;
        let nw = if jobs < 2 || nr < 2 {
            1usize
        } else if jobs < nr {
            jobs
        } else {
            nr
        };
        // Worker w runs w, w + nw, ...: long tests cluster by file.
        let mut outs = Vector::<Vector<le::Outcome>>::with_capacity(nw);
        for _ in 0..nw {
            outs.push(Vector::<le::Outcome>::new());
        }
        if nw == 1 {
            eval_task(EvalTask { pkg: &self.pkg, syms: &syms, w: 0, nw: 1, outs: outs.index_mut(0) });
        } else {
            let wg = psync::WaitGroup::new();
            for w in 0..nw {
                wg.add(1);
                let t = EvalTask { pkg: &self.pkg, syms: &syms, w: w, nw: nw, outs: outs.index_mut(w) };
                let wgc = wg.clone();
                launch || {
                    eval_task(t);
                    wgc.done();
                };
            }
            wg.wait_masked();
        }
        let mut ran: u64 = 0;
        let mut alone: u64 = 0;
        let mut bad: u64 = 0;
        let mut bad_c: u64 = 0;
        let mut ffi: u64 = 0;
        let mut budget: u64 = 0;
        let stats = stdlib::getenv("SC_LIR_STATS") != null;
        let mut j: usize = 0;
        for i in 0..n {
            let r = self.ctfe.at(i);
            let k = r.kind;
            if test_of[i] == NONE {
                if ctfe_budget(k) {
                    budget += 1;
                } else {
                    ffi += 1;
                }
                continue;
            }
            let t = &self.tests[test_of[i] as usize];
            let o = outs.at(j % nw).at(j / nw);
            j += 1;
            let lk = trap_class(o);
            let ctfe_ran = k != iri::IT_TRAP_UNSUPPORTED;
            if o.kind == le::EV_FFI {
                ffi += 1;
                if stats {
                    eprint("lir: ctfe: {}: the evaluator calls FFI: {}\n", t.sym.as_str(), o.msg.as_str());
                }
                continue;
            }
            if lk == iri::IT_TRAP_BUDGET_STEPS || lk == iri::IT_TRAP_BUDGET_MEMORY || lk == iri::IT_TRAP_BUDGET_DEPTH {
                budget += 1;
                continue;
            }
            // CTFE's run is the oracle; where CTFE does not run a test that makes no FFI call, the test's
            // own expectation is: it passes, or with `should_panic` it traps.
            let same = if ctfe_ran {
                lk == k && (k == iri::IT_TRAP_NONE || o.top.line == r.line && o.top.col == r.col)
            } else {
                lk == iri::IT_TRAP_NONE != r.panics
            };
            if ctfe_ran {
                ran += 1;
            } else {
                alone += 1;
            }
            if same {
                continue;
            }
            bad += 1;
            if ctfe_ran {
                bad_c += 1;
            }
            if bad <= 20 || stats {
                let mut lt = String::new();
                le::outcome_text(&self.pkg, o, &mut lt);
                if ctfe_ran {
                    eprint(
                        "lir: ctfe: {}: CTFE kind {} \"{}\" at {}:{}, the evaluator {} (test statement {}:{})\n",
                        t.sym.as_str(),
                        k,
                        r.msg.as_str(),
                        r.line,
                        r.col,
                        lt.as_str(),
                        o.top.line,
                        o.top.col,
                    );
                } else {
                    eprint(
                        "lir: ctfe: {}: the test {}, the evaluator {} (test statement {}:{})\n",
                        t.sym.as_str(),
                        ast::pick(r.panics, "panics", "passes"),
                        lt.as_str(),
                        o.top.line,
                        o.top.col,
                    );
                }
            }
        }
        if bad != 0 || stats {
            eprint(
                "lir: ctfe: {} tests: {} compared with CTFE ({} disagree), {} CTFE does not finish checked against their expectation ({} fail it), {} call FFI, {} past a budget\n",
                self.ctfe.len(),
                ran,
                bad_c,
                alone,
                bad - bad_c,
                ffi,
                budget,
            );
        }
        return bad == 0;
    }
}

// Whether CTFE trap kind `k` ends a run at a budget: steps, memory, depth, an evaluation cycle, a value
// too large.
const fn ctfe_budget(k: u8) bool {
    return k == iri::IT_TRAP_BUDGET_STEPS || k == iri::IT_TRAP_BUDGET_MEMORY || k == iri::IT_TRAP_BUDGET_DEPTH || k == iri::IT_TRAP_CYCLE || k == iri::IT_TRAP_TOO_LARGE;
}

// One worker of `ctfe_agrees`: the tests `w`, `w + nw`, ... of `syms`, each run's outcome pushed to
// `outs` in that order.
struct EvalTask {
    pub(package) pkg: *const Package,
    pub(package) syms: *const Vector<u32>,
    pub(package) w: usize,
    pub(package) nw: usize,
    pub(package) outs: *mut Vector<le::Outcome>,
}

extend EvalTask as Copy {}

// Each task reads the package and the symbols, which outlive the tasks, and writes its own outcomes.
unsafe extend EvalTask as Send {}

fn eval_task(t: EvalTask) {
    let syms = unsafe &*t.syms;
    let outs = unsafe &mut *t.outs;
    let mut ev = le::Eval::new(unsafe &*t.pkg);
    ev.max_steps = EVAL_STEPS;
    let mut i = t.w;
    while i < syms.len() {
        outs.push(ev.run(syms[i], []));
        i += t.nw;
    }
}

// The interpreter's trap kind of evaluator outcome `o`: a lowered check's panic is the trap the
// interpreter raises for it.
const fn trap_class(o: &le::Outcome) u8 {
    if o.kind == le::EV_OK {
        return iri::IT_TRAP_NONE;
    }
    if o.kind != iri::IT_TRAP_PANIC {
        return o.kind;
    }
    let m = o.msg.as_str();
    if m.starts_with("attempt to shift") {
        return iri::IT_TRAP_UB_SHIFT;
    }
    if m == "attempt to divide by zero" || m == "attempt to calculate the remainder with a divisor of zero" {
        return iri::IT_TRAP_UB_DIV_ZERO;
    }
    if m.starts_with("attempt to ") && m.ends_with(" with overflow") {
        return iri::IT_TRAP_UB_OVERFLOW;
    }
    return ast::pick(
        m.starts_with("index out of bounds") || m == "range out of bounds",
        iri::IT_TRAP_UB_OOB,
        iri::IT_TRAP_PANIC,
    );
}

// The 1-based line and column of byte `pos` of `src`.
const fn line_col(src: str, pos: u32, line: &mut u32, col: &mut u32) {
    let mut l: u32 = 1;
    let mut st: usize = 0;
    let end = if pos as usize > src.len() {
        src.len()
    } else {
        pos as usize
    };
    for k in 0..end {
        if src.byte_at(k) == b'\n' {
            l += 1;
            st = k + 1;
        }
    }
    *line = l;
    *col = (end - st) as u32 + 1;
}

// ---- Static data ----

// One static object being rendered: its bytes and relocations.
struct DataBuf {
    pub(package) bytes: Vector<u8>,
    pub(package) relocs: Vector<Reloc>,
}

extend Lower {
    /// Define constant or static `name` of type `(em, ty)` with CTFE value `v` as package data:
    /// read-only `ro`, thread-local `tls`, aligned to at least `align`. A value CTFE gives no static
    /// form refuses the definition (reported by the check).
    pub(package) fn static_value(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &mut iri::Interp,
        name: str,
        em: ModuleId,
        ty: TypeId,
        v: iri::IVal,
        ro: bool,
        tls: bool,
        align: u64,
    ) {
        self.err = "";
        self.bm = em;
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, em, ty, &mut ti) {
            self.data_fail(name);
            return;
        }
        let mut d = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
        d.bytes.resize_default(ti.size as usize);
        if self.dump.len() != 0 && self.dump.as_str() == name {
            eprint("lir: data {}: value kind {}\n", name, v.kind);
        }
        if v.kind == iri::IV_OBJ {
            let sr = cev.capture(v, true);
            if !sr.ok {
                self.data_fail(name);
                return;
            }
            self.static_group(c, cev, name, sr.root, ro, tls, align);
            return;
        }
        if v.kind == iri::IV_INT || v.kind == iri::IV_BOOL {
            put_le(&mut d.bytes, 0, v.i as u64, ti.size);
        } else if v.kind == iri::IV_FLOAT {
            let bits = if ti.mty == T_F32 {
                fl::f32_bits(v.f as f32) as u64
            } else {
                fl::f64_bits(v.f)
            };
            put_le(&mut d.bytes, 0, bits, ti.size);
        } else if v.kind == iri::IV_STR {
            // A `str` view of the literal's bytes: the span indexes its own module's source.
            let src = Lower::p(c).modules.at(v.tm as usize).source.as_str();
            let a0 = (v.i >> 32) as usize;
            let b0 = (v.i & 0xFFFFFFFF) as usize;
            if b0 > src.len() || a0 >= b0 || ti.size != 2 * self.pkg.ptr_bytes {
                self.data_fail(name);
                return;
            }
            let mut tmp = String::new();
            let mut bytes = String::new();
            cbe::str_const_bytes(src.slice(a0, b0), v.f as i64, &mut tmp, &mut bytes);
            let n = bytes.len() as u64;
            let s = self.rodata(&mut bytes);
            d.relocs.push(Reloc { offset: 0, sym: s, addend: 0 });
            put_le(&mut d.bytes, self.pkg.ptr_bytes, n, self.pkg.ptr_bytes);
        } else if !(v.kind == iri::IV_PTR && v.i == 0) {
            self.data_fail(name);
            return;
        }
        self.data_define(name, ti, ro, tls, align, &d);
    }

    /// Define constant `name` of type `(em, ty)` as zero bytes.
    pub(package) fn static_zero(
        self: &mut Self,
        c: &mut cbe::CEmit,
        name: str,
        em: ModuleId,
        ty: TypeId,
        ro: bool,
        tls: bool,
        align: u64,
    ) {
        self.err = "";
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, em, ty, &mut ti) {
            self.data_fail(name);
            return;
        }
        let d = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
        self.data_define(name, ti, ro, tls, align, &d);
    }

    /// Define static object group `root` of `cev` (a constant's, a type descriptor's) as `name` and
    /// its auxiliaries `name__ct<k>` (read-only), as the C path names them.
    pub(package) fn static_group(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &iri::Interp,
        name: str,
        root: u32,
        ro: bool,
        tls: bool,
        align: u64,
    ) {
        self.err = "";
        let groupn = cev.static_at(root).groupn;
        for gi in root..root + groupn {
            let g = cev.static_at(gi);
            if gi != root && (g.parent != iri::S_NO_PARENT || g.inode != NODE_NONE) {
                continue;
            }
            let mut ti = TyI { cls: 0 };
            if !self.obj_ty(c, cev, gi, &mut ti) {
                self.data_fail(name);
                return;
            }
            if gi != root && ti.size == 0 {
                continue; // a zero-sized object's references name the sentinel
            }
            let mut d = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
            d.bytes.resize_default(ti.size as usize);
            if !self.write_obj(c, cev, name, gi, 0, &mut d) {
                self.data_fail(name);
                return;
            }
            let mut sn = String::from_str(name);
            if gi != root {
                sn.format_into("__ct{}", g.ord - 1);
            }
            self.data_define(&sn, ti, gi != root || ro, gi == root && tls, ast::pick(gi == root, align, 1u64), &d);
        }
    }

    // The data symbol `name` of class `ti` with `d`'s bytes and relocations.
    fn data_define(self: &mut Self, name: str, ti: TyI, ro: bool, tls: bool, align: u64, d: &DataBuf) {
        let s = self.pkg.symbol(name, ast::pick(tls, SK_TLS, SK_DATA));
        if self.pkg.syms[s as usize].def != NONE {
            return; // defined by an emission another emitter repeated
        }
        let mut al = ast::pick(ti.align == 0, 1u64, ti.align);
        if align > al {
            al = align;
        }
        let mut n = d.bytes.len();
        while n > 0 && d.bytes[n - 1] == 0 {
            n -= 1;
        }
        if !self.pkg.add_data(s, ti.size, log2(al as u32) as u8, ro, d.bytes[0..n], d.relocs[0..d.relocs.len()]) {
            self.data_fail(name);
        }
    }

    fn data_fail(self: &mut Self, name: str) {
        if self.dump.len() != 0 && self.dump.as_str() == name {
            eprint("lir: data {} refused: {}\n", name, self.err);
        }
        self.fails.push(
            LFail { sym: String::from_str(name), why: ast::pick(self.err.len() == 0, "static-data", self.err) },
        );
    }

    // The class of standalone or embedded static object `gi`.
    fn obj_ty(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, gi: u32, out: &mut TyI) bool {
        let g = cev.static_at(gi);
        let shape = g.shape;
        if g.vt != TYPE_NONE {
            return self.ty(c, g.vm, g.vt, out);
        }
        if shape == iri::SS_HEAP || shape == iri::SS_ARRAY || shape == iri::SS_CELL {
            if !self.elem_ty(c, cev, gi, out) {
                return false;
            }
            if shape != iri::SS_CELL {
                let n = ast::pick(g.n == 0, 1u32, g.n);
                *out = TyI { cls: VC_MEM, mty: T_NONE, size: out.size * n, align: out.align };
            }
            return true;
        }
        let nb = self.push_obj_args(c, g);
        let ok = self.decl_ty(c, g.dm, g.dn, out);
        c.mg.pop_subs(nb);
        return ok;
    }

    // The element type of array or heap object `gi`, the value type of a cell: the recorded one, the element of the
    // array (or the type) an item's object declares, a share of the parent's place for an embedded array, else the type
    // of its first typed slot; a refusal when none is known (offsets need the element's size).
    fn elem_ty(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, gi: u32, out: &mut TyI) bool {
        let g = cev.static_at(gi);
        if g.ety != TYPE_NONE {
            return self.ty(c, g.etm, g.ety, out);
        }
        let n = g.slots.len() as u32;
        if g.inode != NODE_NONE {
            let a = Lower::ast(c, g.im);
            let tn = a.at_const(g.inode).as_data.const_def.ty;
            if tn != NODE_NONE {
                let mut rm = g.im;
                let mut rt = TYPE_NONE;
                let y = Lower::resolved(c, g.im, a.type_of(tn), &mut rm, &mut rt);
                // A cell holds the item's value whole.
                if y.kind == TypeKind::TYPE_ARRAY && g.shape != iri::SS_CELL {
                    return self.ty(c, rm, y.as_data.arr.elem, out);
                }
                return self.ty(c, rm, rt, out);
            }
        }
        if g.parent != iri::S_NO_PARENT && n != 0 {
            // The parent's place holds the whole array: each element its share.
            let mut pt = TyI { cls: 0 };
            let mut po: u32 = 0;
            let mut zal: u64 = 0;
            if !self.slot_ty(c, cev, g.parent, g.pslot, &mut po, &mut zal, &mut pt) {
                return false;
            }
            *out = TyI { cls: VC_MEM, mty: T_NONE, size: pt.size / n, align: pt.align };
            return true;
        }
        for k in 0..n {
            let sl = *g.slots.at(k as usize);
            if sl.ty != TYPE_NONE {
                return self.ty(c, sl.tm, sl.ty, out);
            }
        }
        if n == 0 {
            *out = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
            return true;
        }
        return self.fail("static-elem");
    }

    // Bind the generic parameters of static object `g`'s aggregate to its recorded arguments.
    fn push_obj_args(self: &mut Self, c: &mut cbe::CEmit, g: &iri::StaticObj) usize {
        let dm = g.dm;
        let a = Lower::ast(c, dm);
        let gens = a.ext(g.dn).aggregate.generics;
        let mut nb: usize = 0;
        for i in 0..gens.len {
            if i as u8 >= g.nargs {
                break;
            }
            c.mg.push_sub(dm, a.list(gens)[i as usize], g.am[i as usize], g.at[i as usize]);
            nb += 1;
        }
        return nb;
    }

    // The class of aggregate declaration `(dm, dn)` under the bindings in place.
    fn decl_ty(self: &mut Self, c: &mut cbe::CEmit, dm: ModuleId, dn: NodeId, out: &mut TyI) bool {
        let a = Lower::ast(c, dm);
        if a.at_const(dn).kind == NodeKind::NODE_ENUM {
            if !a.enum_has_payload(dn) {
                let tb = (lay::bare_int(Lower::p(c), dm, dn) & ~ast::ENUM_INT_SIGNED) as u32;
                *out = TyI { cls: VC_MEM, mty: T_NONE, size: tb, align: tb };
                return true;
            }
            let mut el = EnumL { ok: false };
            if !self.enum_shape(c, dm, dn, &mut el) {
                return false;
            }
            *out = TyI { cls: VC_MEM, mty: T_NONE, size: el.size, align: el.align };
            return true;
        }
        let mut fl = Vector::<FieldAt>::new();
        if !self.decl_fields(c, dm, dn, &mut fl) {
            return false;
        }
        let mut size: u32 = 0;
        let mut al: u32 = 1;
        for k in 0..fl.len() {
            let f = fl[k];
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, f.m, f.t, &mut ti) {
                return false;
            }
            if f.off + ti.size > size {
                size = f.off + ti.size;
            }
            if !f.packed && ti.align > al {
                al = ti.align;
            }
        }
        if let Some(at) = a.attr_ref(dn, AttrKind::ATTR_ALIGN) {
            let mut v = at.arg as u64;
            if at.expr {
                let av = a.attr_value(dn, AttrKind::ATTR_ALIGN);
                if !av.ok {
                    return self.fail("align");
                }
                v = av.v;
            }
            if v as u32 > al {
                al = v as u32;
            }
        }
        *out = TyI { cls: VC_MEM, mty: T_NONE, size: round_up(size, al), align: al };
        return true;
    }

    // Write static object `gi` at offset `off` of `d`.
    fn write_obj(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, name: str, gi: u32, off: u32, d: &mut DataBuf) bool {
        let g = cev.static_at(gi);
        let shape = g.shape;
        let nslots = g.slots.len() as u32;
        if shape == iri::SS_CELL {
            return nslots == 0 || self.write_slot(c, cev, name, gi, 0, off, g.etm, g.ety, d);
        }
        if shape == iri::SS_ARRAY || shape == iri::SS_HEAP {
            let mut ei = TyI { cls: 0 };
            if !self.elem_ty(c, cev, gi, &mut ei) {
                return false;
            }
            for k in 0..nslots {
                if !self.write_slot(c, cev, name, gi, k, off + k * ei.size, g.etm, g.ety, d) {
                    return false;
                }
            }
            return true;
        }
        let nb = self.push_obj_args(c, g);
        let ok = self.write_agg(c, cev, name, gi, off, d);
        c.mg.pop_subs(nb);
        return ok;
    }

    // `write_obj` for a struct, union or enum object, its arguments bound.
    fn write_agg(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, name: str, gi: u32, off: u32, d: &mut DataBuf) bool {
        let g = cev.static_at(gi);
        let dm = g.dm;
        let dn = g.dn;
        let a = Lower::ast(c, dm);
        let nslots = g.slots.len() as u32;
        if g.shape == iri::SS_ENUM {
            let ms = a.ext(dn).aggregate.members;
            let ord = g.slots.at(0).i;
            if ord < 0 || ord as u32 >= ms.len {
                return true; // C writes `{0}`
            }
            let vid = a.list(ms)[ord as usize];
            let mut dv: i64 = 0;
            if !self.variant_value(c, dm, vid, &mut dv) {
                return false;
            }
            if !a.enum_has_payload(dn) {
                put_le(&mut d.bytes, off, dv as u64, lay::bare_int(Lower::p(c), dm, dn) & ~ast::ENUM_INT_SIGNED);
                return true;
            }
            let mut el = EnumL { ok: false };
            if !self.enum_shape(c, dm, dn, &mut el) {
                return false;
            }
            if el.niche.kind != lay::NK_NONE && vid != el.some {
                put_le(&mut d.bytes, off + el.niche.off, el.niche.none, el.niche.bytes);
                return true;
            }
            let mut fl = Vector::<FieldAt>::new();
            if !self.decl_fields(c, dm, dn, &mut fl) {
                return false;
            }
            for i in 0..fl.len() {
                let f = fl[i];
                if f.idx == 0xFFFFFFFF {
                    put_le(&mut d.bytes, off + f.off, dv as u64, type_bytes(f.mty, self.pkg.ptr_bytes));
                } else if f.variant == vid && f.idx + 1 < nslots {
                    if !self.write_slot(c, cev, name, gi, f.idx + 1, off + f.off, f.m, f.t, d) {
                        return false;
                    }
                }
            }
            return true;
        }
        let mut fl = Vector::<FieldAt>::new();
        if !self.decl_fields(c, dm, dn, &mut fl) {
            return false;
        }
        let uact = g.uactive;
        for i in 0..fl.len() {
            let f = fl[i];
            if f.idx >= nslots || uact >= 0 && f.idx != uact as u32 {
                continue;
            }
            if !self.write_slot(c, cev, name, gi, f.idx, off + f.off, f.m, f.t, d) {
                return false;
            }
        }
        return true;
    }

    // Write slot `k` of static object `gi`, of type `(m, t)`, at offset `off` of `d`.
    fn write_slot(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &iri::Interp,
        name: str,
        gi: u32,
        k: u32,
        off: u32,
        m: ModuleId,
        t: TypeId,
        d: &mut DataBuf,
    ) bool {
        let g = cev.static_at(gi);
        let sl = *g.slots.at(k as usize);
        if sl.kind == iri::SK_ZERO || sl.kind == iri::SK_NULL {
            return true;
        }
        if sl.kind == iri::SK_AGG {
            return self.write_obj(c, cev, name, sl.child(), off, d);
        }
        if sl.kind == iri::SK_REL {
            for ri in 0..g.rels.len() {
                let r = *g.rels.at(ri);
                if r.slot == k {
                    return self.data_reloc(c, cev, name, r, off, d);
                }
            }
            return true;
        }
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, t, &mut ti) || ti.cls != VC_SCALAR {
            return self.fail("static-slot");
        }
        let bits = if sl.kind == iri::SK_FLOAT && ti.mty == T_F32 {
            fl::f32_bits(sl.f() as f32) as u64
        } else {
            sl.i as u64
        };
        put_le(&mut d.bytes, off, bits, ti.size);
        return true;
    }

    // The relocation of slot `r` at offset `off` of `d`: a function, the sentinel of a zero-sized
    // object, an item's storage, or a place in an object of the group.
    fn data_reloc(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &iri::Interp,
        name: str,
        r: iri::SRel,
        off: u32,
        d: &mut DataBuf,
    ) bool {
        let mut sn = String::new();
        if r.kind == iri::SREL_FN {
            let tgt = c.mg.method_target(r.fm, r.fnode);
            if !c.mg.fn_sym(r.fm, r.fnode, tgt, &mut sn) {
                return self.fail("static-fn");
            }
            let k = self.pkg.symbol(&sn, SK_FUNC);
            d.relocs.push(Reloc { offset: off, sym: k, addend: 0 });
            return self.ref_sig(c, k, r.fm, r.fnode);
        }
        let t = cev.static_at(r.target);
        let mut ti = TyI { cls: 0 };
        if !self.obj_ty(c, cev, r.target, &mut ti) {
            return false;
        }
        if t.ety != TYPE_NONE && ti.size == 0 && t.inode == NODE_NONE {
            let lo = c.mg.layout_sub(t.etm, t.ety);
            let al: u64 = ast::pick(lo.ok && lo.align > 1, lo.align, 1u64);
            d.relocs.push(Reloc { offset: off, sym: self.sentinel_sym(c, al), addend: 0 });
            return true;
        }
        // The place: an element or a field of the target, inside its standalone owner.
        let mut add: u32 = 0;
        let mut zal: u64 = 0;
        if r.toff != 0 && !self.slot_off(c, cev, r.target, r.toff, &mut add, &mut zal) {
            return false;
        }
        if zal != 0 {
            // A zero-sized place: the sentinel, as every zero-sized address.
            d.relocs.push(Reloc { offset: off, sym: self.sentinel_sym(c, zal), addend: 0 });
            return true;
        }
        let mut o = r.target;
        for _ in 0..1024 {
            let og = cev.static_at(o);
            if og.parent == iri::S_NO_PARENT || og.inode != NODE_NONE {
                break;
            }
            let mut so: u32 = 0;
            if !self.slot_off(c, cev, og.parent, og.pslot, &mut so, &mut zal) {
                return false;
            }
            add += so;
            o = og.parent;
        }
        let og = cev.static_at(o);
        if og.inode != NODE_NONE {
            if !c.mg.const_sym(og.im, og.inode, &mut sn) {
                return self.fail("static-item");
            }
        } else {
            sn.push_str(name);
            if og.ord != 0 {
                sn.format_into("__ct{}", og.ord - 1);
            }
        }
        d.relocs.push(Reloc { offset: off, sym: self.pkg.symbol(&sn, SK_DATA), addend: add });
        return true;
    }

    // The offset of slot `k` inside static object `gi`; `zal` the alignment of the slot's type when it is
    // zero-sized, else 0.
    fn slot_off(self: &mut Self, c: &mut cbe::CEmit, cev: &iri::Interp, gi: u32, k: u32, out: &mut u32, zal: &mut u64) bool {
        let mut st = TyI { cls: 0 };
        return self.slot_ty(c, cev, gi, k, out, zal, &mut st);
    }

    // `slot_off`, and the slot's type into `st`.
    fn slot_ty(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &iri::Interp,
        gi: u32,
        k: u32,
        out: &mut u32,
        zal: &mut u64,
        st: &mut TyI,
    ) bool {
        let g = cev.static_at(gi);
        let shape = g.shape;
        *zal = 0;
        if shape == iri::SS_CELL || shape == iri::SS_ARRAY || shape == iri::SS_HEAP {
            if !self.elem_ty(c, cev, gi, st) {
                return false;
            }
            *out = ast::pick(shape == iri::SS_CELL, 0u32, k * st.size);
        } else {
            let nb = self.push_obj_args(c, g);
            let ok = self.field_slot(c, g, k, out, st);
            c.mg.pop_subs(nb);
            if !ok {
                return false;
            }
        }
        if st.size == 0 {
            *zal = ast::pick(st.align > 1, st.align, 1u32);
        }
        return true;
    }

    // The offset and the type of field slot `k` of struct or enum object `g`, its arguments bound.
    fn field_slot(self: &mut Self, c: &mut cbe::CEmit, g: &iri::StaticObj, k: u32, out: &mut u32, st: &mut TyI) bool {
        let mut fl = Vector::<FieldAt>::new();
        if !self.decl_fields(c, g.dm, g.dn, &mut fl) {
            return false;
        }
        let mut variant = NODE_NONE;
        let mut idx = k;
        if g.shape == iri::SS_ENUM {
            let a = Lower::ast(c, g.dm);
            let ms = a.ext(g.dn).aggregate.members;
            variant = a.list(ms)[g.slots.at(0).i as usize];
            idx = k - 1;
        }
        for i in 0..fl.len() {
            if fl[i].idx == idx && fl[i].variant == variant {
                *out = fl[i].off;
                return self.ty(c, fl[i].m, fl[i].t, st);
            }
        }
        return self.fail("static-place");
    }
}

// The integer type of niche `k`'s word.
const fn niche_int(k: lay::Niche) u8 {
    return if k.bytes == 1 {
        T_I8
    } else if k.bytes == 2 {
        T_I16
    } else if k.bytes == 4 {
        T_I32
    } else {
        T_I64
    };
}

// `v`'s low `n` bytes, little-endian, at `off` of `b`.
const fn put_le(b: &mut Vector<u8>, off: u32, v: u64, n: u32) {
    for i in 0..n {
        if i < 8 {
            b[(off + i) as usize] = (v >> (8 * i) as u64) as u8;
        }
    }
}

extend Lower {
    /// Define array-literal constant `name` of type `(em, ty)` from its elements `els` (module `cm`'s
    /// literals and struct initializers), as the C path renders it: an array, a vector's lanes, or a
    /// view of the data array `name__data`.
    pub(package) fn static_elems(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &mut iri::Interp,
        name: str,
        em: ModuleId,
        ty: TypeId,
        cm: ModuleId,
        els: NodeList,
        ro: bool,
        tls: bool,
        align: u64,
    ) {
        self.err = "";
        self.bm = em;
        let mut rm = em;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, em, ty, &mut rm, &mut rt);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, em, ty, &mut ti) {
            self.data_fail(name);
            return;
        }
        let a = Lower::ast(c, cm);
        let mut view = false;
        let erm = rm;
        let mut ert = TYPE_NONE;
        if y.kind == TypeKind::TYPE_INSTANCE && Lower::ast(c, rm).instance(y.as_data.inst).n > 0 && y.kind != TypeKind::TYPE_SIMD {
            view = true;
            ert = Lower::ast(c, rm).instance(y.as_data.inst).args[0];
        } else if y.kind == TypeKind::TYPE_ARRAY {
            ert = y.as_data.arr.elem;
        } else if y.kind == TypeKind::TYPE_SIMD {
            ert = y.as_data.elem;
        }
        let mut ei = TyI { cls: 0 };
        if ert == TYPE_NONE || !self.ty(c, erm, ert, &mut ei) {
            self.data_fail(name);
            return;
        }
        let mut d = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
        d.bytes.resize_default((ei.size * els.len) as usize);
        for k in 0..els.len {
            if !self.write_elem(c, cev, cm, a.list(els)[k as usize], k * ei.size, erm, ert, &mut d) {
                self.data_fail(name);
                return;
            }
        }
        if !view {
            if d.bytes.len() < ti.size as usize {
                d.bytes.resize_default(ti.size as usize);
            }
            self.data_define(name, ti, ro, tls, align, &d);
            return;
        }
        // The view: the data array, or the aligned sentinel for none.
        let mut v = DataBuf { bytes: Vector::<u8>::new(), relocs: Vector::<Reloc>::new() };
        v.bytes.resize_default(ti.size as usize);
        let ds = if els.len == 0 {
            self.sentinel_sym(c, ast::pick(ei.align > 1, ei.align, 1u64))
        } else {
            let mut dn = String::from_str(name);
            dn.push_str("__data");
            self.data_define(
                &dn,
                TyI { cls: VC_MEM, mty: T_NONE, size: ei.size * els.len, align: ei.align },
                true,
                false,
                0,
                &d,
            );
            self.pkg.symbol(&dn, SK_DATA)
        };
        v.relocs.push(Reloc { offset: 0, sym: ds, addend: 0 });
        put_le(&mut v.bytes, self.pkg.ptr_bytes, els.len, self.pkg.ptr_bytes);
        self.data_define(name, ti, ro, tls, align, &v);
    }

    // Write element `eid` (module `cm`) of type `(m, t)` at offset `off` of `d`: a literal (its CTFE
    // value; a string as a view of its bytes) or a struct initializer, member by member.
    fn write_elem(
        self: &mut Self,
        c: &mut cbe::CEmit,
        cev: &mut iri::Interp,
        cm: ModuleId,
        eid: NodeId,
        off: u32,
        m: ModuleId,
        t: TypeId,
        d: &mut DataBuf,
    ) bool {
        let a = Lower::ast(c, cm);
        let n = a.at_const(eid);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, t, &mut ti) {
            return false;
        }
        if n.kind == NodeKind::NODE_STRUCT_INITIALIZER {
            let mut rm = m;
            let mut rt = TYPE_NONE;
            let _ = Lower::resolved(c, m, t, &mut rm, &mut rt);
            let mut fl = self.take_fields();
            if !self.fields_of(c, rm, rt, &mut fl) {
                return false;
            }
            let fls = n.as_data.struct_initializer.fields;
            for i in 0..fls.len {
                let fi = a.list(fls)[i as usize];
                let fd = a.resolution_def(a.at_const(fi).as_data.field_initializer.name);
                let mut hit = false;
                for k in 0..fl.len() {
                    if fl[k].node == fd.node {
                        hit = true;
                        if !self.write_elem(
                            c,
                            cev,
                            cm,
                            a.at_const(fi).as_data.field_initializer.value,
                            off + fl[k].off,
                            fl[k].m,
                            fl[k].t,
                            d,
                        ) {
                            return false;
                        }
                    }
                }
                if !hit {
                    return self.fail("static-field");
                }
            }
            self.give_fields(fl);
            return true;
        }
        if n.kind != NodeKind::NODE_LITERAL {
            return self.fail("static-element");
        }
        let tk = n.as_literal().token_type;
        if tk == tt::TokenType::StringLiteral || tk == tt::TokenType::ByteStringLiteral || tk == tt::TokenType::MatchertextLiteral {
            if ti.size != 2 * self.pkg.ptr_bytes {
                return self.fail("static-string");
            }
            let rsp = n.as_data.literal.raw;
            let src = Lower::p(c).modules.at(cm as usize).source.as_str();
            let mut tmp = String::new();
            let mut bytes = String::new();
            cbe::str_const_bytes(src.slice(rsp.start as usize, rsp.end as usize), tk as i64, &mut tmp, &mut bytes);
            let len = bytes.len() as u64;
            let s = self.rodata(&mut bytes);
            d.relocs.push(Reloc { offset: off, sym: s, addend: 0 });
            put_le(&mut d.bytes, off + self.pkg.ptr_bytes, len, self.pkg.ptr_bytes);
            return true;
        }
        if tk == tt::TokenType::Null {
            return true;
        }
        let v = cev.eval(cm, eid);
        if ti.cls != VC_SCALAR {
            return self.fail("static-literal");
        }
        let bits = if v.kind == iri::IV_FLOAT && ti.mty == T_F32 {
            fl::f32_bits(v.f as f32) as u64
        } else if v.kind == iri::IV_FLOAT {
            fl::f64_bits(v.f)
        } else if v.kind == iri::IV_INT || v.kind == iri::IV_BOOL {
            v.i as u64
        } else {
            return self.fail("static-literal");
        };
        put_le(&mut d.bytes, off, bits, ti.size);
        return true;
    }
}

extend Lower {
    fn push_binds(self: &Self, c: &mut cbe::CEmit) {
        for k in 0..self.binds.len() {
            c.mg.push_msub(self.binds[k]);
        }
    }

    // Whether `cl` is a generic function or a method of a generic or keyed extend: a call of it binds the
    // callee's generic parameters (`bind_callee`).
    fn generic_callee(self: &Self, c: &mut cbe::CEmit, cl: DefId) bool {
        if cl.node == NODE_NONE {
            return false;
        }
        let fd = Lower::ast(c, cl.module).at_const(cl.node);
        return fd.kind == NodeKind::NODE_FUNCTION && (Lower::ast(c, cl.module).ext(cl.node).function.generics.len != 0 || c.mg.in_generic_extend(
            cl.module,
            cl.node,
        ) || c.mg.in_keyed_extend(cl.module, cl.node));
    }

    // `binds`: the bindings of the instance generic call `t` calls (`CEmit::callee_binds`; `snapped`:
    // already there, from its symbol) past the active ones; empty for a concrete callee.
    fn bind_callee(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, t: &irc::Terminator, snapped: bool) {
        if !self.generic_callee(c, t.callee) {
            self.binds.clear();
            return;
        }
        if !snapped {
            c.callee_binds(b, t, &mut self.binds);
        }
        let base = c.mg.subs.len();
        // Keep the callee's own: the active ones lead the copy.
        let mut k: usize = 0;
        while base + k < self.binds.len() {
            self.binds[k] = self.binds[base + k];
            k += 1;
        }
        self.binds.truncate(k);
    }
}

// ---- Tidying ----

// The scratch of `Lower::tidy`, kept across bodies.
struct Tidy {
    pub(package) bmap: Vector<u32>, // a block's new index; NONE when unreached
    pub(package) fwd: Vector<u32>, // the edge a block's lone live `jmp` takes (NONE for any other), then its predecessor count, then the block merged after it
    pub(package) jp: Vector<u32>, // the predecessor a block merges into; NONE when it stays
    pub(package) psub: Vector<Value>, // a merged block's parameter: the value its predecessor passes; VNONE for others
    pub(package) puse: Vector<u32>, // the live uses of each parameter
    pub(package) hoisted: Vector<bool>, // a live constant, defined once at the entry
    pub(package) consts: Vector<u32>, // the constants the entry defines, by instruction
    pub(package) ckey: Map<u64, u32>, // a constant's key: its first instruction
    pub(package) imap: Vector<u32>, // an instruction's new index; NONE when dropped
    pub(package) pmap: Vector<u32>, // a parameter's new index
    pub(package) work: Vector<u32>,
    pub(package) uses: Vector<Value>,
    pub(package) done: Vector<bool>, // a pool edge already renumbered
    pub(package) insts: Vector<Inst>,
    pub(package) locs: Vector<u32>,
    pub(package) params: Vector<u8>,
    pub(package) blocks: Vector<Block>,
    pub(package) counts: Vector<u64>,
    // Slot forwarding (`forward_slots`).
    pub(package) kill: Vector<bool>, // a copy forwarding dropped
    pub(package) smap: Vector<u32>, // an instruction's slot when it is a `slotaddr`, else NONE; then a slot's new index
    pub(package) srep: Vector<u32>, // the slot a slot became (itself when it stays)
    pub(package) snuse: Vector<u32>, // a slot's uses
    pub(package) sseen: Vector<u32>, // its uses before the instruction at hand
    pub(package) sblk: Vector<u32>, // the block of all its uses; NONE before the first, MULTI for several
    pub(package) sfirst: Vector<u32>, // its first use
    pub(package) slast: Vector<u32>, // its last use so far, and that use's block
    pub(package) slastb: Vector<u32>,
    pub(package) sesc: Vector<bool>, // its address goes beyond a load, a store, a copy or a fill of it
    pub(package) uat: Vector<u32>, // per instruction, its uses (`lv::uses_edges`) in `ul`: `ul[uat[i]..uat[i + 1]]`
    pub(package) ul: Vector<Value>,
}

extend Tidy {
    const fn new() Tidy {
        return Tidy {};
    }
}

const MULTI: u32 = 0xFFFFFFFE;

// Whether value `u`, a slot's address, is only the address instruction `t` reads or writes through:
// a load's or a store's address, a copy's destination or source, a fill's destination.
const fn slot_access(t: Inst, u: Value) bool {
    if t.op == O_LOAD {
        return true;
    }
    if t.op == O_STORE || t.op == O_MEMSET {
        return t.a == u && t.b != u && t.c != u;
    }
    return t.op == O_MEMCPY && t.c != u;
}

// The signature code of scalar machine type `t`: an `i8` or `i16` of a signed type with SIG_SEXT.
const fn sig_code(t: u8, signed: bool) u32 {
    return t as u32 | ast::pick(signed && (t == T_I8 || t == T_I16), SIG_SEXT, 0);
}

// The signature code of a scalar result of `(m, t)`, machine type `mty`: `sig_code`, a `bool`'s with
// SIG_BOOL, a reference's with SIG_NONNULL.
fn ret_code(c: &cbe::CEmit, m: ModuleId, t: TypeId, mty: u8) u32 {
    let known = t != TYPE_NONE;
    let mut nn: u32 = 0;
    if known && mty == T_PTR {
        let mut rm = m;
        let mut rt = t;
        if Lower::resolved(c, m, t, &mut rm, &mut rt).kind == TypeKind::TYPE_REFERENCE {
            nn = SIG_NONNULL;
        }
    }
    return sig_code(mty, known && Lower::signed(c, m, t)) | ast::pick(
        known && mty == T_I8 && Lower::builtin(c, m, t) == BuiltinType::BT_BOOL,
        SIG_BOOL,
        0,
    ) | nn;
}

// Whether instruction `t` has no effect but its value: dropped when nothing uses it.
const fn pure_inst(t: Inst) bool {
    let op = t.op;
    return op >= O_ICONST && op <= O_MUL || op >= O_AND && op <= O_INTTOPTR || op == O_PTRADD || op == O_SELECT || op == O_RETADDR || op == O_SECRET || op == O_PUBLIC || op == O_LOAD && (t.aux & MEM_VOLATILE) == 0;
}

extend Lower {
    // Compact the finished body: drop the pure instructions nothing uses, send each edge to a block
    // that only jumps on (and has no rare mark) to that jump's target, drop the blocks the entry no
    // longer reaches, and renumber what is left in block order. Every step is linear in the body.
    // The tidy body, then slot forwarding over its merged blocks, which a second pass applies.
    fn tidy(self: &mut Self) {
        fill(&mut self.td.kill, self.b.insts.len(), false);
        self.tidy_pass(false);
        // The first pass left every block reached; a forwarding moves no edge.
        let forwarded = self.forward_slots();
        if forwarded {
            self.tidy_pass(true);
        }
        self.drop_unused_slots(!forwarded && self.b.slots.len() >= 2);
        if self.b.tail_call && self.fold_tail_ret_jmps() {
            fill(&mut self.td.kill, self.b.insts.len(), false);
            self.tidy_pass(false);
        }
    }

    // In a `@tail_call` body, fold `call ...; jmp b_ret(v)` into `call ...; ret v` when `b_ret`
    // only returns its block parameter (or void), so every codegen target sees a direct tail return
    // even without LIR optimization (`-O0` / debug / test builds).
    const fn fold_tail_ret_jmps(self: &mut Self) bool {
        let mut changed = false;
        let nb = self.b.blocks.len();
        for bi in 0..nb {
            let bk = self.b.blocks[bi];
            if bk.len < 2 {
                continue;
            }
            let ti = bk.start + bk.len - 1;
            let ci = ti - 1;
            let call_i = self.b.insts[ci as usize];
            let tm = self.b.insts[ti as usize];
            if call_i.op != O_CALL && call_i.op != O_CALLIND || tm.op != O_JMP {
                continue;
            }
            let e = tm.a;
            let tb = self.b.edge_target(e);
            let tbk = self.b.blocks[tb as usize];
            if tbk.len != 1 {
                continue;
            }
            let rt = self.b.insts[tbk.start as usize];
            if rt.op != O_RET {
                continue;
            }
            let mut rv = rt.a;
            if rv != VNONE && (rv & VPARAM) != 0 {
                let p = rv & ~VPARAM;
                if p >= tbk.param_start && p < tbk.param_start + tbk.param_len as u32 {
                    rv = self.b.edge_arg(e, p - tbk.param_start);
                }
            }
            if rv == ci && call_i.ty != T_NONE || rv == VNONE && call_i.ty == T_NONE {
                self.b.insts[ti as usize] = Inst { op: O_RET, ty: T_NONE, aux: 0, a: rv, b: VNONE, c: VNONE };
                changed = true;
            }
        }
        return changed;
    }

    // One tidy pass; with `reached`, every block of the body is reached (no `tidy_reach`).
    fn tidy_pass(self: &mut Self, reached: bool) {
        let nb = self.b.blocks.len();
        let ni = self.b.insts.len();
        self.fold_conversions();
        if reached {
            self.td.bmap.truncate(0);
            for k in 0..nb {
                self.td.bmap.push(k as u32);
            }
        } else {
            self.tidy_reach();
        }
        // Liveness: the instructions with an effect in a reached block, then what they use.
        fill(&mut self.td.imap, ni, NONE);
        self.td.work.truncate(0);
        for k in 0..nb {
            if self.td.bmap[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                if !pure_inst(self.b.insts[i as usize]) && !self.td.kill[i as usize] {
                    self.td.imap[i as usize] = 0;
                    self.td.work.push(i);
                }
            }
        }
        fill(&mut self.td.puse, self.b.params.len(), 0);
        while self.td.work.len() != 0 {
            let i = self.td.work.pop().unwrap();
            lv::uses_edges(&self.b, self.b.insts[i as usize], &mut self.td.uses);
            for u in 0..self.td.uses.len() {
                let v = self.td.uses[u];
                let d = v & ~VFLAG;
                if (v & VPARAM) != 0 {
                    self.td.puse[(v & ~VPARAM) as usize] += 1;
                } else if self.td.imap[d as usize] == NONE {
                    self.td.imap[d as usize] = 0;
                    self.td.work.push(d);
                }
            }
        }
        // Threading: a reached block whose one live instruction is a `jmp` forwards: one of no
        // parameter, or one that passes its parameters on in order.
        fill(&mut self.td.fwd, nb, NONE);
        let mut any = false;
        for k in 1..nb {
            let bk = self.b.blocks[k];
            if self.td.bmap[k] == NONE {
                continue;
            }
            let end = bk.start + bk.len - 1;
            let j = self.b.insts[end as usize];
            // Not a block with a rare mark: the mark is its edge's (a hinted branch's rare side that only
            // jumps on), which the block its jump enters has no place for.
            let mut only = j.op == O_JMP && (bk.flags & BLOCK_RARE) == 0 && (bk.param_len == 0 || self.b.edge_nargs(j.a) == bk.param_len as u32);
            // Each parameter is used by the `jmp` alone: the edges that bypass the block pass it on.
            for q in 0..bk.param_len as u32 {
                only = only && self.b.edge_arg(j.a, q) == (VPARAM | bk.param_start + q) && self.td.puse[(bk.param_start + q) as usize] == 1;
            }
            let mut i = bk.start;
            while only && i < end {
                only = self.td.imap[i as usize] == NONE;
                i += 1;
            }
            if only {
                self.td.fwd[k] = self.b.insts[end as usize].a;
                any = true;
            }
        }
        if any {
            for k in 0..nb {
                if self.td.bmap[k] == NONE {
                    continue;
                }
                let bk = self.b.blocks[k];
                let ti = (bk.start + bk.len - 1) as usize;
                let t = self.b.insts[ti];
                if t.op == O_JMP {
                    self.b.insts.index_mut(ti).a = self.thread(t.a, nb);
                } else if t.op == O_BR {
                    let e1 = self.thread(t.b, nb);
                    let e2 = self.thread(t.c, nb);
                    self.b.insts.index_mut(ti).b = e1;
                    self.b.insts.index_mut(ti).c = e2;
                } else if t.op == O_SWITCH {
                    for q in 0..t.aux as u32 + 1 {
                        let e = self.thread(self.b.switch_edge(t, q), nb);
                        self.b.pool[(t.c + q) as usize] = e;
                    }
                }
            }
            self.tidy_reach();
        }
        // Merging: a block of no parameter whose one predecessor `jmp`s to it continues that block.
        let _ = self.tidy_merges();
        // Renumber: the constants, one of each, first; then the blocks left (a run of merged blocks
        // as one), their parameters and live instructions in block order.
        let mut n = self.hoist_constants();
        let mut np: u32 = 0;
        fill(&mut self.td.pmap, self.b.params.len(), NONE);
        for k in 0..nb {
            if self.td.bmap[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            for q in 0..bk.param_len as u32 {
                self.td.pmap[(bk.param_start + q) as usize] = np;
                np += 1;
            }
            let mut cur = k as u32;
            for _ in 0..nb {
                let nx = self.td.fwd[cur as usize];
                let ck = self.b.blocks[cur as usize];
                for i in ck.start..ck.start + ck.len - ast::pick(nx != NONE, 1u32, 0) {
                    if self.td.imap[i as usize] != NONE && !self.td.hoisted[i as usize] {
                        self.td.imap[i as usize] = n;
                        n += 1;
                    }
                }
                if nx == NONE {
                    break;
                }
                cur = nx;
            }
        }
        self.td.insts.truncate(0);
        self.td.locs.truncate(0);
        self.td.params.truncate(0);
        self.td.blocks.truncate(0);
        let have_counts = self.b.counts.len() == nb;
        self.td.counts.truncate(0);
        fill(&mut self.td.done, self.b.pool.len(), false);
        for k in 0..nb {
            if self.td.bmap[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            let start = self.td.insts.len() as u32;
            let ps = self.td.params.len() as u32;
            for q in 0..bk.param_len as u32 {
                self.td.params.push(self.b.params[(bk.param_start + q) as usize]);
            }
            if k == 0 {
                for q in 0..self.td.consts.len() {
                    self.td.insts.push(self.b.insts[self.td.consts[q] as usize]);
                    self.td.locs.push(0);
                }
            }
            let mut cur = k as u32;
            for _ in 0..nb {
                let nx = self.td.fwd[cur as usize];
                let ck = self.b.blocks[cur as usize];
                for i in ck.start..ck.start + ck.len - ast::pick(nx != NONE, 1u32, 0) {
                    if self.td.imap[i as usize] != NONE && !self.td.hoisted[i as usize] {
                        let t = self.renumber(self.b.insts[i as usize]);
                        self.td.insts.push(t);
                        self.td.locs.push(self.b.locs[i as usize]);
                    }
                }
                if nx == NONE {
                    break;
                }
                cur = nx;
            }
            self.td.blocks.push(
                Block {
                    start: start,
                    len: self.td.insts.len() as u32 - start,
                    param_start: ast::pick(bk.param_len == 0, 0u32, ps),
                    param_len: bk.param_len,
                    flags: bk.flags,
                },
            );
            if have_counts {
                self.td.counts.push(self.b.counts[k]);
            }
        }
        self.td.insts = replace(&mut self.b.insts, replace(&mut self.td.insts, Vector::<Inst>::new()));
        self.td.locs = replace(&mut self.b.locs, replace(&mut self.td.locs, Vector::<u32>::new()));
        self.td.params = replace(&mut self.b.params, replace(&mut self.td.params, Vector::<u8>::new()));
        self.td.blocks = replace(&mut self.b.blocks, replace(&mut self.td.blocks, Vector::<Block>::new()));
        if have_counts {
            self.td.counts = replace(&mut self.b.counts, replace(&mut self.td.counts, Vector::<u64>::new()));
            self.td.counts.truncate(0);
        }
        self.td.blocks.truncate(0);
    }

    // Copy forwarding: a slot S whose uses are all in one block, each a load, a store, a copy or a fill
    // through its address, and whose last use copies it whole into slot D (all of D, or its start: an
    // aggregate's first field), becomes D, and the copy goes,
    // when nothing uses D between S's first use and the copy and, when D's address goes further,
    // nothing there reads or writes memory through another address. A value built in temporaries and
    // moved into its variable then fills the variable's slot alone. Whether a copy went.
    fn forward_slots(self: &mut Self) bool
        panics if true
    {
        let ni = self.b.insts.len();
        let ns = self.b.slots.len();
        fill(&mut self.td.kill, ni, false);
        if ns < 2 {
            return false;
        }
        fill(&mut self.td.smap, ni, NONE);
        for i in 0..ni {
            if self.b.insts[i].op == O_SLOTADDR {
                self.td.smap[i] = self.b.insts[i].a;
            }
        }
        fill(&mut self.td.snuse, ns, 0);
        fill(&mut self.td.sblk, ns, NONE);
        fill(&mut self.td.sesc, ns, false);
        // A tidy pass ran: every block is reached, and the blocks hold the instructions in order. Each
        // instruction's uses, once (`uat`, `ul`).
        let nb = self.b.blocks.len();
        fill(&mut self.td.uat, ni + 1, 0);
        self.td.ul.truncate(0);
        for k in 0..nb {
            let bk = self.b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = self.b.insts[i as usize];
                lv::uses_edges(&self.b, t, &mut self.td.uses);
                self.td.uat[i as usize] = self.td.ul.len() as u32;
                self.td.ul.extend_copy(&self.td.uses);
                self.td.uat[i as usize + 1] = self.td.ul.len() as u32;
                for q in 0..self.td.uses.len() {
                    let u = self.td.uses[q];
                    if !self.is_slot_addr(u) {
                        continue;
                    }
                    let sl = self.td.smap[u as usize] as usize;
                    self.td.snuse[sl] += 1;
                    self.td.sblk[sl] = ast::pick(
                        self.td.sblk[sl] == NONE || self.td.sblk[sl] == k as u32,
                        k as u32,
                        MULTI,
                    );
                    if !slot_access(t, u) {
                        self.td.sesc[sl] = true;
                    }
                }
            }
        }
        fill(&mut self.td.srep, ns, 0);
        for sl in 0..ns {
            self.td.srep[sl] = sl as u32;
        }
        fill(&mut self.td.sseen, ns, 0);
        fill(&mut self.td.sfirst, ns, NONE);
        fill(&mut self.td.slast, ns, NONE);
        fill(&mut self.td.slastb, ns, NONE);
        let mut any = false;
        for k in 0..nb
            invariant self.b.slots.view().len() == ns as int && self.td.srep.view().len() == ns as int && self.td.sesc.view().len() == ns as int && self.td.sblk.view().len() == ns as int && self.td.sseen.view().len() == ns as int && self.td.snuse.view().len() == ns as int && self.td.sfirst.view().len() == ns as int && self.td.slast.view().len() == ns as int && self.td.slastb.view().len() == ns as int
        {
            let bk = self.b.blocks[k];
            // The last instruction of the block that may reach memory through an unknown address.
            let mut opaque = NONE;
            for i in bk.start..bk.start + bk.len
                invariant self.b.slots.view().len() == ns as int && self.td.srep.view().len() == ns as int && self.td.sesc.view().len() == ns as int && self.td.sblk.view().len() == ns as int && self.td.sseen.view().len() == ns as int && self.td.snuse.view().len() == ns as int && self.td.sfirst.view().len() == ns as int && self.td.slast.view().len() == ns as int && self.td.slastb.view().len() == ns as int
            {
                let t = self.b.insts[i as usize];
                if t.op == O_MEMCPY && self.forward_copy(t, i, k as u32, opaque) {
                    any = true;
                    continue;
                }
                for q in self.td.uat[i as usize]..self.td.uat[i as usize + 1]
                    invariant self.b.slots.view().len() == ns as int && self.td.srep.view().len() == ns as int && self.td.sesc.view().len() == ns as int && self.td.sblk.view().len() == ns as int && self.td.sseen.view().len() == ns as int && self.td.snuse.view().len() == ns as int && self.td.sfirst.view().len() == ns as int && self.td.slast.view().len() == ns as int && self.td.slastb.view().len() == ns as int
                {
                    let u = self.td.ul[q as usize];
                    if !self.is_slot_addr(u) {
                        continue;
                    }
                    let sl = self.slot_rep(self.td.smap[u as usize]) as usize;
                    self.td.sseen[sl] += 1;
                    if self.td.sfirst[sl] == NONE {
                        self.td.sfirst[sl] = i;
                    }
                    self.td.slast[sl] = i;
                    self.td.slastb[sl] = k as u32;
                }
                let mem = t.op == O_LOAD || t.op == O_STORE || t.op == O_MEMSET || t.op == O_MEMCPY;
                let through_slots = mem && self.is_slot_addr(t.a) && (t.op != O_MEMCPY || self.is_slot_addr(t.b));
                if mem && !through_slots || !mem && !pure_inst(t) {
                    opaque = i;
                }
            }
        }
        if !any {
            return false;
        }
        for i in 0..ni {
            if self.b.insts[i].op == O_SLOTADDR {
                let r = self.slot_rep(self.b.insts[i].a);
                self.b.insts.index_mut(i).a = r;
            }
        }
        return true;
    }

    // `forward_copy` of copy `t`, instruction `i` of block `k`, whose last instruction that may reach
    // memory through an unknown address is `opaque`: whether it forwarded the source slot into the
    // destination slot and dropped the copy.
    fn forward_copy(self: &mut Self, t: Inst, i: u32, k: u32, opaque: u32) bool
        requires self.td.srep.view().len() == self.b.slots.view().len() && self.td.sesc.view().len() == self.b.slots.view().len() && self.td.sblk.view().len() == self.b.slots.view().len() && self.td.sseen.view().len() == self.b.slots.view().len() && self.td.snuse.view().len() == self.b.slots.view().len() && self.td.sfirst.view().len() == self.b.slots.view().len() && self.td.slast.view().len() == self.b.slots.view().len() && self.td.slastb.view().len() == self.b.slots.view().len()
        panics if true
        ensures self.b.slots.view().len() == old(self.b.slots.view()).len() && self.td.srep.view().len() == old(self.td.srep.view()).len() && self.td.sesc.view().len() == old(self.td.sesc.view()).len() && self.td.sblk.view().len() == old(self.td.sblk.view()).len() && self.td.sseen.view().len() == old(self.td.sseen.view()).len() && self.td.snuse.view().len() == old(self.td.snuse.view()).len() && self.td.sfirst.view().len() == old(self.td.sfirst.view()).len() && self.td.slast.view().len() == old(self.td.slast.view()).len() && self.td.slastb.view().len() == old(self.td.slastb.view()).len() && self.td.kill.view().len() == old(self.td.kill.view()).len() && self.td.smap.view().len() == old(self.td.smap.view()).len() && self.td.uat.view().len() == old(self.td.uat.view()).len()
    {
        if !self.is_slot_addr(t.a) || !self.is_slot_addr(t.b) || (t.c & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let ct = self.b.insts[t.c as usize];
        if ct.op != O_ICONST {
            return false;
        }
        let n = ct.a as u64 | ct.b as u64 << 32;
        let d = self.slot_rep(self.td.smap[t.a as usize]) as usize;
        let sl = self.slot_rep(self.td.smap[t.b as usize]) as usize;
        let first = ast::pick(self.td.sfirst[sl] == NONE, i, self.td.sfirst[sl]);
        let ok = sl != d && !self.td.sesc[sl] && self.td.sblk[sl] == k && self.td.sseen[sl] + 1 == self.td.snuse[sl] && self.b.slots[sl].size as u64 == n && self.b.slots[d].size as u64 >= n && !(self.td.slastb[d] == k && self.td.slast[d] >= first) && (!self.td.sesc[d] || opaque == NONE || opaque < first);
        if !ok {
            return false;
        }
        self.td.kill[i as usize] = true;
        self.td.srep[sl] = d as u32;
        self.td.snuse[d] = self.td.snuse[d] + self.td.snuse[sl] - 2;
        self.td.sseen[d] = self.td.sseen[d] + self.td.sseen[sl];
        self.td.sblk[d] = ast::pick(self.td.sblk[d] == NONE || self.td.sblk[d] == k, k, MULTI);
        if self.td.sfirst[d] == NONE || self.td.sfirst[sl] < self.td.sfirst[d] {
            self.td.sfirst[d] = self.td.sfirst[sl];
        }
        if self.td.slast[sl] != NONE {
            self.td.slast[d] = self.td.slast[sl];
            self.td.slastb[d] = k;
        }
        let al = self.b.slots[sl].align_log2;
        if al > self.b.slots[d].align_log2 {
            self.b.slots.index_mut(d).align_log2 = al;
        }
        return true;
    }

    // Whether value `v` is a slot's address (`forward_slots`).
    const fn is_slot_addr(self: &Self, v: Value) bool
        panics if (v & (VPARAM | VFLAG)) == 0 && v as int >= self.td.smap.view().len()
        ensures |r| !r || v as int < self.td.smap.view().len()
    {
        return (v & (VPARAM | VFLAG)) == 0 && self.td.smap[v as usize] != NONE;
    }

    // The slot slot `s` became (`forward_slots`).
    const fn slot_rep(self: &Self, s: u32) u32
        panics if true
        ensures |r| r as int < self.td.srep.view().len()
    {
        let mut r = s;
        for _ in 0..self.td.srep.len() {
            let p = self.td.srep[r as usize];
            if p == r {
                return r;
            }
            r = p;
        }
        panic("a slot forwarding chain is acyclic");
    }

    // Drop the slots no instruction takes the address of, and renumber the others in order. With
    // `counted`, `forward_slots` counted each slot's uses (`snuse`) on this body: a tidy pass left a
    // `slotaddr` only where something uses it.
    fn drop_unused_slots(self: &mut Self, counted: bool) {
        let ns = self.b.slots.len();
        fill(&mut self.td.smap, ns, NONE);
        if counted {
            for sl in 0..ns {
                if self.td.snuse[sl] != 0 {
                    self.td.smap[sl] = 0;
                }
            }
        } else {
            for i in 0..self.b.insts.len() {
                if self.b.insts[i].op == O_SLOTADDR {
                    self.td.smap[self.b.insts[i].a as usize] = 0;
                }
            }
        }
        let mut n: u32 = 0;
        for sl in 0..ns {
            if self.td.smap[sl] != NONE {
                self.td.smap[sl] = n;
                self.b.slots.set(n as usize, self.b.slots[sl]);
                n += 1;
            }
        }
        if n as usize == ns {
            return;
        }
        self.b.slots.truncate(n as usize);
        for i in 0..self.b.insts.len() {
            if self.b.insts[i].op == O_SLOTADDR {
                let to = self.td.smap[self.b.insts[i].a as usize];
                self.b.insts.index_mut(i).a = to;
            }
        }
    }

    // `jp`: for each reached block of no parameter, but the entry, whose one predecessor reaches it
    // by a `jmp` and has its flags, that predecessor; NONE for the others, which `bmap` renumbers.
    // `fwd`: the block merged after each block; NONE when none is. The number of merged blocks.
    fn tidy_merges(self: &mut Self) u32 {
        let nb = self.b.blocks.len();
        fill(&mut self.td.fwd, nb, 0);
        fill(&mut self.td.jp, nb, NONE);
        for k in 0..nb {
            if self.td.bmap[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            let t = self.b.insts[(bk.start + bk.len - 1) as usize];
            for q in 0..edge_count(t) {
                let to = self.b.edge_target(edge_of(&self.b, t, q)) as usize;
                self.td.fwd[to] += 1;
                if t.op == O_JMP {
                    self.td.jp[to] = k as u32;
                }
            }
        }
        let mut m: u32 = 0;
        self.td.jp[0] = NONE;
        for k in 1..nb {
            let bk = self.b.blocks[k];
            let p = self.td.jp[k];
            if p == NONE || self.td.fwd[k] != 1 || self.b.blocks[p as usize].flags != bk.flags {
                self.td.jp[k] = NONE;
            } else {
                m += 1;
            }
        }
        fill(&mut self.td.psub, self.b.params.len(), VNONE);
        if m == 0 {
            fill(&mut self.td.fwd, nb, NONE);
            return 0;
        }
        // A merged block's parameters are the values its predecessor's `jmp` passes.
        for k in 1..nb {
            let p = self.td.jp[k];
            let bk = self.b.blocks[k];
            if p == NONE || bk.param_len == 0 {
                continue;
            }
            let pb = self.b.blocks[p as usize];
            let e = self.b.insts[(pb.start + pb.len - 1) as usize].a;
            for q in 0..bk.param_len as u32 {
                self.td.psub[(bk.param_start + q) as usize] = self.b.edge_arg(e, q);
            }
        }
        // `fwd`: the block merged after each, read before renumbering rewrites the edges.
        for k in 0..nb {
            self.td.fwd[k] = if self.td.bmap[k] != NONE || self.td.jp[k] != NONE {
                self.chain_next(k as u32)
            } else {
                NONE
            };
        }
        let mut n: u32 = 0;
        for k in 0..nb {
            if self.td.bmap[k] != NONE && self.td.jp[k] == NONE {
                self.td.bmap[k] = n;
                n += 1;
            } else {
                self.td.bmap[k] = NONE;
            }
        }
        return m;
    }

    // The block merged after block `k` (its `jmp`'s target); NONE when none is.
    const fn chain_next(self: &Self, k: u32) u32 {
        let bk = self.b.blocks[k as usize];
        let t = self.b.insts[(bk.start + bk.len - 1) as usize];
        if t.op != O_JMP {
            return NONE;
        }
        let to = self.b.edge_target(t.a);
        return ast::pick(self.td.jp[to as usize] != NONE, to, NONE);
    }

    // Number the live constants of the reached blocks from 0, one per value (an operation, a type
    // and an immediate): `consts` lists the first of each, `hoisted` marks them all, and `imap`
    // sends each to its first. The entry defines them: it dominates every use. The count.
    fn hoist_constants(self: &mut Self) u32 {
        let nb = self.b.blocks.len();
        fill(&mut self.td.hoisted, self.b.insts.len(), false);
        self.td.consts.truncate(0);
        self.td.ckey.clear();
        for k in 0..nb {
            if self.td.bmap[k] == NONE && self.td.jp[k] == NONE {
                continue;
            }
            let bk = self.b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = self.b.insts[i as usize];
                if self.td.imap[i as usize] == NONE || t.op != O_ICONST && t.op != O_FCONST && t.op != O_SYMADDR && t.op != O_SLOTADDR {
                    continue;
                }
                // A thread-local variable's address is the running thread's: computed where it is read.
                if t.op == O_SYMADDR && self.pkg.syms[self.b.syms[t.a as usize] as usize].kind == SK_TLS {
                    continue;
                }
                self.td.hoisted[i as usize] = true;
                let key = (t.op as u64 << 56 | t.ty as u64 << 48 | t.b as u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ t.a as u64;
                let mut at = NONE;
                if let Some(f) = self.td.ckey.get(&key) {
                    let r = self.b.insts[(*f) as usize];
                    if r.op == t.op && r.ty == t.ty && r.aux == t.aux && r.a == t.a && r.b == t.b {
                        at = *f;
                    }
                }
                if at != NONE {
                    self.td.imap[i as usize] = self.td.imap[at as usize];
                    continue;
                }
                if !self.td.ckey.contains_key(&key) {
                    self.td.ckey.insert(key, i);
                }
                self.td.imap[i as usize] = self.td.consts.len() as u32;
                self.td.consts.push(i);
            }
        }
        return self.td.consts.len() as u32;
    }

    // Rewrite each integer conversion of an integer constant to the constant it makes.
    fn fold_conversions(self: &mut Self) {
        let ptr = self.pkg.ptr_bytes;
        for i in 0..self.b.insts.len() {
            let t = self.b.insts[i];
            if t.op != O_SEXT && t.op != O_ZEXT && t.op != O_TRUNC || (t.a & (VPARAM | VFLAG)) != 0 || !is_int(t.ty) || t.ty == T_I128 {
                continue;
            }
            let x = self.b.insts[t.a as usize];
            if x.op != O_ICONST || x.ty == T_I128 {
                continue;
            }
            let v = x.b as u64 << 32 | x.a as u64;
            let u = if t.op == O_SEXT {
                sign_extend(v, type_bits(x.ty, ptr)) as u64
            } else {
                v
            };
            let tb = type_bits(t.ty, ptr);
            let r = if tb >= 64 {
                u
            } else {
                u & (1u64 << tb as u64) - 1
            };
            let ins = self.b.insts.index_mut(i);
            ins.op = O_ICONST;
            ins.aux = 0;
            ins.a = r as u32;
            ins.b = (r >> 32) as u32;
            ins.c = VNONE;
        }
    }

    // `bmap`: each block the entry reaches, numbered in block order; NONE for the others.
    fn tidy_reach(self: &mut Self) {
        let nb = self.b.blocks.len();
        fill(&mut self.td.bmap, nb, NONE);
        self.td.work.truncate(0);
        self.td.bmap[0] = 0;
        self.td.work.push(0);
        // Each block enters the stack once.
        while self.td.work.len() != 0 {
            let k = self.td.work.pop().unwrap();
            let bk = self.b.blocks[k as usize];
            let t = self.b.insts[(bk.start + bk.len - 1) as usize];
            for q in 0..edge_count(t) {
                let to = self.b.edge_target(edge_of(&self.b, t, q));
                if self.td.bmap[to as usize] == NONE {
                    self.td.bmap[to as usize] = 0;
                    self.td.work.push(to);
                }
            }
        }
        let mut n: u32 = 0;
        for k in 0..nb {
            if self.td.bmap[k] != NONE {
                self.td.bmap[k] = n;
                n += 1;
            }
        }
    }

    // Edge `e` past the blocks that only jump: a block of no parameter by its `jmp`'s edge, one that
    // passes its parameters on by retargeting `e` (every edge to it passes them alike). At most `nb`
    // steps, so a loop of such blocks stops.
    const fn thread(self: &mut Self, e: u32, nb: usize) u32 {
        let mut x = e;
        for _ in 0..nb {
            let t = self.b.edge_target(x) as usize;
            let f = self.td.fwd[t];
            if f == NONE || f == x {
                break;
            }
            if self.b.blocks[t].param_len == 0 {
                x = f;
            } else {
                self.b.pool[x as usize] = self.b.edge_target(f);
            }
        }
        return x;
    }

    // Value `v` renumbered (a merged block's parameter as the value its predecessor passes).
    const fn renum(self: &Self, v0: Value) Value {
        let mut v = v0;
        for _ in 0..self.td.psub.len() {
            if v == VNONE || (v & VPARAM) == 0 || self.td.psub[(v & ~VPARAM) as usize] == VNONE {
                break;
            }
            v = self.td.psub[(v & ~VPARAM) as usize];
        }
        if v == VNONE {
            return v;
        }
        if (v & VPARAM) != 0 {
            return VPARAM | self.td.pmap[(v & ~VPARAM) as usize];
        }
        return v & VFLAG | self.td.imap[(v & ~VFLAG) as usize];
    }

    // Instruction `t` with its values, edges and their arguments renumbered (a pool list in place;
    // an edge two terminators share, once).
    const fn renumber(self: &mut Self, t0: Inst) Inst {
        let mut t = t0;
        let f = op_info(t.op).form;
        if lv::operand_a(f) {
            t.a = self.renum(t.a);
        }
        if lv::operand_b(f) {
            t.b = self.renum(t.b);
        }
        if lv::operand_c(f) {
            t.c = self.renum(t.c);
        }
        if f == F_CALL || f == F_CALLIND {
            for k in 0..t.aux as u32 {
                let at = (t.c + k) as usize;
                self.b.pool[at] = self.renum(self.b.pool[at]);
            }
        } else if f == F_VOP || f == F_ASM {
            for k in 0..t.b {
                let at = (t.a + k) as usize;
                self.b.pool[at] = self.renum(self.b.pool[at]);
            }
        }
        for k in 0..edge_count(t) {
            let e = edge_of(&self.b, t, k);
            if self.td.done[e as usize] {
                continue;
            }
            self.td.done[e as usize] = true;
            self.b.pool[e as usize] = self.td.bmap[self.b.pool[e as usize] as usize];
            for x in 0..self.b.edge_nargs(e) {
                let at = (e + 2 + x) as usize;
                self.b.pool[at] = self.renum(self.b.pool[at]);
            }
        }
        return t;
    }
}

extend Lower {
    /// Lower derived destructor `sym` of resolved type `(rm, rt)`, under the bindings its use recorded:
    /// `void sym(T *self)` frees each destructible member in order, an enum's under its variant's tag
    /// and a closure env's owned captures. A refusal goes to `fails`.
    /// The destructor `sym` of a type `rt` of module `rm`: with `fb` empty the derived one, which frees
    /// every member; else a user `free`'s wrapper, which calls the user body `fb` and then frees the
    /// members `fields` (their declarations) that body leaves.
    pub(package) fn glue(
        self: &mut Self,
        c: &mut cbe::CEmit,
        rm: ModuleId,
        rt: TypeId,
        sym: str,
        fb: str,
        fields: []NodeId,
    ) bool {
        let s0 = self.pkg.find_symbol(sym);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, rm);
        if !c.spells(rm) {
            // No C renders the destructor: its lowering queues the members' destructors (`drop_at`) and
            // journals them.
            c.collect_demand = cd && Lower::p(c).native;
            c.mg.rec_on = ro;
        }
        let ok = self.glue_i(c, rm, rt, fb, fields);
        return self.synth_end(c, cd, ro, sym, ok);
    }

    // Begin a body the lowering makes without Core IR, in module `m`: the emitter's demand collection and
    // recording pause (their settings returned).
    fn synth_begin(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId) (bool, bool) {
        self.nbodies += 1;
        let cd = c.collect_demand;
        let ro = c.mg.rec_on;
        c.collect_demand = false;
        c.mg.rec_on = false;
        self.err = "";
        self.reset(m);
        self.bm = m;
        self.noret = false;
        self.file = self.file_of(c, m);
        return (cd, ro);
    }

    // End the body `synth_begin` began: when `ok`, finished as function `sym`; else a refusal.
    fn synth_end(self: &mut Self, c: &mut cbe::CEmit, cd: bool, ro: bool, sym: str, ok: bool) bool {
        let done = ok && self.finish(sym);
        c.collect_demand = cd;
        c.mg.rec_on = ro;
        if !done {
            self.fails.push(LFail { sym: String::from_str(sym), why: self.err });
            return false;
        }
        self.tidy();
        let s = self.pkg.symbol(sym, SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pend.push(s);
        return true;
    }

    /// The test wrapper `__sc_test_w_<tm>_<func>(genv)` (`CEmit::emit_test_wrapper`): with `wants` bit 0 a
    /// fixture from `fx_init`, then the call of test `func` with the fixture's address and (bit 1) the
    /// global env, then the fixture's teardown `fx_free` (NODE_NONE: none) and its destructor.
    pub(package) fn test_wrapper(
        self: &mut Self,
        c: &mut cbe::CEmit,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
    ) bool {
        let mut name = String::new();
        name.format_into("__sc_test_w_{}_{}", tm, func);
        let s0 = self.pkg.find_symbol(&name);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, tm);
        let ok = self.test_wrapper_i(c, tm, func, wants, fx_init, fx_free);
        return self.synth_end(c, cd, ro, &name, ok);
    }

    fn test_wrapper_i(
        self: &mut Self,
        c: &mut cbe::CEmit,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
    ) bool {
        let pt: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(pt, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let genv = self.b.param(b0, 0);
        let mut fx = VNONE;
        let mut fxt = TYPE_NONE;
        if (wants & 1) != 0 {
            fxt = c.fn_ret_ty(tm, fx_init);
            if fxt == TYPE_NONE {
                return self.fail("test-fx");
            }
            fx = self.call_init(c, tm, fx_init, fxt);
            if fx == VNONE {
                return false;
            }
        }
        let mut args = Vector::<Value>::new();
        if (wants & 1) != 0 {
            args.push(fx);
        }
        if (wants & 2) != 0 {
            args.push(genv);
        }
        if !self.call_fn(c, tm, func, args[0..args.len()]) {
            return false;
        }
        if (wants & 1) != 0 {
            if fx_free != NODE_NONE {
                let one: []Value = [fx];
                if !self.call_fn(c, tm, fx_free, one) {
                    return false;
                }
            }
            if c.is_destructible(tm, fxt) && !self.drop_at(c, tm, fxt, fx, 0) {
                return false;
            }
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    // The value of init function `(m, f)` (no arguments, of result type `ty`) in memory: its address, the
    // sentinel for a zero-sized one; VNONE on a refusal.
    fn call_init(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, f: NodeId, ty: TypeId) Value {
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, ty, &mut ti) {
            return VNONE;
        }
        let mut s = String::new();
        if !c.mg.fn_sym(m, f, c.mg.method_target(m, f), &mut s) {
            return self.fail_v("test-sym");
        }
        let k = self.sym(&s, SK_FUNC);
        let none: []u32 = [];
        let nv: []Value = [];
        if ti.cls == VC_ZST {
            let sg = self.b.signature(none, 0, false, T_NONE);
            let at = self.b.pool_list(nv);
            let _ = self.inst(O_CALL, T_NONE, 0, k, sg, at);
            return self.sentinel(c, m, ty);
        }
        let slot = self.new_slot(ti);
        if ti.cls == VC_SCALAR {
            let sg = self.b.signature(none, 0, false, ret_code(c, m, ty, ti.mty));
            let at = self.b.pool_list(nv);
            let r = self.inst(O_CALL, ti.mty, 0, k, sg, at);
            self.store(r, slot, 0, false);
            return slot;
        }
        let lt = self.layout_of(c, m, ty, ti);
        let sg = self.b.signature(none, 0, false, AGG | lt);
        let one: [Value; 1] = [slot];
        let at = self.b.pool_list(one[0..1]);
        let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
        return slot;
    }

    /// The wrapper `wn` of extern function `d` (C name `callee`) that C emits beside it
    /// (`CEmit::blk_wrapper_defs`): with `blocking` it moves the call to a blocking thread
    /// (`__sc_blocking_run` with `<wn>_run` and an env of the arguments and the result), else it calls
    /// `callee` itself. Both are module `d.module`'s. A parameter of array type (C copies it) is refused.
    pub(package) fn blk_wrapper(self: &mut Self, c: &mut cbe::CEmit, d: DefId, wn: str, callee: str, blocking: bool) bool {
        let s0 = self.pkg.find_symbol(wn);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let m = d.module;
        let a = Lower::ast(c, m);
        let f = a.ext(d.node).function;
        // The parameters' and the result's types, and the env's layout: each argument, then the result.
        let mut pts = Vector::<TypeId>::new();
        let mut tis = Vector::<TyI>::new();
        let mut offs = Vector::<u32>::new();
        let mut at: u32 = 0;
        let mut al: u32 = 1;
        let mut ok = true;
        for k in 0..f.params.len {
            let pid = a.list(f.params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            let mut ti = TyI { cls: 0 };
            if Lower::is_array(c, m, pt) || Lower::is_sysv_valist(c, m, pt) {
                // An array parameter (or SysV `va_list`) is a pointer to the caller's storage (`param_sig`).
                let pb = self.pkg.ptr_bytes;
                ti = TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb };
            } else {
                ok = self.ty(c, m, pt, &mut ti);
            }
            if !ok {
                break;
            }
            at = round_up(at, ti.align);
            offs.push(at);
            at += ti.size;
            al = ast::pick(ti.align > al, ti.align, al);
            pts.push(pt);
            tis.push(ti);
        }
        let mut rt = TYPE_NONE;
        let mut ri = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
        if ok && f.returns.len == 1 {
            rt = a.type_of(a.list(f.returns)[0]);
            ok = self.ty(c, m, rt, &mut ri);
        }
        if !ok {
            self.fails.push(LFail { sym: String::from_str(wn), why: "blocking-wrapper" });
            return false;
        }
        at = round_up(at, ri.align);
        let roff = at;
        at += ri.size;
        let env = TyI { cls: VC_MEM, mty: T_NONE, size: round_up(at, al), align: al };
        let mut run = String::from_str(wn);
        run.push_str("_run");
        let (cd, ro) = self.synth_begin(c, m);
        let ok1 = self.blk_outer(c, m, &pts, &tis, &offs, rt, ri, roff, env, &run, callee, blocking);
        if !self.synth_end(c, cd, ro, wn, ok1) {
            return false;
        }
        self.own_last(m);
        if !blocking {
            return true;
        }
        let (cd2, ro2) = self.synth_begin(c, m);
        let ok2 = self.blk_run(c, m, &pts, &tis, &offs, rt, ri, roff, callee);
        if !self.synth_end(c, cd2, ro2, &run, ok2) {
            return false;
        }
        self.own_last(m);
        return true;
    }

    // The function `synth_end` just defined is unit `m`'s, not the claim's next chunk's.
    fn own_last(self: &mut Self, m: ModuleId) {
        let s = self.pend.pop().unwrap();
        self.pkg.syms.index_mut(s as usize).unit = m;
    }

    // The signature types of parameters `(m, pts)` of classes `tis` (zero-sized ones take none) and of the
    // result `(m, rt)` of class `ri`: into `ptys`; the entry block's value types into `etys`.
    fn blk_sig(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        rt: TypeId,
        ri: TyI,
        etys: &mut Vector<u8>,
    ) {
        let mut ptys = Vector::<u32>::new();
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_SCALAR {
                ptys.push(sig_code(ti.mty, Lower::signed(c, m, pts[k])));
                etys.push(ti.mty);
            } else if ti.cls == VC_MEM {
                ptys.push(self.param_sig(c, m, pts[k], ti));
                etys.push(T_PTR);
            }
        }
        let mut ret = T_NONE as u32;
        if ri.cls == VC_SCALAR {
            ret = ret_code(c, m, rt, ri.mty);
        } else if ri.cls == VC_MEM {
            ret = AGG | self.layout_of(c, m, rt, ri);
            etys.push(T_PTR);
        }
        self.b.sig = self.b.signature(ptys[0..ptys.len()], ptys.len() as u32, false, ret);
    }

    // The wrapper itself: the arguments into the env, the run on a blocking thread, the result from it; or,
    // not `blocking`, the call of `callee` with the arguments.
    fn blk_outer(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        offs: &Vector<u32>,
        rt: TypeId,
        ri: TyI,
        roff: u32,
        env: TyI,
        run: str,
        callee: str,
        blocking: bool,
    ) bool {
        let mut etys = Vector::<u8>::new();
        self.blk_sig(c, m, pts, tis, rt, ri, &mut etys);
        let sig = self.b.sig;
        let b0 = self.b.add_block(etys[0..etys.len()]);
        self.b.begin(b0);
        let mut ps = Vector::<Value>::new();
        for k in 0..etys.len() {
            ps.push(self.b.param(b0, k as u32));
        }
        let rmem = if ri.cls == VC_MEM {
            ps[ps.len() - 1]
        } else {
            VNONE
        };
        if !blocking {
            let k = self.sym(callee, SK_FUNC);
            let at = self.b.pool_list(ps[0..ps.len()]);
            let r = self.inst(O_CALL, ast::pick(ri.cls == VC_SCALAR, ri.mty, T_NONE), ps.len() as u16, k, sig, at);
            let _ = self.inst(O_RET, T_NONE, 0, ast::pick(ri.cls == VC_SCALAR, r, VNONE), VNONE, VNONE);
            return true;
        }
        let e = self.new_slot(env);
        let mut q: usize = 0;
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_ZST {
                continue;
            }
            let fa = self.ptradd(e, VNONE, 0, offs[k]);
            if ti.cls == VC_SCALAR {
                self.store(ps[q], fa, 0, false);
            } else {
                self.memcpy(fa, ps[q], ti.size);
            }
            q += 1;
        }
        let kr = self.symaddr(run, SK_FUNC);
        let two: []u32 = [T_PTR as u32, T_PTR as u32];
        let rsig = self.b.signature(two, 2, false, T_NONE);
        let args: []Value = [kr, e];
        let at = self.b.pool_list(args);
        let kb = self.sym("__sc_blocking_run", SK_FUNC);
        let _ = self.inst(O_CALL, T_NONE, 2, kb, rsig, at);
        let ra = self.ptradd(e, VNONE, 0, roff);
        let mut r = VNONE;
        if ri.cls == VC_SCALAR {
            r = self.load(ri.mty, ra, 0, false);
        } else if ri.cls == VC_MEM {
            self.memcpy(rmem, ra, ri.size);
        }
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    // `<wn>_run(env)`: the call of `callee` with the env's arguments, its result into the env.
    fn blk_run(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        offs: &Vector<u32>,
        rt: TypeId,
        ri: TyI,
        roff: u32,
        callee: str,
    ) bool {
        let one: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(one, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let e = self.b.param(b0, 0);
        // The callee's signature: the wrapper's.
        let mut etys = Vector::<u8>::new();
        let saved = self.b.sig;
        self.blk_sig(c, m, pts, tis, rt, ri, &mut etys);
        let csig = self.b.sig;
        self.b.sig = saved;
        let mut args = Vector::<Value>::new();
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_ZST {
                continue;
            }
            let fa = self.ptradd(e, VNONE, 0, offs[k]);
            if ti.cls == VC_SCALAR {
                args.push(self.load(ti.mty, fa, 0, false));
            } else {
                // A copy the callee owns: the env's own, which no one reads after.
                args.push(fa);
            }
        }
        let ra = self.ptradd(e, VNONE, 0, roff);
        if ri.cls == VC_MEM {
            args.push(ra);
        }
        let k = self.sym(callee, SK_FUNC);
        let at = self.b.pool_list(args[0..args.len()]);
        let r = self.inst(O_CALL, ast::pick(ri.cls == VC_SCALAR, ri.mty, T_NONE), args.len() as u16, k, csig, at);
        if ri.cls == VC_SCALAR {
            self.store(r, ra, 0, false);
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    // Whether function or data `sym` has a definition.
    const fn defined(self: &Self, sym: str) bool {
        let s = self.pkg.find_symbol(sym);
        return s != NONE && self.pkg.syms[s as usize].def != NONE;
    }

    /// A dyn table's slot `sym(self, args)` (`CEmit::dyn_thunk`) of unit `unit`: the call of `callee` with
    /// `self` first when `env`, then the arguments, of types `(m, ps)`; its result, of types `(m, rs)`.
    pub(package) fn dyn_thunk(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        ps: &Vector<TypeId>,
        rs: &Vector<TypeId>,
        sym: str,
        callee: str,
        env: bool,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, m);
        let ok = self.thunk_i(c, m, ps, rs, callee, env);
        if !self.synth_end(c, cd, ro, sym, ok) {
            return false;
        }
        self.own_last(unit);
        return true;
    }

    fn thunk_i(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        ps: &Vector<TypeId>,
        rs: &Vector<TypeId>,
        callee: str,
        env: bool,
    ) bool {
        let mut ptys = Vector::<u32>::new();
        let mut etys = Vector::<u8>::new();
        ptys.push(T_PTR);
        etys.push(T_PTR);
        for k in 0..ps.len() {
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, m, ps[k], &mut ti) {
                return false;
            }
            if ti.cls == VC_SCALAR {
                ptys.push(sig_code(ti.mty, Lower::signed(c, m, ps[k])));
                etys.push(ti.mty);
            } else if ti.cls == VC_MEM {
                ptys.push(self.param_sig(c, m, ps[k], ti));
                etys.push(T_PTR);
            }
        }
        let mut ret = T_NONE as u32;
        let mut rty = T_NONE;
        if rs.len() == 1 {
            let mut ri = TyI { cls: 0 };
            if !self.ty(c, m, rs[0], &mut ri) {
                return false;
            }
            if ri.cls == VC_SCALAR {
                ret = ret_code(c, m, rs[0], ri.mty);
                rty = ri.mty;
            } else if ri.cls == VC_MEM {
                ret = AGG | self.layout_of(c, m, rs[0], ri);
            }
        } else if rs.len() > 1 {
            let lt = self.pack(c, m, rs);
            if lt == NONE && self.err.len() != 0 {
                return false;
            }
            if lt != NONE {
                ret = AGG | lt;
            }
        }
        if (ret & AGG) != 0 {
            etys.push(T_PTR);
        }
        let n = ptys.len() as u32;
        self.b.sig = self.b.signature(ptys[0..ptys.len()], n, false, ret);
        // A callee without an env takes the arguments only.
        let skip = ast::pick(env, 0u32, 1u32);
        let csig = if env {
            self.b.sig
        } else {
            self.b.signature(ptys[1..ptys.len()], n - 1, false, ret)
        };
        let b0 = self.b.add_block(etys[0..etys.len()]);
        self.b.begin(b0);
        let mut args = Vector::<Value>::new();
        for k in skip..etys.len() as u32 {
            args.push(self.b.param(b0, k));
        }
        let kf = self.sym(callee, SK_FUNC);
        let at = self.b.pool_list(args[0..args.len()]);
        let r = self.inst(O_CALL, rty, args.len() as u16, kf, csig, at);
        let _ = self.inst(O_RET, T_NONE, 0, ast::pick(rty != T_NONE, r, VNONE), VNONE, VNONE);
        return true;
    }

    /// An owned dyn table's `__free` slot `sym(self)` of unit `unit`: the destructor of the value of type
    /// `(sm, st)` at `self`, then its block back to `Global`, or (`at` not TYPE_NONE) to the allocator
    /// `(am, at)` its `Default` rebuilds.
    pub(package) fn dyn_free(
        self: &mut Self,
        c: &mut cbe::CEmit,
        sm: ModuleId,
        st: TypeId,
        am: ModuleId,
        at: TypeId,
        sym: str,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, sm);
        let ok = self.dyn_free_i(c, sm, st, am, at);
        if !self.synth_end(c, cd, ro, sym, ok) {
            return false;
        }
        self.own_last(unit);
        return true;
    }

    fn dyn_free_i(self: &mut Self, c: &mut cbe::CEmit, sm: ModuleId, st: TypeId, am: ModuleId, at: TypeId) bool {
        let one: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(one, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let p = self.b.param(b0, 0);
        let mut rm = sm;
        let mut rt = TYPE_NONE;
        let _ = Lower::resolved(c, sm, st, &mut rm, &mut rt);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, sm, st, &mut ti) || c.is_destructible(rm, rt) && !self.drop_at(c, rm, rt, p, 0) {
            return false;
        }
        if ti.size == 0 {
            // A zero-sized value occupies no bytes: its box holds the sentinel, which was never allocated.
            let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        let pi = self.ptr_int();
        let sz = self.iconst(pi, ti.size);
        let al = self.iconst(pi, ast::pick(ti.align == 0, 1u32, ti.align));
        let dt: []u32 = [T_PTR as u32, T_PTR as u32, pi as u32, pi as u32];
        if at == TYPE_NONE {
            let g = self.sentinel1(c);
            let args: []Value = [g, p, sz, al];
            let _ = self.call_sym("Global__dealloc", args, dt, T_NONE);
        } else {
            // The allocator its `Default` rebuilds: the fat value carries no allocator state.
            let mut ds = String::new();
            let mut dd = String::new();
            let mut ai = TyI { cls: 0 };
            if !c.mg.method_by_name(am, at, "default", &mut ds) || !c.mg.method_by_name(am, at, "dealloc", &mut dd) || !self.ty(
                c,
                am,
                at,
                &mut ai,
            ) {
                return self.fail("dyn-free-allocator");
            }
            let none: []Value = [];
            let nt: []u32 = [];
            let mut a = VNONE;
            if ai.cls == VC_ZST {
                let _ = self.call_sym(&ds, none, nt, T_NONE);
                a = self.sentinel(c, am, at);
            } else if ai.cls == VC_SCALAR {
                let v = self.call_sym(&ds, none, nt, sig_code(ai.mty, Lower::signed(c, am, at)));
                a = self.new_slot(ai);
                self.store(v, a, 0, false);
            } else {
                a = self.new_slot(ai);
                let sr: []Value = [a];
                let _ = self.call_sym(&ds, sr, nt, AGG | self.layout_of(c, am, at, ai));
            }
            let args: []Value = [a, p, sz, al];
            let _ = self.call_sym(&dd, args, dt, T_NONE);
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    /// The dyn table `sym` of unit `unit` (`CEmit::dyn_pair_tabs`): the `__free` slot `free` ("": null),
    /// the erased type's name `tid` when `named`, then the slots `slots`, each a function, or (`data`)
    /// another table.
    pub(package) fn dyn_table(
        self: &mut Self,
        sym: str,
        stem: u64,
        free: str,
        named: bool,
        tid: str,
        slots: &Vector<String>,
        data: &Vector<bool>,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let pb = self.pkg.ptr_bytes;
        let mut rs = Vector::<Reloc>::with_capacity(slots.len() + 2);
        let mut at: u32 = 0;
        if free.len() != 0 {
            rs.push(Reloc { offset: 0, sym: self.pkg.symbol(free, SK_FUNC), addend: 0 });
        }
        at += pb;
        if named {
            let mut bytes = String::from_str(tid);
            rs.push(Reloc { offset: at, sym: self.rodata(&mut bytes), addend: 0 });
            at += pb;
        }
        for k in 0..slots.len() {
            let kd = ast::pick(data[k], SK_DATA, SK_FUNC);
            rs.push(Reloc { offset: at, sym: self.pkg.symbol(slots.at(k).as_str(), kd), addend: 0 });
            at += pb;
        }
        let s = self.pkg.symbol(sym, SK_DATA);
        let none: []u8 = [];
        if !self.pkg.add_data(s, at, log2(pb) as u8, true, none, rs[0..rs.len()]) {
            return false;
        }
        self.pkg.syms.index_mut(s as usize).unit = unit;
        if named {
            self.pkg.dyn_tabs.push((s, stem));
        }
        return true;
    }

    // A dyn call reads word `k` of a table (`dyn_key`), or a `dyn` value may cross to code built apart
    // (`DYN_OUT`): into `Package::dyn_used`, and into the claiming unit's list (`claim`).
    fn dyn_use(self: &mut Self, k: u64) {
        if !self.pkg.dyn_used.contains(&k) {
            self.pkg.dyn_used.insert(k);
        }
        self.pend_dyn.push(k);
    }

    // A call of function `(m, f)` with pointer arguments `args` and no result.
    fn call_fn(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, f: NodeId, args: []Value) bool {
        let mut s = String::new();
        if !c.mg.fn_sym(m, f, c.mg.method_target(m, f), &mut s) {
            return self.fail("test-sym");
        }
        let k = self.sym(&s, SK_FUNC);
        let mut pt = Vector::<u32>::new();
        for _ in 0..args.len() {
            pt.push(T_PTR);
        }
        let sg = self.b.signature(pt[0..pt.len()], args.len() as u32, false, T_NONE);
        let at = self.b.pool_list(args);
        let _ = self.inst(O_CALL, T_NONE, args.len() as u16, k, sg, at);
        return true;
    }

    /// The global test env hooks (`CEmit::emit_test_genv`): `__sc_test_genv_init` keeps the env of `ginit`
    /// in a cell and returns its address; `__sc_test_genv_free(p)` runs teardown `gfree` (NODE_NONE: none)
    /// then the env's destructor.
    pub(package) fn test_genv(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, ginit: NodeId, gfree: NodeId) bool {
        let gt = c.fn_ret_ty(gm, ginit);
        if gt == TYPE_NONE {
            return false;
        }
        let (cd, ro) = self.synth_begin(c, gm);
        let ok = self.genv_init_i(c, gm, ginit, gt);
        if !self.synth_end(c, cd, ro, "__sc_test_genv_init", ok) {
            return false;
        }
        let (cd2, ro2) = self.synth_begin(c, gm);
        let ok2 = self.genv_free_i(c, gm, gfree, gt);
        return self.synth_end(c, cd2, ro2, "__sc_test_genv_free", ok2);
    }

    fn genv_init_i(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, ginit: NodeId, gt: TypeId) bool {
        let none: []u32 = [];
        self.b.sig = self.b.signature(none, 0, false, T_PTR);
        let pb: []u8 = [];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, gm, gt, &mut ti) {
            return false;
        }
        let mut r = VNONE;
        if ti.cls == VC_ZST {
            r = self.call_init(c, gm, ginit, gt);
        } else {
            // The env's cell: a zeroed static of its type, filled by the init's result.
            let s = self.pkg.symbol("__sc_test_genv", SK_DATA);
            if self.pkg.syms[s as usize].def == NONE {
                let nb: []u8 = [];
                let nr: []Reloc = [];
                let _ = self.pkg.add_data(s, ti.size, log2(ti.align) as u8, false, nb, nr);
                self.pend.push(s);
            }
            let v = self.call_init(c, gm, ginit, gt);
            if v == VNONE {
                return false;
            }
            r = self.symaddr("__sc_test_genv", SK_DATA);
            self.memcpy(r, v, ti.size);
        }
        if r == VNONE {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    fn genv_free_i(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, gfree: NodeId, gt: TypeId) bool {
        let pt: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(pt, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let p = self.b.param(b0, 0);
        if gfree != NODE_NONE {
            let one: []Value = [p];
            if !self.call_fn(c, gm, gfree, one) {
                return false;
            }
        }
        if c.is_destructible(gm, gt) && !self.drop_at(c, gm, gt, p, 0) {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    /// The C entry `main(argc, argv)` of the main module `m` (`cemit_main_wrapper`): the value of the user
    /// main `__sc_user_main`, which takes the arguments as a `Vector<str>` when it has a parameter.
    pub(package) fn main_wrapper(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, argv: bool) bool {
        let (cd, ro) = self.synth_begin(c, m);
        let ok = self.main_i(c, argv);
        return self.synth_end(c, cd, ro, "main", ok);
    }

    /// The registry of a `-fblock-counts` build's counters (`counts`), in the object of unit `unit` (the
    /// writer `std::rt::counts`, whose source is `file`): packs every body's counters into one contiguous
    /// zero-filled buffer (`__sc_bcr.main`), rewrites every body's counter address to its byte offset inside
    /// `__sc_bcr.main`, defines the thread-local buffer delta (`__sc_bc_delta`), emits the sorted registry
    /// (`__sc_bcr.entries`, `__sc_bcr.names`), and defines the runtime accessors.
    pub(package) fn count_registry(self: &mut Self, unit: u32, file: str) {
        let mut ctrs = Vector::<(String, u32)>::new();
        for s in 0..self.pkg.syms.len() {
            let y = self.pkg.syms[s];
            let nm = self.pkg.spell(y.name);
            if y.kind == SK_DATA && y.def != NONE && nm.starts_with(COUNTER_PREFIX) {
                ctrs.push((String::from_str(nm.slice(COUNTER_PREFIX.len(), nm.len())), s as u32));
            }
        }
        ctrs.sort_by(|a: &(String, u32), b: &(String, u32)| a.0.cmp(&b.0));
        let pb = self.pkg.ptr_bytes;
        let mut names = Vector::<u8>::new();
        let mut init = Vector::<u8>::new();
        let mut relocs = Vector::<Reloc>::new();
        init.resize_default(ctrs.len() * 4 * pb as usize);
        let ns = self.pkg.symbol("__sc_bcr.names", SK_DATA);
        let mut sym_off = Vector::<u32>::new();
        sym_off.assign_fill(self.pkg.syms.len(), NONE);
        let mut total_words: u64 = 0;
        for k in 0..ctrs.len() {
            let e = k as u32 * 4 * pb;
            let n = ctrs[k].0.as_str();
            let cs = ctrs[k].1;
            let words = self.pkg.data[self.pkg.syms[cs as usize].def as usize].size as u64 / 8;
            sym_off.set(cs as usize, (total_words * 8) as u32);
            relocs.push(Reloc { offset: e, sym: ns, addend: names.len() as i64 });
            for j in 0..pb {
                init.set((e + pb + j) as usize, (n.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 2 * pb + j) as usize, (total_words >> (8 * j) as u64) as u8);
                init.set((e + 3 * pb + j) as usize, (words >> (8 * j) as u64) as u8);
            }
            total_words += words;
            for j in 0..n.len() {
                names.push(n.byte_at(j));
            }
        }
        let main_sym = self.pkg.symbol("__sc_bcr.main", SK_DATA);
        let empty_b: []u8 = [];
        let nr: []Reloc = [];
        let _ = self.pkg.add_data(main_sym, ((total_words * 8) as u32).max(8), 3, false, empty_b, nr);
        let delta_sym = self.pkg.symbol("__sc_bc_delta", SK_TLS);
        let z8: [u8; 8] = [0; 8];
        let _ = self.pkg.add_data(delta_sym, pb, log2(pb) as u8, false, z8[0..pb as usize], nr);
        // Rewrite every per-function counter `O_SYMADDR` to `__sc_bcr.main` + its assigned byte offset and
        // drop the individual per-function `.bss` symbols.
        let mut q_off = Vector::<u32>::new();
        for bi in 0..self.pkg.bodies.len() {
            let b = self.pkg.bodies.index_mut(bi);
            let mut has = false;
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                if sy < sym_off.len() && sym_off[sy] != NONE {
                    has = true;
                    break;
                }
            }
            if !has {
                continue;
            }
            q_off.truncate(0);
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                let off = if sy < sym_off.len() {
                    sym_off[sy]
                } else {
                    NONE
                };
                q_off.push(off);
                if off != NONE {
                    b.syms.set(q, main_sym);
                }
            }
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_SYMADDR && q_off[t.a as usize] != NONE {
                    b.insts.set(
                        i,
                        Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: t.a, b: q_off[t.a as usize] + t.b, c: VNONE },
                    );
                }
            }
        }
        for k in 0..ctrs.len() {
            let cs = ctrs[k].1 as usize;
            self.pkg.syms.index_mut(cs).def = NONE;
            self.pkg.syms.index_mut(cs).own = false;
        }
        // A section holds at least one byte.
        let _ = self.pkg.add_data(ns, (names.len() as u32).max(1), 0, true, names[0..names.len()], nr);
        let ts = self.pkg.symbol("__sc_bcr.entries", SK_DATA);
        let _ = self.pkg.add_data(
            ts,
            (init.len() as u32).max(pb),
            log2(pb) as u8,
            false,
            init[0..init.len()],
            relocs[0..relocs.len()],
        );
        for s in [ns, ts, main_sym, delta_sym] {
            self.pkg.syms.index_mut(s as usize).unit = unit;
            self.pkg.syms.index_mut(s as usize).own = true;
        }
        let fid = self.pkg.add_file(file);
        self.reg_fn(unit, fid, "__sc_bc_table", "__sc_bcr.entries", 0);
        self.reg_fn(unit, fid, "__sc_bc_len", "", ctrs.len() as u64);
        self.reg_fn(unit, fid, "__sc_bc_main", "__sc_bcr.main", 0);
        self.reg_fn(unit, fid, "__sc_bc_words", "", total_words);
        self.reg_set_delta(unit, fid);
        // Older releases compiled during the `build-counts` fallback lack `__sc_rt_bc_hooks` in `std::rt::base`.
        let hooks = self.pkg.symbol("__sc_rt_bc_hooks", SK_FUNC);
        if self.pkg.syms[hooks as usize].def == NONE {
            self.reg_noop_hooks(unit, fid);
        }
    }

    // Instrument one `likely`/`unlikely` call with a relaxed atomic increment on its `[hit, miss]` pair.
    fn record_branch_hint(self: &mut Self, c: &mut cbe::CEmit, cond: Value, is_likely: bool) {
        let seq = self.bh_seq;
        self.bh_seq += 1;
        let line = if self.loc as usize < self.b.lines.len() {
            self.b.lines[self.loc as usize].line
        } else {
            0u32
        };
        let file = Lower::p(c).modules.at(self.m as usize).file.as_str();
        let kind = if is_likely {
            "L"
        } else {
            "U"
        };
        let sym_name = format("{}{}\t{}\t{}\t{}\t{}", BH_PREFIX, self.bh_fn.as_str(), seq, kind, line, file);
        let sym = self.pkg.symbol(&sym_name, SK_DATA);
        if self.pkg.syms[sym as usize].def == NONE {
            let nb: []u8 = [];
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(sym, 16, 3, false, nb, nr);
            self.pend.push(sym);
        }
        let nz = self.icmp(C_NE, cond, self.iconst(T_I8, 0));
        let miss = if is_likely {
            self.arith(O_XOR, nz, self.iconst(T_I8, 1))
        } else {
            nz
        };
        let base = self.symaddr(&sym_name, SK_DATA);
        let idx = self.int_to(miss, self.ptr_int(), false);
        let slot = self.inst(O_PTRADD, T_PTR, 8, base, idx, 0);
        let one = self.iconst(T_I64, 1);
        let _ = self.inst(O_ARMW, T_I64, MO_RELAXED | RMW_ADD << 4, slot, one, 0);
    }

    /// Pack all `-fbranch-hint-check` site counters into `__sc_bhr.counts`, rewrite every site `O_SYMADDR`
    /// to its byte offset inside `__sc_bhr.counts`, emit `__sc_bhr.entries` + `__sc_bhr.strings`, and
    /// define `__sc_bh_table`, `__sc_bh_len`, and `__sc_bh_counts` in `unit`.
    pub(package) fn branch_hint_registry(self: &mut Self, unit: u32, file: str) {
        let mut sites = Vector::<(String, u32)>::new();
        for s in 0..self.pkg.syms.len() {
            let y = self.pkg.syms[s];
            let nm = self.pkg.spell(y.name);
            if y.kind == SK_DATA && y.def != NONE && nm.starts_with(BH_PREFIX) {
                sites.push((String::from_str(nm.slice(BH_PREFIX.len(), nm.len())), s as u32));
            }
        }
        sites.sort_by(|a: &(String, u32), b: &(String, u32)| a.0.cmp(&b.0));
        let pb = self.pkg.ptr_bytes;
        let mut strings = Vector::<u8>::new();
        let mut init = Vector::<u8>::new();
        let mut relocs = Vector::<Reloc>::new();
        // Entry layout: { file: *const u8, file_len: usize, func: *const u8, func_len: usize, line: usize, expect_true: usize }.
        init.resize_default(sites.len() * 6 * pb as usize);
        let ss = self.pkg.symbol("__sc_bhr.strings", SK_DATA);
        let mut sym_off = Vector::<u32>::new();
        sym_off.assign_fill(self.pkg.syms.len(), NONE);
        for k in 0..sites.len() {
            let e = k as u32 * 6 * pb;
            let raw = sites[k].0.as_str();
            let cs = sites[k].1;
            sym_off.set(cs as usize, k as u32 * 16);
            // Parse `<func>\t<seq>\t<L|U>\t<line>\t<file>`.
            let mut tabs: [usize; 4] = [0; 4];
            let mut nt: usize = 0;
            for i in 0..raw.len() {
                if raw.byte_at(i) == b'\t' && nt < 4 {
                    tabs[nt] = i;
                    nt += 1;
                }
            }
            let func_s = if nt >= 1 {
                raw.slice(0, tabs[0])
            } else {
                raw
            };
            let kind_s = if nt >= 3 {
                raw.slice(tabs[1] + 1, tabs[2])
            } else {
                "L"
            };
            let line_s = if nt >= 4 {
                raw.slice(tabs[2] + 1, tabs[3])
            } else {
                "0"
            };
            let file_s = if nt >= 4 {
                raw.slice(tabs[3] + 1, raw.len())
            } else {
                ""
            };
            let expect_true: u64 = if kind_s == "L" {
                1
            } else {
                0
            };
            let mut line_num: u64 = 0;
            for i in 0..line_s.len() {
                let ch = line_s.byte_at(i);
                if ch >= b'0' && ch <= b'9' {
                    line_num = line_num * 10 + (ch - b'0') as u64;
                }
            }
            let file_off = strings.len() as i64;
            for j in 0..file_s.len() {
                strings.push(file_s.byte_at(j));
            }
            let func_off = strings.len() as i64;
            for j in 0..func_s.len() {
                strings.push(func_s.byte_at(j));
            }
            relocs.push(Reloc { offset: e, sym: ss, addend: file_off });
            relocs.push(Reloc { offset: e + 2 * pb, sym: ss, addend: func_off });
            for j in 0..pb {
                init.set((e + pb + j) as usize, (file_s.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 3 * pb + j) as usize, (func_s.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 4 * pb + j) as usize, (line_num >> (8 * j) as u64) as u8);
                init.set((e + 5 * pb + j) as usize, (expect_true >> (8 * j) as u64) as u8);
            }
        }
        let cnt_sym = self.pkg.symbol("__sc_bhr.counts", SK_DATA);
        let empty_b: []u8 = [];
        let nr: []Reloc = [];
        let _ = self.pkg.add_data(cnt_sym, (sites.len() as u32 * 16).max(16), 3, false, empty_b, nr);
        // Rewrite every site `O_SYMADDR` to `__sc_bhr.counts` + its assigned byte offset.
        let mut q_off = Vector::<u32>::new();
        for bi in 0..self.pkg.bodies.len() {
            let b = self.pkg.bodies.index_mut(bi);
            let mut has = false;
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                if sy < sym_off.len() && sym_off[sy] != NONE {
                    has = true;
                    break;
                }
            }
            if !has {
                continue;
            }
            q_off.truncate(0);
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                let off = if sy < sym_off.len() {
                    sym_off[sy]
                } else {
                    NONE
                };
                q_off.push(off);
                if off != NONE {
                    b.syms.set(q, cnt_sym);
                }
            }
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_SYMADDR && q_off[t.a as usize] != NONE {
                    b.insts.set(
                        i,
                        Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: t.a, b: q_off[t.a as usize] + t.b, c: VNONE },
                    );
                }
            }
        }
        for k in 0..sites.len() {
            let cs = sites[k].1 as usize;
            self.pkg.syms.index_mut(cs).def = NONE;
            self.pkg.syms.index_mut(cs).own = false;
        }
        let _ = self.pkg.add_data(ss, (strings.len() as u32).max(1), 0, true, strings[0..strings.len()], nr);
        let ts = self.pkg.symbol("__sc_bhr.entries", SK_DATA);
        let _ = self.pkg.add_data(
            ts,
            (init.len() as u32).max(pb),
            log2(pb) as u8,
            false,
            init[0..init.len()],
            relocs[0..relocs.len()],
        );
        for s in [ss, ts, cnt_sym] {
            self.pkg.syms.index_mut(s as usize).unit = unit;
            self.pkg.syms.index_mut(s as usize).own = true;
        }
        let fid = self.pkg.add_file(file);
        self.reg_fn(unit, fid, "__sc_bh_table", "__sc_bhr.entries", 0);
        self.reg_fn(unit, fid, "__sc_bh_len", "", sites.len() as u64);
        self.reg_fn(unit, fid, "__sc_bh_counts", "__sc_bhr.counts", 0);
    }

    // A function of `count_registry` in unit `unit`: `name()` returns the address of `sym` (when non-empty) or `n`.
    fn reg_fn(self: &mut Self, unit: u32, fid: u32, name: str, sym: str, n: u64) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let pi = self.ptr_int();
        let none: []u32 = [];
        let addr = sym.len() != 0;
        self.b.sig = self.b.signature(none, 0, false, ast::pick(addr, T_PTR, pi));
        let pb0: []u8 = [];
        let b0 = self.b.add_block(pb0);
        self.b.begin(b0);
        let v = if addr {
            self.symaddr(sym, SK_DATA)
        } else {
            self.iconst(pi, n)
        };
        let _ = self.inst(O_RET, T_NONE, 0, v, VNONE, VNONE);
        let _ = self.finish(name);
        self.tidy();
        let s = self.pkg.symbol(name, SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    // `__sc_bc_set_delta(delta: isize)`: store this thread's counter-buffer byte offset into `__sc_bc_delta`.
    fn reg_set_delta(self: &mut Self, unit: u32, fid: u32) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let pi = self.ptr_int();
        let tys: []u32 = [pi as u32];
        self.b.sig = self.b.signature(tys, 1, false, T_NONE);
        let pt: []u8 = [pi];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let d = self.b.param(b0, 0);
        let td = self.symaddr("__sc_bc_delta", SK_TLS);
        self.store(d, td, 0, false);
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        let _ = self.finish("__sc_bc_set_delta");
        self.tidy();
        let s = self.pkg.symbol("__sc_bc_set_delta", SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    // Fallback no-op `__sc_rt_bc_hooks(enter, exit)` when linking against an older `std::rt::base`.
    fn reg_noop_hooks(self: &mut Self, unit: u32, fid: u32) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let tys: []u32 = [T_PTR as u32, T_PTR as u32];
        self.b.sig = self.b.signature(tys, 2, false, T_NONE);
        let pt: []u8 = [T_PTR, T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        let _ = self.finish("__sc_rt_bc_hooks");
        self.tidy();
        let s = self.pkg.symbol("__sc_rt_bc_hooks", SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    // The user main `__sc_user_main` returns an i32 and, when `wants`, takes the arguments as a
    // `Vector<str>`: pointer, length and capacity.
    fn main_i(self: &mut Self, c: &mut cbe::CEmit, wants: bool) bool {
        let pb = self.pkg.ptr_bytes;
        let pi = self.ptr_int();
        let np = wants as u32;
        let tys: []u32 = [T_I32 as u32, T_PTR as u32];
        self.b.sig = self.b.signature(tys, 2, false, T_I32);
        let pt: []u8 = [T_I32, T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let argc = self.b.param(b0, 0);
        let argv = self.b.param(b0, 1);
        // A `-fblock-counts` program installs its per-thread buffer hooks and writes its counts at exit.
        if self.counts {
            let noa: []Value = [];
            let not: []u32 = [];
            let _ = self.call_sym("__sc_bc_init", noa, not, T_NONE);
            let f = self.symaddr("__sc_bc_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        // A `-fbranch-hint-check` program dumps its `likely`/`unlikely` accuracy report at exit.
        if self.branch_hints {
            let f = self.symaddr("__sc_bh_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        // A `-fsample-profile` program starts its statistical sampler and writes its stacks at exit.
        if self.sample_profile {
            let noa: []Value = [];
            let not: []u32 = [];
            let _ = self.call_sym("__sc_sp_init", noa, not, T_NONE);
            let f = self.symaddr("__sc_sp_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        let mut args = Vector::<Value>::new();
        let mut atys = Vector::<u32>::new();
        if wants {
            let al = log2(pb);
            let mut leaves = Vector::<(u32, u8)>::new();
            leaves.push((0u32, T_PTR));
            leaves.push((pb, pi));
            leaves.push((2 * pb, pi));
            let lt = self.layout(3 * pb, al, &leaves);
            let vec = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: 3 * pb, align: pb });
            let zero = self.iconst(pi, 0);
            for k in 0..3u32 {
                self.store(zero, vec, k * pb, false);
            }
            let n = self.int_to(argc, pi, true);
            let some = self.icmp(C_SGT, argc, self.iconst(T_I32, 0));
            let done = self.block();
            self.split(some, done, false);
            // The strings: each argument and its length.
            let bytes = self.arith(O_MUL, n, self.iconst(pi, 2 * pb as u64));
            let atys3: []u32 = [T_PTR as u32, pi as u32, pi as u32];
            let sg = self.b.signature(atys3, 3, false, T_PTR);
            let g = self.sentinel1(c);
            let alv = self.iconst(pi, pb);
            let av: []Value = [g, bytes, alv];
            let at = self.b.pool_list(av);
            let k = self.sym("Global__alloc", SK_FUNC);
            let buf = self.inst(O_CALL, T_PTR, 3, k, sg, at);
            self.store(buf, vec, 0, false);
            self.store(n, vec, pb, false);
            self.store(n, vec, 2 * pb, false);
            let islot = self.new_slot(TyI { cls: VC_SCALAR, mty: pi, size: pb, align: pb });
            self.store(zero, islot, 0, false);
            let lp = self.block();
            self.jmp(lp);
            self.b.begin(lp);
            let i = self.load(pi, islot, 0, false);
            let pa = self.ptradd(argv, i, pb, 0);
            let s = self.load(T_PTR, pa, 0, false);
            let st: []u32 = [T_PTR as u32];
            let ssg = self.b.signature(st, 1, false, pi);
            let sv: []Value = [s];
            let sat = self.b.pool_list(sv);
            let sk = self.sym("strlen", SK_FUNC);
            let len = self.inst(O_CALL, pi, 1, sk, ssg, sat);
            let ea = self.ptradd(buf, i, 2 * pb, 0);
            self.store(s, ea, 0, false);
            self.store(len, ea, pb, false);
            let i1 = self.arith(O_ADD, i, self.iconst(pi, 1));
            self.store(i1, islot, 0, false);
            let more = self.icmp(C_ULT, i1, n);
            self.br(more, lp, done);
            self.b.begin(done);
            args.push(vec);
            atys.push(AGG | lt);
        }
        let usg = self.b.signature(atys[0..atys.len()], np, false, T_I32);
        let uat = self.b.pool_list(args[0..args.len()]);
        let uk = self.sym("__sc_user_main", SK_FUNC);
        let r = self.inst(O_CALL, T_I32, np as u16, uk, usg, uat);
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    fn glue_i(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, fb: str, fields: []NodeId) bool {
        let tys: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(tys, 1, false, T_NONE);
        let pt: []u8 = [T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let me = self.b.param(b0, 0);
        if fb.len() != 0 {
            let k = self.sym(fb, SK_FUNC);
            let sg = self.b.signature(tys, 1, false, T_NONE);
            let ms: []Value = [me];
            let at = self.b.pool_list(ms);
            let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
        }
        let mut fl = Vector::<FieldAt>::new();
        let y = *Lower::ast(c, rm).type_at(rt);
        let decl = if y.kind == TypeKind::TYPE_ENUM {
            y.as_data.decl
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            Lower::ast(c, rm).instance(y.as_data.inst).decl
        } else {
            NODE_NONE
        };
        let dm = if y.kind == TypeKind::TYPE_INSTANCE {
            Lower::ast(c, rm).instance(y.as_data.inst).module
        } else {
            y.module
        };
        let is_enum = decl != NODE_NONE && Lower::ast(c, dm).at_const(decl).kind == NodeKind::NODE_ENUM;
        if is_enum && !Lower::ast(c, dm).enum_has_payload(decl) || y.kind != TypeKind::TYPE_FUNCTION && y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        if !self.fields_of(c, rm, rt, &mut fl) {
            return self.fail("glue-fields");
        }
        let mut el = EnumL { ok: false };
        let mut tag = VNONE;
        if is_enum {
            if !self.enum_of(c, rm, rt, &mut el) {
                return self.fail("glue-enum");
            }
            if el.niche.kind != lay::NK_NONE {
                // Only `some` has members: it holds when the payload's niche word is not its `none` value.
                tag = self.niche_some(el.niche, me);
            } else {
                tag = self.load(el.tag, me, 0, false);
            }
        }
        // Each member in order; an enum's run of one variant's members behind its tag test.
        // Per member of the run, the type its free drops (`freed`; TYPE_NONE: no free).
        let mut fr = Vector::<(ModuleId, TypeId)>::new();
        let mut k: usize = 0;
        for _ in 0..fl.len() {
            if k >= fl.len() {
                break;
            }
            let v = fl[k].variant;
            let mut end = k + 1;
            while end < fl.len() && fl[end].variant == v {
                end += 1;
            }
            fr.truncate(0);
            let mut any = false;
            for j in k..end {
                let r = if Lower::listed(fb, fields, fl[j].node) {
                    self.freed(c, fl[j])
                } else {
                    (fl[j].m, TYPE_NONE)
                };
                any = any || r.1 != TYPE_NONE;
                fr.push(r);
            }
            if any {
                let mut skip = NONE;
                if is_enum && v != NODE_NONE {
                    let mut hit = tag;
                    if el.niche.kind == lay::NK_NONE {
                        let mut d: i64 = 0;
                        if !self.variant_value(c, dm, v, &mut d) {
                            return false;
                        }
                        let dv = self.iconst(el.tag, d as u64);
                        hit = self.icmp(C_EQ, tag, dv);
                    }
                    let body = self.block();
                    skip = self.block();
                    self.br(hit, body, skip);
                    self.b.begin(body);
                }
                for j in k..end {
                    let (frm, frt) = fr[j - k];
                    if frt != TYPE_NONE {
                        let at = self.ptradd(me, VNONE, 0, fl[j].off);
                        let _ = self.drop_at(c, frm, frt, at, 0);
                    }
                    if self.err.len() != 0 {
                        return false;
                    }
                }
                if skip != NONE {
                    self.jmp(skip);
                    self.b.begin(skip);
                }
            }
            k = end;
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    // Whether a destructor frees member `node`: a derived one (`fb` empty) every member, a wrapper the
    // `fields` it lists.
    const fn listed(fb: str, fields: []NodeId, node: NodeId) bool {
        if fb.len() == 0 {
            return true;
        }
        for i in 0..fields.len() {
            if fields[i] == node {
                return true;
            }
        }
        return false;
    }

    // The resolved type of member `f` (not an enum's tag, not a capture by reference) when it needs a
    // free; TYPE_NONE when not.
    fn freed(self: &mut Self, c: &mut cbe::CEmit, f: FieldAt) (ModuleId, TypeId) {
        if f.t == TYPE_NONE || f.idx == 0xFFFFFFFF {
            return (f.m, TYPE_NONE);
        }
        let mut frm = f.m;
        let mut frt = f.t;
        if !c.mg.resolve(f.m, f.t, &mut frm, &mut frt) || !c.is_destructible(frm, frt) {
            return (f.m, TYPE_NONE);
        }
        return (frm, frt);
    }
}

// Member `pj` (a PJ_FIELD) of members `fl`, after a downcast to `variant` (NODE_NONE: none), into `out`;
// whether there is one.
const fn member_in(fl: []FieldAt, pj: irc::Projection, variant: NodeId, out: &mut FieldAt) bool {
    for k in 0..fl.len() {
        let f = fl[k];
        if f.idx == 0xFFFFFFFF {
            continue;
        }
        if variant != NODE_NONE && f.variant != variant {
            continue;
        }
        if variant == NODE_NONE && f.variant != NODE_NONE {
            continue;
        }
        let hit = if pj.sub != NODE_NONE && pj.data != irc::PJ_UNION_FIELD {
            f.node == pj.sub || f.node == NODE_NONE && f.idx == pj.data
        } else if pj.data == irc::PJ_UNION_FIELD {
            f.node == pj.sub
        } else {
            f.idx == pj.data
        };
        if hit {
            *out = f;
            return true;
        }
    }
    return false;
}
